"""Produce deterministic split fingerprints and compare independent environments."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
import sklearn
from sklearn.model_selection import StratifiedGroupKFold
from sgkf_audit_and_backport import sgkf_compat_split, simulate_legacy_172_sgkf_split
from exact_orders import as_samples, TIED, check


def digest(splits, groups):
    result = hashlib.sha256()
    for train,test in splits:
        check(not set(groups[train]).intersection(groups[test]),"A group crosses folds")
        for a in (train, test):
            result.update(np.asarray([len(a)],dtype="<i8").tobytes())
            result.update(np.asarray(a,dtype="<i8").tobytes())
    return result.hexdigest()


def generate():
    rng = np.random.RandomState(20261231)
    for i in range(500):
        k = int(rng.choice([2,3,4,5,10]))
        c = int(rng.choice([2,3,5]))
        if i % 4 == 0:
            g = int(rng.randint(max(k*c,12),60))
            n = g
            groups = rng.permutation(g)
        else:
            g = int(rng.randint(k,60))
            n = int(rng.randint(max(g,k*c*2),180))
            groups = rng.randint(0,g*2,size=n)
            while len(np.unique(groups)) < k:
                groups = rng.randint(0,g*2,size=n)
        if i % 3 == 0:
            groups = np.array([f"grp_{j:04d}" for j in groups])
        y = rng.choice(c,size=n,p=rng.dirichlet(np.ones(c)))
        while min(np.bincount(y,minlength=c)) < k:
            y = rng.choice(c,size=n)
        yield y, groups, k, int(rng.randint(0,100000))


def run():
    rows = []
    for y,g,k,s in generate():
        X = np.zeros((len(y),1))
        native = StratifiedGroupKFold(k,shuffle=True,random_state=s).split(X,y,g)
        adapted = sgkf_compat_split(X,y,g,n_splits=k,random_state=s)
        legacy = simulate_legacy_172_sgkf_split(y,g,n_splits=k,random_state=s)
        rows.append([digest(a,g) for a in (native,adapted,legacy)])
    g,y = as_samples(TIED)
    labels = np.full(6,-1,dtype=int)
    for k,(_,test) in enumerate(StratifiedGroupKFold(3,shuffle=True,random_state=170).split(np.zeros((len(y),1)),y,g)):
        labels[g[test]] = k
    return dict(sklearn=sklearn.__version__, python=sys.version.split()[0], numpy=np.__version__,
                seed_170_fold_vector=labels.tolist(), fingerprints=rows)


def compare(paths):
    reports = [json.loads(path.read_text()) for path in paths]
    data = {r["sklearn"]:r for r in reports}
    check(set(data)=={"1.7.2","1.8.0","1.9.1"},"Expected three specified versions")
    for report in reports:
        check(len(report["fingerprints"])==500, "Unexpected number of trials")
    corrected = [r[0] for r in data["1.8.0"]["fingerprints"]]
    legacy = [r[0] for r in data["1.7.2"]["fingerprints"]]
    outputs = {}
    for key in sorted(data):
        report = data[key]
        rows = report["fingerprints"]
        out = {k:v for k,v in report.items() if k != "fingerprints"}
        out.update(native_matches_180=sum(x[0]==t for x,t in zip(rows,corrected)),
                   backport_matches_180=sum(x[1]==t for x,t in zip(rows,corrected)),
                   simulation_matches_172=sum(x[2]==t for x,t in zip(rows,legacy)),
                   native_aggregate_sha256=hashlib.sha256("".join(x[0] for x in rows).encode("ascii")).hexdigest())
        outputs[key] = out
        check(out["backport_matches_180"]==500 and out["simulation_matches_172"]==500, "Unexpected mapping drift")
    return dict(trials=500, versions=outputs)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", nargs="*", type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.reports) if args.reports else run(), indent=2))
