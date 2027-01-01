"""Enumerate every group ordering in two six-group designs.

Run with Python 3.11, NumPy 2.4.6 and scikit-learn 1.9.1.
Both designs use synthetic class counts. No external files or network.
"""
from itertools import permutations
from collections import Counter
from fractions import Fraction
from math import factorial, prod
import json
import numpy as np
import sklearn
from sklearn.model_selection import StratifiedGroupKFold

TIED = ((2, 0), (2, 0), (5, 3), (4, 2), (3, 1), (3, 5))
DISTINCT = ((1, 1), (2, 1), (3, 1), (4, 1), (1, 5), (6, 1))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def as_samples(counts):
    group, y = np.asarray([(i, j) for i, row in enumerate(counts)
                           for j, n in enumerate(row) for _ in range(n)]).T
    return group, y


def assign(counts, seed=None):
    group, y = as_samples(counts)
    clf = StratifiedGroupKFold(3, shuffle=seed is not None, random_state=seed)
    folds = np.full(len(counts), -1, dtype=int)
    for k, (train, test) in enumerate(clf.split(np.zeros((len(y), 1)), y, group)):
        check(len(test) > 0, "Empty test fold")
        check(not set(group[train]) & set(group[test]), "Group overlap")
        folds[group[test]] = k
    check(min(folds) >= 0, "Unassigned group")
    return tuple(map(int,folds))


def table(counts, labels):
    return [[sum(row[c] for row, lab in zip(counts, labels) if lab==k)
             for c in range(2)] for k in range(3)]


def spread(counts, labels):
    values = [Fraction(b, a+b) for a,b in table(counts, labels)]
    return max(values)-min(values)


def unlabeled(ids):
    return tuple(sorted(tuple(j for j,c in enumerate(ids) if c==k) for k in range(3)))


def compare(counts):
    legacy, fixed = Counter(), Counter()
    same = 0
    for order in permutations(range(len(counts))):
        # The deterministic solver sees the shuffled count rows in this order.
        labels = assign([counts[i] for i in order])
        # Historical behavior reads the row index as the original group.
        legacy[labels] += 1
        # Corrected behavior undoes the ordering when reading group labels.
        restored = tuple(labels[order.index(i)] for i in range(len(counts)))
        fixed[restored] += 1
        same += int(labels == restored)
    both = set(legacy) & set(fixed)
    U_legacy = set(map(unlabeled, legacy))
    U_fixed = set(map(unlabeled, fixed))
    result = {
        "legacy_unlabeled": len(U_legacy),
        "corrected_unlabeled": len(U_fixed),
        "common_unlabeled": len(U_legacy & U_fixed),
        "counts": counts,
        "permutations": sum(fixed.values()),
        "distinct_legacy_vectors": len(legacy),
        "distinct_corrected_vectors": len(fixed),
        "common_vectors": len(both),
        "same_vector_for_same_order": same,
        "legacy_draws_with_vector_in_corrected_support": sum(legacy[x] for x in both),
        "corrected_draws_with_vector_in_legacy_support": sum(fixed[x] for x in both),
    }
    if counts == TIED:
        observed = assign(counts, 170)
        maximum = max(spread(counts, assign(counts, i)) for i in range(100))
        result.update(seed_170_vector=observed, seed_170_table=table(counts, observed),
                      seed_170_in_legacy_support=observed in legacy,
                      seed_170_partition_in_legacy_support=unlabeled(observed) in U_legacy,
                      seed_170_corrected_orders=fixed[observed],
                      reference_max_fraction=str(maximum),
                      exact_max_fraction=str(max(spread(counts, v) for v in fixed)),
                      orders_above_reference=sum(n for v,n in fixed.items() if spread(counts,v)>maximum))
        check(maximum == Fraction(23,56), "Reference spread changed")
        check(spread(counts,observed)==Fraction(1,2), "Witness changed")
        check(result["orders_above_reference"]==12, "Exceedance count changed")
    else:
        check(len(fixed)==1, "Distinct-score corrected support")
        labels = next(iter(fixed))
        expected = prod(factorial(labels.count(i)) for i in range(3))
        check(same == expected and len(legacy)*expected == factorial(len(labels)), "Multiplicity identity")
        result.update(corrected_vector=labels,
                      corrected_fold_sizes_in_groups=[labels.count(i) for i in range(3)],
                      exact_match_probability=str(Fraction(same, factorial(len(labels)))))
    return result


if __name__ == "__main__":
    print(json.dumps(dict(sklearn=sklearn.__version__, numpy=np.__version__,
                          distinct=compare(DISTINCT), tied=compare(TIED)), indent=2))
