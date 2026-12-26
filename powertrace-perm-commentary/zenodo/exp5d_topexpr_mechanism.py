import h5py, numpy as np, pandas as pd, gc, re
from scipy import sparse
from sklearn.cluster import KMeans
from sklearn.decomposition import PCA
from sklearn.metrics import adjusted_rand_score

def load_h5ad_group(path, group_col, group_val, clone_col, state_col=None):
    with h5py.File(path, 'r') as f:
        obs = f['obs']
        def read_col(k):
            item = obs[k]
            if isinstance(item, h5py.Group) and 'categories' in item and 'codes' in item:
                cats = [c.decode('utf-8') if isinstance(c, bytes) else str(c) for c in item['categories'][:]]
                codes = item['codes'][:]
                return np.array([cats[c] if c >= 0 else 'nan' for c in codes], dtype=object)
            vals = item[:]
            if vals.dtype.kind in ('S', 'O'):
                return np.array([v.decode('utf-8') if isinstance(v, bytes) else str(v) for v in vals], dtype=object)
            return vals.astype(str)
        gvals = read_col(group_col)
        cvals = read_col(clone_col)
        UNASSIGNED = {"-1", "nan", "NaN", "None", "NA", "", "unassigned"}
        mask = (gvals == str(group_val)) & (~np.isin(cvals, list(UNASSIGNED)))
        idx = np.where(mask)[0]
        svals = read_col(state_col)[idx] if state_col else None
        var = f['var']
        vitem = var['var_names'] if 'var_names' in var else (var['gene'] if 'gene' in var else var['_index'])
        if isinstance(vitem, h5py.Group) and 'categories' in vitem:
            cats = [c.decode('utf-8') if isinstance(c, bytes) else str(c) for c in vitem['categories'][:]]
            genes = np.array([cats[c] for c in vitem['codes'][:]], dtype=object)
        else:
            genes = np.array([v.decode('utf-8') if isinstance(v, bytes) else str(v) for v in vitem[:]], dtype=object)
        Xg = f['X']
        X_full = sparse.csr_matrix((Xg['data'][:], Xg['indices'][:], Xg['indptr'][:]), shape=tuple(Xg.attrs['shape']))
        return X_full[idx, :].tocsr(), genes, cvals[idx], svals

def gene_stats_sparse(X_csr, genes):
    X = X_csr.astype(np.float64).copy()
    X.data = np.expm1(X.data)
    rs = np.asarray(X.sum(axis=1)).ravel()
    rs[rs == 0] = 1.0
    X = (sparse.diags(1.0 / rs) @ X).tocsc()
    nc = X.shape[0]
    means = np.asarray(X.mean(axis=0)).ravel()
    sq = X.copy()
    sq.data = sq.data ** 2
    var = np.maximum(0.0, np.asarray(sq.mean(axis=0)).ravel() - means ** 2)
    sd = np.sqrt(var)
    cv = np.divide(sd, means, out=np.zeros_like(sd), where=means > 1e-12)
    det = np.diff(X.indptr) / float(nc)
    return pd.DataFrame({"gene": genes, "mean": means, "det": det, "cv": cv})

def match_det_cv_outside_top200(df_stats, seed=42):
    df = df_stats.sort_values("mean", ascending=False).reset_index(drop=True)
    top200 = df.iloc[:200]
    pool = df.iloc[200:].copy()
    pool = pool[pool["det"] > 0.05].reset_index(drop=True)
    f_det_sd = max(df["det"].std(), 1e-6)
    lcv_all = np.log1p(df["cv"].values)
    f_lcv_sd = max(lcv_all.std(), 1e-6)
    t_feat = np.column_stack([top200["det"].values / f_det_sd, np.log1p(top200["cv"].values) / f_lcv_sd])
    p_feat = np.column_stack([pool["det"].values / f_det_sd, np.log1p(pool["cv"].values) / f_lcv_sd])
    rng = np.random.default_rng(seed)
    order = rng.permutation(200)
    used = np.zeros(len(pool), dtype=bool)
    matched_idx = []
    for i in order:
        dists = np.sum((p_feat - t_feat[i]) ** 2, axis=1)
        dists[used] = np.inf
        best = int(np.argmin(dists))
        used[best] = True
        matched_idx.append(best)
    matched = pool.iloc[matched_idx]
    return matched["gene"].tolist(), {
        "top_mean": float(top200["mean"].mean()),
        "top_det": float(top200["det"].mean()),
        "top_cv": float(top200["cv"].mean()),
        "mat_mean": float(matched["mean"].mean()),
        "mat_det": float(matched["det"].mean()),
        "mat_cv": float(matched["cv"].mean()),
    }

def is_ribo_mt(g):
    gu = str(g).upper()
    return bool(re.match(r"^(RPL|RPS|MRPL|MRPS|MT-)", gu))

def pt_ari_exact_G(X_norm_full, gene_names, clones, ranked_genes, G=200, K=25, seed=42):
    g_to_idx = {g: i for i, g in enumerate(gene_names)}
    sd_all = X_norm_full.std(axis=0)
    idxs = []
    for g in ranked_genes:
        i = g_to_idx.get(g)
        if i is not None and sd_all[i] > 1e-12:
            idxs.append(i)
            if len(idxs) == G:
                break
    if len(idxs) < G:
        return np.nan
    sub = X_norm_full[:, idxs].astype(np.float64)
    sd = sub.std(axis=0)
    XS = ((sub - sub.mean(axis=0)) / sd).astype(np.float32)
    CS = (XS @ XS.T) / G
    R = 1.0 - np.minimum(1.0, CS)
    np.fill_diagonal(R, 0.0)
    sigma = float(np.median(R))
    if sigma <= 1e-12:
        sigma = 1.0
    M = np.exp(-(R ** 2) / (2.0 * sigma * sigma)).astype(np.float32)
    d = M.sum(axis=1)
    d_inv = (1.0 / np.sqrt(np.maximum(d, 1e-12))).astype(np.float32)
    M *= d_inv[:, None]
    M *= d_inv[None, :]
    _, evecs = np.linalg.eigh(M)
    V = evecs[:, -(K+1):-1]
    V = V / np.maximum(np.linalg.norm(V, axis=1, keepdims=True), 1e-12)
    lab = KMeans(n_clusters=K, n_init=10, random_state=seed).fit_predict(V)
    return float(adjusted_rand_score(clones, lab))

def get_bandler_e14_tx_states(X_csr):
    X = X_csr.astype(np.float64).copy()
    X.data = np.expm1(X.data)
    rs = np.asarray(X.sum(axis=1)).ravel()
    rs[rs == 0] = 1.0
    X = (sparse.diags(1.0 / rs) @ X).tocsc()
    nc = X.shape[0]
    nnz = np.diff(X.indptr)
    cands = np.where(nnz > 100)[0]
    kept, cvs = [], []
    for j in cands:
        nz = X.data[X.indptr[j]:X.indptr[j+1]].astype(np.float32)
        if len(nz) == 0: continue
        log_nz = np.log1p(nz)
        q9, q91 = np.percentile(log_nz, [9, 91])
        iqr = q91 - q9
        if np.any(log_nz > q91 + 1.5 * iqr) or np.any(log_nz < q9 - 1.5 * iqr): continue
        mu = nz.sum() / nc
        sd = np.sqrt(max(0.0, (nz * nz).sum() / nc - mu * mu))
        if mu > 0 and sd > 1e-12:
            kept.append(j); cvs.append(sd / mu)
    order = np.argsort(-np.array(cvs))[:3000]
    sel = np.array([kept[i] for i in order])
    D = X[:, sel].toarray().astype(np.float64)
    XS = ((D - D.mean(axis=0)) / D.std(axis=0)).astype(np.float32)
    pcs = PCA(n_components=15, random_state=42).fit_transform(XS)
    st = KMeans(n_clusters=4, n_init=10, random_state=42).fit_predict(pcs)
    return np.array([f"tx_state_{x}" for x in st], dtype=object)

transfers = [
    ("Harmange", "E",   "M",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id", "clusterID", ["nres", "primed"]),
    ("Harmange", "M",   "E",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id", "clusterID", ["nres", "primed"]),
    ("Weinreb",  "4.0", "6.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "clone_id", "Cell type annotation", ["Undifferentiated"]),
    ("Bandler",  "E13", "E14", "/tmp/perm_h5ad/lineage_datasets/Bandler.h5ad",  "label_age",  "cloneID",  None, ["tx_state_0"]),
]

rows = []
for ds, src_g, tgt_g, path, gcol, ccol, scol, states in transfers:
    X_src, genes, src_clones, _ = load_h5ad_group(path, gcol, src_g, ccol, scol)
    X_tgt, _, tgt_clones, tgt_states = load_h5ad_group(path, gcol, tgt_g, ccol, scol)
    if ds == "Bandler" and tgt_g == "E14":
        tgt_states = get_bandler_e14_tx_states(X_tgt)
    shared = set(src_clones) & set(tgt_clones)

    df_s = gene_stats_sparse(X_src, genes).sort_values("mean", ascending=False).reset_index(drop=True)
    top1_200 = df_s["gene"].iloc[:200].tolist()
    top201_400 = df_s["gene"].iloc[200:400].tolist()
    top401_600 = df_s["gene"].iloc[400:600].tolist()
    ribo_flags = [is_ribo_mt(g) for g in top1_200]
    ribo_frac = sum(ribo_flags) / 200.0
    top_no_ribo = df_s[~df_s["gene"].map(is_ribo_mt)]["gene"].iloc[:200].tolist()
    detcv_genes, match_info = match_det_cv_outside_top200(df_s, seed=42)
    rng_b = np.random.default_rng(42)
    band_601_1200 = rng_b.choice(df_s["gene"].iloc[600:1200].values, size=200, replace=False).tolist()

    print(f"\n[{ds} {src_g}->{tgt_g}] Top200 ribo/MT={ribo_frac:.1%} | "
          f"Top200(det={match_info['top_det']:.3f}, cv={match_info['top_cv']:.2f}, mean={match_info['top_mean']:.5f}) vs "
          f"DetCVMatch(det={match_info['mat_det']:.3f}, cv={match_info['mat_cv']:.2f}, mean={match_info['mat_mean']:.5f})", flush=True)
    del X_src
    gc.collect()

    for st in states:
        mask = (tgt_states == st) & (~np.isin(tgt_clones, list(shared)))
        X_st = X_tgt[mask, :]
        c_st = tgt_clones[mask]
        vc = pd.Series(c_st).value_counts()
        elig = vc[vc >= 4].index.to_numpy()
        M_use = min(25, len(elig))
        df_c = pd.Series(c_st)
        c_groups = df_c.groupby(df_c).groups

        sets = {
            "Top_1_200": top1_200,
            "Top_noRiboMT": top_no_ribo,
            "Top_201_400": top201_400,
            "Top_401_600": top401_600,
            "Rand_601_1200": band_601_1200,
            "DetCVMatch": detcv_genes,
        }
        acc = {k: [] for k in sets}
        for seed in [42, 43, 44]:
            rng = np.random.default_rng(seed)
            chosen = rng.choice(elig, size=M_use, replace=False)
            cell_idx = np.sort(np.concatenate([rng.choice(c_groups[c].to_numpy(), size=4, replace=False) for c in chosen]))
            X_loc = X_st[cell_idx, :].astype(np.float64).copy()
            X_loc.data = np.expm1(X_loc.data)
            rs = np.asarray(X_loc.sum(axis=1)).ravel()
            rs[rs == 0] = 1.0
            X_loc = (sparse.diags(1.0 / rs) @ X_loc).toarray().astype(np.float32)
            c_loc = c_st[cell_idx]
            for k, gl in sets.items():
                acc[k].append(pt_ari_exact_G(X_loc, genes, c_loc, gl, G=200, K=M_use, seed=seed))
        row = {"dataset": ds, "transfer": f"{src_g}->{tgt_g}", "state": st, "ribo_mt_frac": round(ribo_frac, 3),
               "top_det": round(match_info["top_det"], 3), "mat_det": round(match_info["mat_det"], 3),
               "top_cv": round(match_info["top_cv"], 2), "mat_cv": round(match_info["mat_cv"], 2)}
        for k in sets:
            row[k] = round(float(np.nanmean(acc[k])), 4)
        rows.append(row)
        print(f"  [{ds:8s} {src_g}->{tgt_g:3s} | {st:16s}] Top1-200={row['Top_1_200']:.4f} | noRiboMT={row['Top_noRiboMT']:.4f} | "
              f"201-400={row['Top_201_400']:.4f} | 401-600={row['Top_401_600']:.4f} | 601-1200={row['Rand_601_1200']:.4f} | DetCVMatch={row['DetCVMatch']:.4f}", flush=True)
    del X_tgt
    gc.collect()

pd.DataFrame(rows).to_csv("work/results/exp5d_topexpr_mechanism.csv", index=False)
print("DONE_EXP5D", flush=True)
