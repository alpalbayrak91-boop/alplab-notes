import h5py, numpy as np, pandas as pd, gc
from scipy import sparse
from sklearn.cluster import KMeans
from sklearn.decomposition import PCA
from sklearn.metrics import adjusted_rand_score

def load_h5ad_group_with_counts(path, group_col, group_val, clone_col, state_col=None):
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
        X_sub = X_full[idx, :].tocsr()

        if 'layers' in f and 'counts' in f['layers']:
            Cg = f['layers']['counts']
            C_full = sparse.csr_matrix((Cg['data'][:], Cg['indices'][:], Cg['indptr'][:]), shape=tuple(Cg.attrs['shape']))
            C_sub = C_full[idx, :].tocsr()
            count_src = "layers/counts"
        else:
            tc = obs['total_counts'][:][idx].astype(np.float64)
            C_sub = X_sub.astype(np.float64).copy()
            C_sub.data = np.expm1(C_sub.data)
            C_sub = sparse.diags(tc / 10000.0) @ C_sub
            C_sub.data = np.rint(C_sub.data)
            count_src = "reconstructed(expm1*total_counts/10000)"
        return X_sub, C_sub, genes, cvals[idx], svals, count_src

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

def match_det_cv_outside_top200_paired(df_stats, seed=42):
    df = df_stats.sort_values("mean", ascending=False).reset_index(drop=True)
    top200 = df.iloc[:200].reset_index(drop=True)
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
    matched_map = [None] * 200
    for i in order:
        dists = np.sum((p_feat - t_feat[i]) ** 2, axis=1)
        dists[used] = np.inf
        best = int(np.argmin(dists))
        used[best] = True
        matched_map[i] = best
    matched = pool.iloc[matched_map].reset_index(drop=True)
    p_1to1 = np.minimum(1.0, matched["mean"].values / np.maximum(top200["mean"].values, 1e-12))
    p_global = float(min(1.0, matched["mean"].mean() / max(top200["mean"].mean(), 1e-12)))
    return top200["gene"].tolist(), matched["gene"].tolist(), p_1to1, p_global

def pt_ari_from_matrix(sub_mat, clones, K=25, seed=42):
    sd = sub_mat.std(axis=0)
    ok = sd > 1e-12
    if ok.sum() < 10:
        return np.nan
    sub = sub_mat[:, ok].astype(np.float64)
    XS = ((sub - sub.mean(axis=0)) / sub.std(axis=0)).astype(np.float32)
    CS = (XS @ XS.T) / XS.shape[1]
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
    X_src, _, genes, src_clones, _, csrc = load_h5ad_group_with_counts(path, gcol, src_g, ccol, scol)
    X_tgt, C_tgt, _, tgt_clones, tgt_states, _ = load_h5ad_group_with_counts(path, gcol, tgt_g, ccol, scol)
    if ds == "Bandler" and tgt_g == "E14":
        tgt_states = get_bandler_e14_tx_states(X_tgt)
    shared = set(src_clones) & set(tgt_clones)
    df_s = gene_stats_sparse(X_src, genes)
    top200, detcv200, p_1to1, p_global = match_det_cv_outside_top200_paired(df_s, seed=42)
    g2i = {g: i for i, g in enumerate(genes)}
    idx_top = np.array([g2i[g] for g in top200])
    idx_mat = np.array([g2i[g] for g in detcv200])

    c_sample = C_tgt.data[:1000]
    is_int = bool(np.allclose(c_sample, np.rint(c_sample), atol=1e-4))
    print(f"\n[{ds} {src_g}->{tgt_g}] counts={csrc} (int={is_int}) | p_global={p_global:.4f} | p_1to1 median={np.median(p_1to1):.4f}", flush=True)
    del X_src
    gc.collect()

    for st in states:
        mask = (tgt_states == st) & (~np.isin(tgt_clones, list(shared)))
        C_st = C_tgt[mask, :]
        c_st = tgt_clones[mask]
        vc = pd.Series(c_st).value_counts()
        elig = vc[vc >= 4].index.to_numpy()
        M_use = min(25, len(elig))
        df_c = pd.Series(c_st)
        c_groups = df_c.groupby(df_c).groups

        a_top, a_mat, a_thin_1to1, a_thin_glob = [], [], [], []
        umi_top, umi_mat, umi_t1, umi_tg = [], [], [], []
        det_top, det_mat, det_t1, det_tg = [], [], [], []
        for seed in [42, 43, 44]:
            rng = np.random.default_rng(seed)
            chosen = rng.choice(elig, size=M_use, replace=False)
            cell_idx = np.sort(np.concatenate([rng.choice(c_groups[c].to_numpy(), size=4, replace=False) for c in chosen]))
            C_loc_all = C_st[cell_idx, :]
            lib = np.asarray(C_loc_all.sum(axis=1)).ravel().astype(np.float64)
            lib[lib == 0] = 1.0
            c_loc = c_st[cell_idx]

            C_top = np.rint(C_loc_all[:, idx_top].toarray()).astype(np.int64)
            C_mat = np.rint(C_loc_all[:, idx_mat].toarray()).astype(np.int64)

            X_top = C_top / lib[:, None]
            X_mat = C_mat / lib[:, None]
            a_top.append(pt_ari_from_matrix(X_top, c_loc, K=M_use, seed=seed))
            a_mat.append(pt_ari_from_matrix(X_mat, c_loc, K=M_use, seed=seed))
            umi_top.append(C_top.mean()); det_top.append((C_top > 0).mean())
            umi_mat.append(C_mat.mean()); det_mat.append((C_mat > 0).mean())

            for tdraw in range(3):
                trng = np.random.default_rng(seed * 100 + tdraw)
                C_t1 = trng.binomial(C_top, p_1to1[None, :])
                C_tg = trng.binomial(C_top, p_global)
                a_thin_1to1.append(pt_ari_from_matrix(C_t1 / lib[:, None], c_loc, K=M_use, seed=seed))
                a_thin_glob.append(pt_ari_from_matrix(C_tg / lib[:, None], c_loc, K=M_use, seed=seed))
                umi_t1.append(C_t1.mean()); det_t1.append((C_t1 > 0).mean())
                umi_tg.append(C_tg.mean()); det_tg.append((C_tg > 0).mean())

        row = {
            "dataset": ds, "transfer": f"{src_g}->{tgt_g}", "state": st,
            "Top_1_200": round(float(np.mean(a_top)), 4),
            "Thin_1to1": round(float(np.mean(a_thin_1to1)), 4),
            "Thin_global": round(float(np.mean(a_thin_glob)), 4),
            "DetCVMatch": round(float(np.mean(a_mat)), 4),
            "umi_top": round(float(np.mean(umi_top)), 2),
            "umi_thin1to1": round(float(np.mean(umi_t1)), 2),
            "umi_thinGlob": round(float(np.mean(umi_tg)), 2),
            "umi_mat": round(float(np.mean(umi_mat)), 2),
            "det_top": round(float(np.mean(det_top)), 3),
            "det_thin1to1": round(float(np.mean(det_t1)), 3),
            "det_mat": round(float(np.mean(det_mat)), 3),
        }
        rows.append(row)
        print(f"  [{ds:8s} {src_g}->{tgt_g:3s} | {st:16s}] Top={row['Top_1_200']:.4f} (UMI={row['umi_top']:5.1f}, det={row['det_top']:.3f}) | "
              f"Thin1to1={row['Thin_1to1']:.4f} (UMI={row['umi_thin1to1']:4.1f}, det={row['det_thin1to1']:.3f}) | "
              f"ThinGlob={row['Thin_global']:.4f} (UMI={row['umi_thinGlob']:4.1f}) | "
              f"DetCVMatch={row['DetCVMatch']:.4f} (UMI={row['umi_mat']:4.1f}, det={row['det_mat']:.3f})", flush=True)
    del X_tgt, C_tgt
    gc.collect()

pd.DataFrame(rows).to_csv("work/results/exp5e_binomial_thinning.csv", index=False)
print("DONE_EXP5E", flush=True)
