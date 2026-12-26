import h5py, numpy as np, pandas as pd, gc
from scipy import sparse
from sklearn.cluster import KMeans
from sklearn.metrics import adjusted_rand_score

def load_h5ad_group(path, group_col, group_val, clone_col):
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
        var = f['var']
        vitem = var['var_names'] if 'var_names' in var else (var['gene'] if 'gene' in var else var['_index'])
        if isinstance(vitem, h5py.Group) and 'categories' in vitem:
            cats = [c.decode('utf-8') if isinstance(c, bytes) else str(c) for c in vitem['categories'][:]]
            genes = np.array([cats[c] for c in vitem['codes'][:]], dtype=object)
        else:
            genes = np.array([v.decode('utf-8') if isinstance(v, bytes) else str(v) for v in vitem[:]], dtype=object)
        Xg = f['X']
        X_full = sparse.csr_matrix((Xg['data'][:], Xg['indices'][:], Xg['indptr'][:]), shape=tuple(Xg.attrs['shape']))
        return X_full[idx, :].tocsr(), genes, cvals[idx]

def top_expr_rank_sparse(X_csr, genes):
    X = X_csr.astype(np.float64).copy()
    X.data = np.expm1(X.data)
    rs = np.asarray(X.sum(axis=1)).ravel()
    rs[rs == 0] = 1.0
    X = sparse.diags(1.0 / rs) @ X
    means = np.asarray(X.mean(axis=0)).ravel()
    return genes[np.argsort(-means)].tolist()

def pt_ari_exact_G(X_norm_full, gene_names, clones, ranked_genes, G=200, K=40, seed=42):
    g_to_idx = {g: i for i, g in enumerate(gene_names)}
    sd_all = X_norm_full.std(axis=0)
    idxs = []
    for g in ranked_genes:
        i = g_to_idx.get(g)
        if i is not None and sd_all[i] > 1e-12:
            idxs.append(i)
            if len(idxs) == G:
                break
    sub = X_norm_full[:, idxs].astype(np.float64)
    XS = ((sub - sub.mean(axis=0)) / sub.std(axis=0)).astype(np.float32)
    CS = (XS @ XS.T) / G
    R = 1.0 - np.minimum(1.0, CS)
    np.fill_diagonal(R, 0.0)
    sigma = float(np.median(R)) or 1.0
    M = np.exp(-(R ** 2) / (2.0 * sigma * sigma)).astype(np.float32)
    d_inv = (1.0 / np.sqrt(np.maximum(M.sum(axis=1), 1e-12))).astype(np.float32)
    M *= d_inv[:, None]
    M *= d_inv[None, :]
    _, evecs = np.linalg.eigh(M)
    V = evecs[:, -(K+1):-1]
    V = V / np.maximum(np.linalg.norm(V, axis=1, keepdims=True), 1e-12)
    lab = KMeans(n_clusters=K, n_init=10, random_state=seed).fit_predict(V)
    return float(adjusted_rand_score(clones, lab))

print("=== 8A: TopExpr_src->tgt vs TopExpr_tgt (EXACT G=200, 3 seeds) ===")
transfer_pairs = [
    ("Harmange", "E",   "M",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id"),
    ("Harmange", "M",   "E",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id"),
    ("Michaels", "T1",  "T2",  "/tmp/perm_h5ad/lineage_datasets/Michaels.h5ad", "batch",      "clone_id"),
    ("Weinreb",  "4.0", "6.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "clone_id"),
    ("Weinreb",  "6.0", "4.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "clone_id"),
    ("Bandler",  "E13", "E14", "/tmp/perm_h5ad/lineage_datasets/Bandler.h5ad",  "label_age",  "cloneID"),
    ("Bandler",  "E14", "E13", "/tmp/perm_h5ad/lineage_datasets/Bandler.h5ad",  "label_age",  "cloneID"),
]

for ds, src_g, tgt_g, path, gcol, ccol in transfer_pairs:
    X_src, genes_s, src_clones = load_h5ad_group(path, gcol, src_g, ccol)
    X_tgt, genes, tgt_clones = load_h5ad_group(path, gcol, tgt_g, ccol)
    top_src = top_expr_rank_sparse(X_src, genes_s)
    del X_src
    shared = set(src_clones) & set(tgt_clones)
    disj_mask = ~np.isin(tgt_clones, list(shared))
    X_tgt_d, c_tgt_d = X_tgt[disj_mask, :], tgt_clones[disj_mask]
    vc = pd.Series(c_tgt_d).value_counts()
    elig = vc[vc >= 5].index.to_numpy()
    M_use = min(40, len(elig))
    df_c = pd.Series(c_tgt_d)
    c_groups = df_c.groupby(df_c).groups

    a_src, a_tgt, ovs = [], [], []
    for seed in [42, 43, 44]:
        rng = np.random.default_rng(seed)
        chosen = rng.choice(elig, size=M_use, replace=False)
        idx = np.sort(np.concatenate([rng.choice(c_groups[c].to_numpy(), size=5, replace=False) for c in chosen]))
        X_loc = X_tgt_d[idx, :].astype(np.float64).copy()
        X_loc.data = np.expm1(X_loc.data)
        rs = np.asarray(X_loc.sum(axis=1)).ravel()
        rs[rs == 0] = 1.0
        X_loc = (sparse.diags(1.0 / rs) @ X_loc).toarray().astype(np.float32)
        top_tgt = genes[np.argsort(-X_loc.mean(axis=0))].tolist()
        ovs.append(len(set(top_src[:200]) & set(top_tgt[:200])) / 200.0)
        a_src.append(pt_ari_exact_G(X_loc, genes, c_tgt_d[idx], top_src, G=200, K=M_use, seed=seed))
        a_tgt.append(pt_ari_exact_G(X_loc, genes, c_tgt_d[idx], top_tgt, G=200, K=M_use, seed=seed))
    print(f"  [{ds:8s} {src_g:3s}->{tgt_g:3s}] TopExpr_src->tgt={np.mean(a_src):.4f} | TopExpr_tgt={np.mean(a_tgt):.4f} | top200_overlap={np.mean(ovs):.1%}", flush=True)
    del X_tgt, X_tgt_d
    gc.collect()

print("\n=== 8B: TopExpr_train(OOS) vs TopExpr_test(transductive) (EXACT G=200, 3 seeds) ===")
split_cohorts = [
    ("Harmange", "E",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "E",   "clone_id"),
    ("Harmange", "M",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "M",   "clone_id"),
    ("Michaels", "T2",  "/tmp/perm_h5ad/lineage_datasets/Michaels.h5ad", "batch",      "T2",  "clone_id"),
    ("Weinreb",  "4.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "4.0", "clone_id"),
    ("Weinreb",  "6.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "6.0", "clone_id"),
    ("Bandler",  "E14", "/tmp/perm_h5ad/lineage_datasets/Bandler.h5ad",  "label_age",  "E14", "cloneID"),
]
for ds, grp, path, gcol, gval, ccol in split_cohorts:
    X_sub, genes, clones = load_h5ad_group(path, gcol, gval, ccol)
    vc = pd.Series(clones).value_counts()
    elig_ge5 = vc[vc >= 5].index.to_numpy()
    df_c = pd.Series(clones)
    c_groups = df_c.groupby(df_c).groups
    a_tr, a_te, ovs = [], [], []
    for seed in [42, 43, 44]:
        rng = np.random.default_rng(seed)
        test_clones = rng.choice(elig_ge5, size=40, replace=False)
        train_mask = ~np.isin(clones, list(set(test_clones)))
        X_train = X_sub[train_mask, :]
        if X_train.shape[0] > 4000:
            X_train = X_train[rng.choice(X_train.shape[0], size=4000, replace=False), :]
        top_tr = top_expr_rank_sparse(X_train, genes)
        test_idx = np.sort(np.concatenate([rng.choice(c_groups[c].to_numpy(), size=5, replace=False) for c in test_clones]))
        X_loc = X_sub[test_idx, :].astype(np.float64).copy()
        X_loc.data = np.expm1(X_loc.data)
        rs = np.asarray(X_loc.sum(axis=1)).ravel()
        rs[rs == 0] = 1.0
        X_loc = (sparse.diags(1.0 / rs) @ X_loc).toarray().astype(np.float32)
        top_te = genes[np.argsort(-X_loc.mean(axis=0))].tolist()
        ovs.append(len(set(top_tr[:200]) & set(top_te[:200])) / 200.0)
        a_tr.append(pt_ari_exact_G(X_loc, genes, clones[test_idx], top_tr, G=200, K=40, seed=seed))
        a_te.append(pt_ari_exact_G(X_loc, genes, clones[test_idx], top_te, G=200, K=40, seed=seed))
    print(f"  [{ds:8s} {grp:3s}] TopExpr_train(OOS)={np.mean(a_tr):.4f} | TopExpr_test(transd)={np.mean(a_te):.4f} | top200_overlap={np.mean(ovs):.1%}", flush=True)
    del X_sub
    gc.collect()
