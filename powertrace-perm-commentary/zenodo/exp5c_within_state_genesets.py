import h5py, numpy as np, pandas as pd, gc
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

def top_expr_rank_sparse(X_csr, genes):
    X = X_csr.astype(np.float64).copy()
    X.data = np.expm1(X.data)
    rs = np.asarray(X.sum(axis=1)).ravel()
    rs[rs == 0] = 1.0
    X = sparse.diags(1.0 / rs) @ X
    means = np.asarray(X.mean(axis=0)).ravel()
    return genes[np.argsort(-means)].tolist()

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

def pt_ari_cv3000(X_norm_full, clones, K=25, seed=42):
    nc = X_norm_full.shape[0]
    eff_min = min(100, max(5, int(0.05 * nc)))
    nnz = (X_norm_full > 0).sum(axis=0)
    cands = np.where(nnz > eff_min)[0]
    kept, cvs = [], []
    for j in cands:
        col = X_norm_full[:, j]
        nz = col[col > 0]
        if len(nz) < 3:
            continue
        log_nz = np.log1p(nz)
        q9, q91 = np.percentile(log_nz, [9, 91])
        iqr = q91 - q9
        if np.any(log_nz > q91 + 1.5 * iqr) or np.any(log_nz < q9 - 1.5 * iqr):
            continue
        mu = col.mean()
        sd = col.std()
        if mu > 0 and sd > 1e-12:
            kept.append(j)
            cvs.append(sd / mu)
    order = np.argsort(-np.array(cvs))[:3000]
    sel = [kept[i] for i in order]
    sub = X_norm_full[:, sel].astype(np.float64)
    XS = ((sub - sub.mean(axis=0)) / sub.std(axis=0)).astype(np.float32)
    CS = (XS @ XS.T) / len(sel)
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

def coral_omega2_rank(X_csr, genes, clones):
    vc = pd.Series(clones).value_counts()
    ge2 = vc[vc >= 2].index.to_numpy()
    mask = np.isin(clones, ge2)
    X_m = X_csr[mask, :].astype(np.float64)
    c_m = clones[mask]
    _, inv = np.unique(c_m, return_inverse=True)
    k = int(inv.max() + 1)
    N = len(inv)
    if k < 5 or N < 20:
        return []
    nnz = np.diff(X_m.tocsc().indptr)
    ok = np.where(nnz >= 10)[0]
    D = X_m[:, ok].toarray()
    mu = D.mean(axis=0)
    SSt = ((D - mu) ** 2).sum(axis=0)
    counts = np.bincount(inv).astype(np.float64)
    G_mat = sparse.csr_matrix((np.ones(N), (inv, np.arange(N))), shape=(k, N))
    grp_means = (G_mat @ D) / counts[:, None]
    SSb = (counts[:, None] * ((grp_means - mu[None, :]) ** 2)).sum(axis=0)
    SSw = np.maximum(0.0, SSt - SSb)
    MSw = SSw / max(1, N - k)
    omega2 = np.divide(SSb - (k - 1) * MSw, SSt + MSw, out=np.zeros_like(SSt), where=(SSt + MSw) > 0)
    order = np.argsort(-omega2)
    return genes[ok[order]].tolist()

def fast_powerseek_rank(X_csr, genes):
    X = X_csr.astype(np.float64).copy()
    X.data = np.expm1(X.data)
    rs = np.asarray(X.sum(axis=1)).ravel()
    rs[rs == 0] = 1.0
    X = (sparse.diags(1.0 / rs) @ X).tocsc()
    nc = X.shape[0]
    eff_min = min(100, max(15, int(0.05 * nc)))
    nnz = np.diff(X.indptr)
    cands = np.where(nnz > eff_min)[0]
    kept, cvs = [], []
    for j in cands:
        nz = X.data[X.indptr[j]:X.indptr[j+1]].astype(np.float32)
        if len(nz) == 0:
            continue
        log_nz = np.log1p(nz)
        q9, q91 = np.percentile(log_nz, [9, 91])
        iqr = q91 - q9
        if np.any(log_nz > q91 + 1.5 * iqr) or np.any(log_nz < q9 - 1.5 * iqr):
            continue
        mu = nz.sum() / nc
        sd = np.sqrt(max(0.0, (nz * nz).sum() / nc - mu * mu))
        if mu > 0 and sd > 1e-12:
            kept.append(j)
            cvs.append(sd / mu)
    order = np.argsort(-np.array(cvs))[:3000]
    sel = np.array([kept[i] for i in order])
    D = X[:, sel].toarray().astype(np.float64)
    XS = ((D - D.mean(axis=0)) / D.std(axis=0)).astype(np.float32)
    CG = (XS.T @ XS) / nc
    ev, evec = np.linalg.eigh(CG)
    ev_desc = ev[::-1]
    ev_pos = ev_desc[ev_desc > 1e-9]
    n_max = min(100, len(ev_pos))
    ranks = np.arange(1, n_max + 1, dtype=np.float64)
    lx = np.log10(ranks)
    ly = np.log10(ev_pos[:n_max])
    cnts, r2a = [], []
    for k in range(10, n_max + 1):
        c = np.corrcoef(lx[:k], ly[:k])[0, 1]
        r2 = c * c
        r2a.append(1 - (1 - r2) * (k - 1) / (k - 2))
        cnts.append(k)
    r2a = np.array(r2a)
    sl = np.diff(r2a)
    turns = np.where((sl[:-1] > 0) & (sl[1:] < 0))[0] + 1
    neig = cnts[turns[0]] if len(turns) > 0 else cnts[int(np.argmax(r2a))]
    top_ev = ev[-neig:]
    top_v = evec[:, -neig:]
    delta = np.sum((top_v ** 2) * top_ev[None, :], axis=1)
    return genes[sel[np.argsort(-delta)]].tolist()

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
        if len(nz) == 0:
            continue
        log_nz = np.log1p(nz)
        q9, q91 = np.percentile(log_nz, [9, 91])
        iqr = q91 - q9
        if np.any(log_nz > q91 + 1.5 * iqr) or np.any(log_nz < q9 - 1.5 * iqr):
            continue
        mu = nz.sum() / nc
        sd = np.sqrt(max(0.0, (nz * nz).sum() / nc - mu * mu))
        if mu > 0 and sd > 1e-12:
            kept.append(j)
            cvs.append(sd / mu)
    order = np.argsort(-np.array(cvs))[:3000]
    sel = np.array([kept[i] for i in order])
    D = X[:, sel].toarray().astype(np.float64)
    XS = ((D - D.mean(axis=0)) / D.std(axis=0)).astype(np.float32)
    pcs = PCA(n_components=15, random_state=42).fit_transform(XS)
    st = KMeans(n_clusters=4, n_init=10, random_state=42).fit_predict(pcs)
    return np.array([f"tx_state_{x}" for x in st], dtype=object)

s6 = pd.read_csv("work/perm_data/Suppl_Data_S6_memory_gene_lists_per_method.csv")
s7 = pd.read_csv("work/perm_data/Suppl_Data_S7_consensus_memory_genes.csv")

def get_s6_s7_lists(ds, grp_name):
    s6_g = s6[(s6['dataset'] == ds) & (s6['group'].astype(str) == str(grp_name))]
    s7_g = s7[(s7['dataset'] == ds) & (s7['group'].astype(str) == str(grp_name))].copy()
    rcols = ['rank_CORAL', 'rank_GEMLI', 'rank_Power-Seek', 'rank_ClonePair']
    s7_g['mean_r'] = s7_g[rcols].mean(axis=1)
    s7_g = s7_g.sort_values(['n_methods', 'mean_r'], ascending=[False, True])
    return {
        "PS": s6_g[s6_g['method'] == 'Power-Seek'].sort_values('rank')['gene'].tolist(),
        "CORAL": s6_g[s6_g['method'] == 'CORAL'].sort_values('rank')['gene'].tolist(),
        "GEMLI": s6_g[s6_g['method'] == 'GEMLI'].sort_values('rank')['gene'].tolist(),
        "ClonePair": s6_g[s6_g['method'] == 'ClonePair'].sort_values('rank')['gene'].tolist(),
        "Cons_ge2": s7_g[s7_g['consensus_ge2'] == True]['gene'].tolist(),
    }

print("=== PART A: WITHIN-STATE CROSS-GROUP TRANSFER (0% CLONE OVERLAP, 25x4, G=200, 3 SEEDS) ===", flush=True)
state_transfers = [
    ("Harmange", "E",   "M",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id", "clusterID", ["nres", "primed"]),
    ("Harmange", "M",   "E",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id", "clusterID", ["nres", "primed"]),
    ("Michaels", "T1",  "T2",  "/tmp/perm_h5ad/lineage_datasets/Michaels.h5ad", "batch",      "clone_id", "cell_type", ["Progenitor T Cells", "Myeloid Progenitors"]),
    ("Weinreb",  "4.0", "6.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "clone_id", "Cell type annotation", ["Undifferentiated", "Monocyte"]),
    ("Bandler",  "E13", "E14", "/tmp/perm_h5ad/lineage_datasets/Bandler.h5ad",  "label_age",  "cloneID",  None, ["tx_state_0"]),
]

rows_a = []
for ds, src_g, tgt_g, path, gcol, ccol, scol, states in state_transfers:
    X_src, genes, src_clones, _ = load_h5ad_group(path, gcol, src_g, ccol, scol)
    X_tgt, _, tgt_clones, tgt_states = load_h5ad_group(path, gcol, tgt_g, ccol, scol)
    if ds == "Bandler" and tgt_g == "E14":
        tgt_states = get_bandler_e14_tx_states(X_tgt)
    shared = set(src_clones) & set(tgt_clones)
    src_lists = get_s6_s7_lists(ds, src_g)
    top_src = top_expr_rank_sparse(X_src, genes)
    del X_src
    gc.collect()

    for st in states:
        mask = (tgt_states == st) & (~np.isin(tgt_clones, list(shared)))
        X_st = X_tgt[mask, :]
        c_st = tgt_clones[mask]
        vc = pd.Series(c_st).value_counts()
        elig = vc[vc >= 4].index.to_numpy()
        M_use = min(25, len(elig))
        if M_use < 15:
            print(f"  [SKIP {ds} {src_g}->{tgt_g} | {st}] only {len(elig)} disjoint clones >=4", flush=True)
            continue
        df_c = pd.Series(c_st)
        c_groups = df_c.groupby(df_c).groups
        res_acc = {k: [] for k in ["All_CV3000", "PS", "Cons_ge2", "CORAL", "ClonePair", "GEMLI", "TopExpr_src", "TopExpr_tgt_state", "ov_top200"]}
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
            top_tgt_st = genes[np.argsort(-X_loc.mean(axis=0))].tolist()
            res_acc["ov_top200"].append(len(set(top_src[:200]) & set(top_tgt_st[:200])) / 200.0)
            res_acc["All_CV3000"].append(pt_ari_cv3000(X_loc, c_loc, K=M_use, seed=seed))
            for m in ["PS", "Cons_ge2", "CORAL", "ClonePair", "GEMLI"]:
                res_acc[m].append(pt_ari_exact_G(X_loc, genes, c_loc, src_lists[m], G=200, K=M_use, seed=seed))
            res_acc["TopExpr_src"].append(pt_ari_exact_G(X_loc, genes, c_loc, top_src, G=200, K=M_use, seed=seed))
            res_acc["TopExpr_tgt_state"].append(pt_ari_exact_G(X_loc, genes, c_loc, top_tgt_st, G=200, K=M_use, seed=seed))
        row = {"dataset": ds, "transfer": f"{src_g}->{tgt_g}", "state": st, "M": M_use, "n_elig": len(elig)}
        for k, v in res_acc.items():
            row[k] = round(float(np.nanmean(v)), 4)
        rows_a.append(row)
        print(f"  [{ds:8s} {src_g}->{tgt_g:3s} | {st:20s} M={M_use:2d}] CV3k={row['All_CV3000']:.4f} | PS={row['PS']:.4f} | Cons={row['Cons_ge2']:.4f} | CORAL={row['CORAL']:.4f} | CP={row['ClonePair']:.4f} | TopSrc={row['TopExpr_src']:.4f} | TopTgtSt={row['TopExpr_tgt_state']:.4f} | ov={row['ov_top200']:.1%}", flush=True)
    del X_tgt
    gc.collect()

pd.DataFrame(rows_a).to_csv("work/results/exp5c_within_state_genesets.csv", index=False)

print("\n=== PART B: WITHIN-STATE CLONE-DISJOINT TRAIN/TEST SPLIT (25x4, G=200, 3 SEEDS) ===", flush=True)
split_states = [
    ("Harmange", "E",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id", "clusterID", ["nres", "primed"]),
    ("Harmange", "M",   "/tmp/perm_h5ad/lineage_datasets/Harmange.h5ad", "startID",    "clone_id", "clusterID", ["nres", "primed"]),
    ("Weinreb",  "6.0", "/tmp/perm_h5ad/lineage_datasets/Weinreb.h5ad",  "Time point", "clone_id", "Cell type annotation", ["Undifferentiated"]),
    ("Bandler",  "E14", "/tmp/perm_h5ad/lineage_datasets/Bandler.h5ad",  "label_age",  "cloneID",  None, ["tx_state_0"]),
]

rows_b = []
for ds, grp, path, gcol, ccol, scol, states in split_states:
    X_sub, genes, clones, svals = load_h5ad_group(path, gcol, grp, ccol, scol)
    if ds == "Bandler" and grp == "E14":
        svals = get_bandler_e14_tx_states(X_sub)
    for st in states:
        st_mask = (svals == st)
        c_st = clones[st_mask]
        st_idx_global = np.where(st_mask)[0]
        vc = pd.Series(c_st).value_counts()
        elig = vc[vc >= 4].index.to_numpy()
        M_use = min(25, len(elig))
        df_c = pd.Series(c_st)
        c_groups = df_c.groupby(df_c).groups
        res_acc = {k: [] for k in ["PS_OOS", "CORAL_OOS", "ConsCP_OOS", "TopExpr_train_all", "TopExpr_train_st", "TopExpr_test_st"]}
        for seed in [42, 43, 44]:
            rng = np.random.default_rng(seed)
            test_clones = rng.choice(elig, size=M_use, replace=False)
            train_mask = ~np.isin(clones, list(set(test_clones)))
            X_train = X_sub[train_mask, :]
            c_train = clones[train_mask]
            if X_train.shape[0] > 4000:
                sub_tr = rng.choice(X_train.shape[0], size=4000, replace=False)
                X_train_ps = X_train[sub_tr, :]
            else:
                X_train_ps = X_train
            ps_tr = fast_powerseek_rank(X_train_ps, genes)
            coral_tr = coral_omega2_rank(X_train, genes, c_train)
            p_map = {g: i+1 for i, g in enumerate(ps_tr[:300])}
            c_map = {g: i+1 for i, g in enumerate(coral_tr[:300])}
            both = sorted(set(p_map) & set(c_map), key=lambda g: (p_map[g] + c_map[g]) / 2.0)
            if len(both) < 200:
                p_all = {g: i+1 for i, g in enumerate(ps_tr)}
                c_all = {g: i+1 for i, g in enumerate(coral_tr)}
                common = sorted(set(p_all) & set(c_all), key=lambda g: (p_all[g] + c_all[g]) / 2.0)
                both = common
            top_tr_all = top_expr_rank_sparse(X_train_ps, genes)
            tr_st_mask = train_mask & st_mask
            top_tr_st = top_expr_rank_sparse(X_sub[tr_st_mask, :], genes) if tr_st_mask.sum() >= 50 else None

            local_pos = np.sort(np.concatenate([rng.choice(c_groups[c].to_numpy(), size=4, replace=False) for c in test_clones]))
            test_idx = st_idx_global[local_pos]
            X_loc = X_sub[test_idx, :].astype(np.float64).copy()
            X_loc.data = np.expm1(X_loc.data)
            rs = np.asarray(X_loc.sum(axis=1)).ravel()
            rs[rs == 0] = 1.0
            X_loc = (sparse.diags(1.0 / rs) @ X_loc).toarray().astype(np.float32)
            c_loc = clones[test_idx]
            top_te_st = genes[np.argsort(-X_loc.mean(axis=0))].tolist()

            res_acc["PS_OOS"].append(pt_ari_exact_G(X_loc, genes, c_loc, ps_tr, G=200, K=M_use, seed=seed))
            res_acc["CORAL_OOS"].append(pt_ari_exact_G(X_loc, genes, c_loc, coral_tr, G=200, K=M_use, seed=seed))
            res_acc["ConsCP_OOS"].append(pt_ari_exact_G(X_loc, genes, c_loc, both, G=200, K=M_use, seed=seed))
            res_acc["TopExpr_train_all"].append(pt_ari_exact_G(X_loc, genes, c_loc, top_tr_all, G=200, K=M_use, seed=seed))
            res_acc["TopExpr_train_st"].append(pt_ari_exact_G(X_loc, genes, c_loc, top_tr_st, G=200, K=M_use, seed=seed) if top_tr_st else np.nan)
            res_acc["TopExpr_test_st"].append(pt_ari_exact_G(X_loc, genes, c_loc, top_te_st, G=200, K=M_use, seed=seed))

        row = {"dataset": ds, "group": grp, "state": st, "M": M_use}
        for k, v in res_acc.items():
            row[k] = round(float(np.nanmean(v)), 4) if not np.all(np.isnan(v)) else np.nan
        rows_b.append(row)
        print(f"  [{ds:8s} {grp:3s} | {st:16s} M={M_use:2d}] PS={row['PS_OOS']:.4f} | CORAL={row['CORAL_OOS']:.4f} | ConsCP={row['ConsCP_OOS']:.4f} | TopTrAll={row['TopExpr_train_all']:.4f} | TopTrSt={row['TopExpr_train_st']} | TopTeSt={row['TopExpr_test_st']:.4f}", flush=True)
    del X_sub
    gc.collect()

pd.DataFrame(rows_b).to_csv("work/results/exp5c_within_state_oos_split.csv", index=False)
print("DONE_EXP5C", flush=True)
