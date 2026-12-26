#!/usr/bin/env python3
"""LA02 + LA05: Lean'deki KolL.Uzunluk tanımının Python ikizi, 2-kutuplu katlama ikizi ve açık çizgede kaba kuvvet sınaması.
  python3 -u kolL_ikiz.py          -> kaba + aileler birlikte koşar
  python3 -u kolL_ikiz.py kaba     -> açık çizgede kaba kuvvet çevrim tayfını Uzunluk ve katlama ikiziyle karşılaştırır
                                      (elmas, H1, kap9a, kap9b, kap10 kapakları; Q, R, FD, FS8 atomları; T31..M0 küçük s)
  python3 -u kolL_ikiz.py aileler  -> Ifade.lean + Ifade2.lean hedeflerini (T31..T38, T32, K9, K10, M0) ikiz formülle sınar
Author: Alp Albayrak (December 2026). Zero-dependency brute-force cycle-spectrum verification twin (30 explicit 2-connected cubic graphs)."""
import sys, time

# ---- Lean tanımının ikizi (KolL/Tanim.lean + KolL/Ifade2.lean ile satır satır aynı) ----
Q = (4, (2,), (4,))            # (w, kappa, ic)
R = (2, (1,), ())
def F(P, C): return (2, tuple(p + 2 for p in P), tuple(C))
def genislik(d): return sum(a[0] for a in d)

elmas = ((2, 3), (3, 4))
H1 = ((4, 5), (3, 4, 8, 9, 10))
kap10 = ((2, 5, 8, 9), (3, 4, 5, 6, 8, 9))
kap9a = ((2, 5, 7, 10, 11), (3, 4, 5, 6, 7, 8, 10, 11))
kap9b = ((5, 7), (4, 6, 10, 12, 14))
S8_kapak = ((2, 6, 7), (3, 4, 6, 7))

FD = F((2, 3), (3, 4))                  # F [2, 3] [3, 4]  (Teorem 3.7, k = 6)
FS8 = F((2, 6, 7), (3, 4, 6, 7))        # F [2, 6, 7] [3, 4, 6, 7]  (Teorem 3.8, k = 5)

def tekrar(s, d): return list(d) * s

def uzunluklar(S1, S2, d):
    (P1, C1), (P2, C2) = S1, S2
    L = set()
    n = len(d)
    for i in range(n):
        for j in range(i + 1, n):                      # d = pre ++ a :: (mid ++ b :: post)
            mid = d[i + 1:j]
            for ka in d[i][1]:
                for kb in d[j][1]:
                    L.add(2 + ka + kb + genislik(mid))
    for a in d: L.update(a[2])                         # atom içi çevrimler
    for i in range(n):                                 # d = pre ++ a :: post
        pre, post = d[:i], d[i + 1:]
        for k in d[i][1]:
            for p in P1: L.add(p + 2 + genislik(pre) + k)
            for p in P2: L.add(p + 2 + genislik(post) + k)
    for p in P1:
        for q in P2: L.add(p + q + genislik(d) + 2)
    L.update(C1); L.update(C2)
    return L

# ---- LA05 (ii)-(iii) tümevarımlı 2-kutuplu katlama ikizi ----
def katla_imza(S1, d):
    P, C = set(S1[0]), set(S1[1])
    for w, kappa, ic in d:
        C = C | set(ic) | {p + k + 2 for p in P for k in kappa}
        P = set(kappa) | {p + w for p in P}
    return P, C

def katla_uzunluklar(S1, S2, d):
    P, C = katla_imza(S1, d)
    P2, C2 = S2
    return C | set(C2) | {p + q + 2 for p in P for q in P2}

# ---- Açık çizge kurucusu ve yapı-bağımsız kaba kuvvet basit çevrim sayacı ----
def g6_coz(s):
    data = [ord(c) - 63 for c in s]
    n = data[0]; bits = []
    for d in data[1:]:
        for i in range(5, -1, -1): bits.append((d >> i) & 1)
    adj = [set() for _ in range(n)]; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k += 1
    return adj

def kopru_var(adj_dict):
    nodes = list(adj_dict.keys())
    if not nodes: return True
    idx = {v: i for i, v in enumerate(nodes)}
    adj = [[idx[w] for w in adj_dict[v]] for v in nodes]
    n = len(adj); sira = [-1] * n; low = [0] * n; say = [0]; kop = [False]
    def dfs(v, p):
        sira[v] = low[v] = say[0]; say[0] += 1
        for w in adj[v]:
            if w == p: continue
            if sira[w] == -1:
                dfs(w, v); low[v] = min(low[v], low[w])
                if low[w] > sira[v]: kop[0] = True
            else:
                low[v] = min(low[v], sira[w])
    dfs(0, -1)
    return kop[0] or min(sira) == -1

def cevrim_uzunluklari_yalin(adj):
    """Budamasız yalın DFS basit çevrim sayacı (küçük çizgelerde çapraz denetim için)."""
    ad = sorted(adj, key=repr)
    idx = {v: i for i, v in enumerate(ad)}
    g = [sorted(idx[w] for w in adj[v]) for v in ad]
    n = len(g); L = set(); say = 0
    for s in range(n):
        yol = [s]; gor = [False] * n; gor[s] = True
        yigin = [iter(g[s])]
        while yigin:
            for w in yigin[-1]:
                if w < s: continue
                if w == s:
                    if len(yol) >= 3: L.add(len(yol)); say += 1
                    continue
                if not gor[w]:
                    gor[w] = True; yol.append(w); yigin.append(iter(g[w])); break
            else:
                yigin.pop(); gor[yol.pop()] = False
    return L, say // 2

def cevrim_uzunluklari_kaba(adj):
    """Yapı bilgisi kullanmayan, ulaşılabilirlik budamalı kaba kuvvet basit çevrim sayacı."""
    ad = sorted(adj, key=repr)
    idx = {v: i for i, v in enumerate(ad)}
    g = [sorted(idx[w] for w in adj[v]) for v in ad]
    n = len(g); L = set(); say = 0
    for s in range(n):
        gor = [False] * n; gor[s] = True
        def ulasir(start):
            q = [start]; seen = [False] * n; seen[start] = True
            while q:
                u = q.pop()
                for nb in g[u]:
                    if nb == s: return True
                    if nb > s and not gor[nb] and not seen[nb]:
                        seen[nb] = True; q.append(nb)
            return False
        def dfs(u, uz):
            nonlocal say
            for w in g[u]:
                if w == s:
                    if uz >= 3: L.add(uz); say += 1
                elif w > s and not gor[w]:
                    gor[w] = True
                    if ulasir(w): dfs(w, uz + 1)
                    gor[w] = False
        dfs(s, 1)
    return L, say // 2

def kutup(g6, e):
    """S = çizge eksi e kenarı; (P, C): uçlar arası basit yol uzunlukları ve iç çevrim uzunlukları."""
    a = g6_coz(g6); adj = {v: set(a[v]) for v in range(len(a))}
    x, y = e; assert y in adj[x], ("kenar yok", g6, e)
    adj[x].discard(y); adj[y].discard(x)
    P = set()
    def git(v, gor, uz):
        if v == y: P.add(uz); return
        for w in adj[v]:
            if w not in gor: git(w, gor | {w}, uz + 1)
    git(x, {x}, 0)
    return tuple(sorted(P)), tuple(sorted(cevrim_uzunluklari_kaba(adj)[0]))

def kur_acik(k1, e1, atomlar, k2, e2):
    """S1 (x) A_1 ... A_n (x) S2 açık çizge kurucusu (n = 0 atomsuz doğrudan dikiş dahil)."""
    adj = {}
    def ek(a, b):
        adj.setdefault(a, set()); adj.setdefault(b, set())
        assert a != b and b not in adj[a], ("katli ya da ilmek", a, b)
        adj[a].add(b); adj[b].add(a)
    def kapak(ad, g6, e):
        a = g6_coz(g6)
        for v in range(len(a)):
            for w in a[v]:
                if v < w and (v, w) != (min(e), max(e)): ek((ad, v), (ad, w))
        return (ad, e[0]), (ad, e[1])
    x1, y1 = kapak("S1", k1, e1); x2, y2 = kapak("S2", k2, e2)
    if not atomlar:
        ek(x1, x2); ek(y1, y2)
    else:
        sol, sag = [], []
        for l, t in enumerate(atomlar):
            if t == "Q":
                u, v, up, vp = (l, "u"), (l, "v"), (l, "u'"), (l, "v'")
                ek(u, up); ek(v, vp); ek(u, vp); ek(v, up)
                sol.append((u, v)); sag.append((up, vp))
            elif t == "R":
                u, v = (l, "u"), (l, "v"); ek(u, v)
                sol.append((u, v)); sag.append((u, v))
            else:
                _, g6, e = t.split(":"); e = tuple(int(z) for z in e.split(","))
                u, v = (l, "u"), (l, "v")
                xs, ys = kapak(("F", l), g6, e)
                ek(u, xs); ek(ys, v)
                sol.append((u, v)); sag.append((u, v))
        n = len(atomlar)
        ek(x1, sol[0][0]); ek(y1, sol[0][1])
        for l in range(n - 1):
            ek(sag[l][0], sol[l + 1][0]); ek(sag[l][1], sol[l + 1][1])
        ek(sag[n - 1][0], x2); ek(sag[n - 1][1], y2)
    assert all(len(s) == 3 for s in adj.values()), "kubik degil"
    assert not kopru_var(adj), "2-baglantili degil (kopru ya da kopukluk var)"
    return adj

def kaba():
    t0 = time.time()
    K4, S8, ICQ = "C~", "GCXmd_", "ICQRD_kQ_"
    K9A, K9B = "K?`CRAWK`gGg", "M???FBOw@oAoB_B_?"
    FD_t, FS8_t = f"F:{K4}:0,1", f"F:{S8}:0,3"

    # 1. Kilitli Tanim.lean / Ifade2.lean kapak ve F-dolgu imzalarının açık çizgeden doğrulanması
    D_k = kutup(K4, (0, 1))
    S8_k = kutup(S8, (0, 3))
    H1_k = kutup(ICQ, (2, 8))
    K10_k = kutup(ICQ, (0, 3))
    K9A_k = kutup(K9A, (0, 4))
    K9B_k = kutup(K9B, (3, 10))
    S8b_k = kutup(S8, (1, 6))
    print("Taban 2-kutuplu imzaları (kaba kuvvet -> kilitli Lean sabitleri):")
    for ad, hesap, kilit in (
        ("elmas (C~ - 0,1)", D_k, elmas),
        ("S8 (GCXmd_ - 0,3)", S8_k, S8_kapak),
        ("H1 (ICQRD_kQ_ - 2,8)", H1_k, H1),
        ("kap10 (ICQRD_kQ_ - 0,3)", K10_k, kap10),
        ("kap9a (K?`CRAWK`gGg - 0,4)", K9A_k, kap9a),
        ("kap9b (M???FBOw@oAoB_B_? - 3,10)", K9B_k, kap9b),
    ):
        assert hesap == kilit, (ad, hesap, kilit)
        print(f"  DOGRULANDI {ad:<34} P={list(hesap[0])} C={list(hesap[1])}")

    # 2. Açık çizgeler: LA02'nin 11 örneği + LA04/LA05 tüm kilitli ailelerin küçük s üyeleri + karma kap9a/kap9b/kap10/FD/FS8
    ornekler = [
        # --- LA02 orijinal 11 örnek ---
        ("LA02-01 D-Q-D", (K4, (0, 1)), ["Q"], (K4, (0, 1)), None),
        ("LA02-02 D-RQQQR-D", (K4, (0, 1)), ["R", "Q", "Q", "Q", "R"], (K4, (0, 1)), 7),
        ("LA02-03 D-QRQQRRQ-S8", (K4, (0, 1)), ["Q", "R", "Q", "Q", "R", "R", "Q"], (S8, (0, 3)), None),
        ("LA02-04 T38 s=1", (K4, (0, 1)), ["Q", FS8_t, "Q"], (K4, (0, 1)), 5),
        ("LA02-05 T38 s=2", (K4, (0, 1)), ["Q", FS8_t, "Q"] * 2, (K4, (0, 1)), 5),
        ("LA02-06 T37 s=1", (ICQ, (2, 8)), ["Q", FD_t], (K4, (0, 1)), 6),
        ("LA02-07 T37 s=2", (ICQ, (2, 8)), ["Q", FD_t] * 2, (K4, (0, 1)), 6),
        ("LA02-08 (10,6) s=1", (S8, (1, 6)), ["R", "R", "Q", FD_t], (K4, (0, 1)), None),
        ("LA02-09 karma F-F-R-F", (K4, (0, 1)), [FD_t, FS8_t, "R", FD_t], (S8, (0, 3)), None),
        ("LA02-10 karma S8-ICQ", (S8, (0, 3)), [f"F:{S8}:1,6", "Q", FD_t, FD_t, "Q"], (ICQ, (2, 8)), None),
        ("LA02-11 D-F(H1)-D", (K4, (0, 1)), [f"F:{ICQ}:2,8"], (K4, (0, 1)), None),
        # --- LA05 yeni: s=0 (d=[]) atomsuz sınır, K9, K10, T32, T33, T34, T35 ve karma kap9a/kap9b/kap10 + FD/FS8 ---
        ("LA05-12 T38 s=0 (d=[])", (K4, (0, 1)), [], (K4, (0, 1)), 5),
        ("LA05-13 T37 s=0 (d=[])", (ICQ, (2, 8)), [], (K4, (0, 1)), 6),
        ("LA05-14 T37 s=3", (ICQ, (2, 8)), ["Q", FD_t] * 3, (K4, (0, 1)), 6),
        ("LA05-15 K10 s=0", (K4, (0, 1)), ["R"], (ICQ, (0, 3)), 10),
        ("LA05-16 K10 s=1", (K4, (0, 1)), ["R", "Q", "Q", "R"], (ICQ, (0, 3)), 10),
        ("LA05-17 K10 s=2", (K4, (0, 1)), ["R"] + ["Q", "Q", "R"] * 2, (ICQ, (0, 3)), 10),
        ("LA05-18 K10 s=3", (K4, (0, 1)), ["R"] + ["Q", "Q", "R"] * 3, (ICQ, (0, 3)), 10),
        ("LA05-19 K9 s=0", (K9A, (0, 4)), ["R", "Q", "R", "Q", "R"], (K9B, (3, 10)), 9),
        ("LA05-20 K9 s=1", (K9A, (0, 4)), ["R", "Q", "R", "Q", "R"] + ["Q", "R", "Q", "R", "Q", "R"], (K9B, (3, 10)), 9),
        ("LA05-21 T32 h=2,t=1 (k=8)", (K4, (0, 1)), ["Q"] * 3, (K4, (0, 1)), 8),
        ("LA05-22 T32 h=3,t=1 (k=12)", (K4, (0, 1)), ["Q"] * 5, (K4, (0, 1)), 12),
        ("LA05-23 T33 q=2,s=1 (k=11)", (K4, (0, 1)), ["R"] + ["Q"] * 5 + ["R"], (K4, (0, 1)), 11),
        ("LA05-24 T34 a=3,s=2 (k=14)", (K4, (0, 1)), ["R"] + (["Q"] * 3 + ["R"]) * 2, (K4, (0, 1)), 14),
        ("LA05-25 T35 q=3,s=0 (k=13)", (K4, (0, 1)), ["R", "Q", "R"], (K4, (0, 1)), 13),
        ("LA05-26 T35 q=3,s=1 (k=13)", (K4, (0, 1)), ["R", "Q", "R", "Q", "Q", "R", "Q", "Q", "R", "Q", "R"], (K4, (0, 1)), 13),
        ("LA05-27 kap9a-Q-FD-R-FS8-kap10", (K9A, (0, 4)), ["Q", FD_t, "R", FS8_t], (ICQ, (0, 3)), None),
        ("LA05-28 kap10-FS8-Q-FD-kap9b", (ICQ, (0, 3)), [FS8_t, "Q", FD_t], (K9B, (3, 10)), None),
        ("LA05-29 kap9a-d=[]-kap9b", (K9A, (0, 4)), [], (K9B, (3, 10)), None),
        ("LA05-30 kap9a-FD-FS8-kap9b", (K9A, (0, 4)), [FD_t, FS8_t], (K9B, (3, 10)), None),
    ]
    kotu = 0
    for etiket, (g1, e1), atomlar, (g2, e2), kmod in ornekler:
        adj = kur_acik(g1, e1, atomlar, g2, e2)
        gercek, say = cevrim_uzunluklari_kaba(adj)
        if len(adj) <= 34:
            gercek_yalin, say_yalin = cevrim_uzunluklari_yalin(adj)
            assert gercek == gercek_yalin and say == say_yalin, (etiket, "sayac farki")
        d = []
        for t in atomlar:
            if t == "Q": d.append(Q)
            elif t == "R": d.append(R)
            elif t == FD_t: d.append(FD)
            elif t == FS8_t: d.append(FS8)
            else:
                _, g6, e = t.split(":"); u, v = map(int, e.split(","))
                P, C = kutup(g6, (u, v)); d.append(F(P, C))
        S1, S2 = kutup(g1, e1), kutup(g2, e2)
        formul = uzunluklar(S1, S2, d)
        katla = katla_uzunluklar(S1, S2, d)
        k_ihlal = (kmod is not None and any(l % kmod == 0 for l in gercek))
        tamam = (gercek == formul == katla) and not k_ihlal
        kotu += not tamam
        durum = "ESIT" if tamam else "FARKLI"
        print(f"{durum}  {etiket:<30} |V|={len(adj):>2}  cevrim={say:>6}  |L|={len(gercek):>2}"
              + (f"  ({kmod} katı yok)" if kmod else "")
              + ("" if tamam else f"  gercek^formul={sorted(gercek ^ formul)}  formul^katla={sorted(formul ^ katla)}"))
    print(f"kaba kuvvet karşılaştırması ({len(ornekler)} açık çizge, {time.time()-t0:.2f}s):",
          "TEMİZ" if not kotu else f"{kotu} UYUŞMAZLIK")
    return kotu

def aileler():
    kotu = 0
    def ks(n): return {3, 4, 4 * n + 8} | {4 * j + c for j in range(1, n + 2) for c in (2, 3)}
    for n in range(1, 40):
        L = uzunluklar(elmas, elmas, [Q] * n)
        if L != ks(n) or L != katla_uzunluklar(elmas, elmas, [Q] * n): print("T31 BOZUK n =", n); kotu += 1
    for h in range(2, 30):
        for t in range(0, 5):
            d = [Q] * (h * t + h - 1)
            if any(l % (4 * h) == 0 for l in uzunluklar(elmas, elmas, d)): print("T32 BOZUK", h, t); kotu += 1
    for q in range(1, 30):
        for s in range(0, 5):
            k = 4 * q + 3; d = [R] + tekrar(s, [Q] * (2 * q + 1) + [R])
            if any(l % k == 0 for l in uzunluklar(elmas, elmas, d)): print("T33 BOZUK", q, s); kotu += 1
    for a in range(3, 30):
        for s in range(0, 5):
            k = 4 * a + 2; d = [R] + tekrar(s, [Q] * a + [R])
            if any(l % k == 0 for l in uzunluklar(elmas, elmas, d)): print("T34 BOZUK", a, s); kotu += 1
    for q in range(3, 30):
        for s in range(0, 5):
            k = 4 * q + 1
            d = [Q] * (q - 3) + [R, Q, R] + tekrar(s, [Q] * (q - 1) + [R] + [Q] * (q - 1) + [R, Q, R])
            if any(l % k == 0 for l in uzunluklar(elmas, elmas, d)): print("T35 BOZUK", q, s); kotu += 1
    for s in range(0, 9):
        d37 = tekrar(s, [Q, FD]); d38 = tekrar(s, [Q, FS8, Q])
        d10 = [R] + tekrar(s, [Q, Q, R]); d9 = [R, Q, R, Q, R] + tekrar(s, [Q, R, Q, R, Q, R])
        if any(l % 6 not in (2, 3, 4) for l in uzunluklar(H1, elmas, d37)): print("T37 BOZUK", s); kotu += 1
        if any(l % 5 == 0 for l in uzunluklar(elmas, elmas, d38)): print("T38 BOZUK", s); kotu += 1
        if any(l % 10 == 0 for l in uzunluklar(elmas, kap10, d10)): print("K10 BOZUK", s); kotu += 1
        if any(l % 9 == 0 for l in uzunluklar(kap9a, kap9b, d9)): print("K9 BOZUK", s); kotu += 1
        for S1, S2, dx in ((H1, elmas, d37), (elmas, elmas, d38), (elmas, kap10, d10), (kap9a, kap9b, d9)):
            if uzunluklar(S1, S2, dx) != katla_uzunluklar(S1, S2, dx): print("KATLA BOZUK", s); kotu += 1
    # M0 birleşik tanık eşlemesi (k = 5..60, N = 0, 5, 20)
    def m0_tanik(k, N):
        if k == 5: return elmas, elmas, tekrar(N, [Q, FS8, Q])
        if k == 6: return H1, elmas, tekrar(N, [Q, FD])
        if k == 9: return kap9a, kap9b, [R, Q, R, Q, R] + tekrar(N, [Q, R, Q, R, Q, R])
        if k == 10: return elmas, kap10, [R] + tekrar(N, [Q, Q, R])
        r, q = k % 4, k // 4
        if r == 0: return elmas, elmas, [Q] * (q * N + q - 1)
        if r == 1: return elmas, elmas, [Q] * (q - 3) + [R, Q, R] + tekrar(N, [Q] * (q - 1) + [R] + [Q] * (q - 1) + [R, Q, R])
        if r == 2: return elmas, elmas, [R] + tekrar(N, [Q] * q + [R])
        return elmas, elmas, [R] + tekrar(N, [Q] * (2 * q + 1) + [R])
    for k in range(5, 61):
        for N in (0, 5, 20):
            S1, S2, dm = m0_tanik(k, N)
            Lm = uzunluklar(S1, S2, dm)
            if genislik(dm) < N or any(l % k == 0 for l in Lm) or Lm != katla_uzunluklar(S1, S2, dm):
                print("M0 BOZUK", k, N); kotu += 1
    # sınırların keskinliği (ifadedeki alt sınırlar gerekli mi): bilgi amaçlı
    for ad, f in (("T33 q=0 (k=3)", lambda s: any(l % 3 == 0 for l in uzunluklar(elmas, elmas, [R] + tekrar(s, [Q] + [R])))),
                  ("T34 a=2 (k=10)", lambda s: any(l % 10 == 0 for l in uzunluklar(elmas, elmas, [R] + tekrar(s, [Q] * 2 + [R])))),
                  ("T35 q=2 (k=9)", lambda s: any(l % 9 == 0 for l in uzunluklar(elmas, elmas, [R, Q, R] + tekrar(s, [Q, R, Q, R, Q, R]))))):
        print(f"  bilgi: {ad}: s = 0..4 için k'nin katı var mı -> {[f(s) for s in range(5)]}")
    print("aile ifadeleri (T31..T38, T32, K9, K10 + katlama ikizi):", "TEMİZ" if not kotu else f"{kotu} BOZUK")
    return kotu

if __name__ == "__main__":
    kip = sys.argv[1] if len(sys.argv) > 1 else "hepsi"
    if kip == "hepsi":
        sys.exit(1 if (kaba() or aileler()) else 0)
    sys.exit(1 if {"kaba": kaba, "aileler": aileler}[kip]() else 0)
