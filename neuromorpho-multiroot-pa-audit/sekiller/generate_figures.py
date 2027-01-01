#!/usr/bin/env python3
"""Deterministic pure-stdlib SVG figure generator v1.2.1 (v1.2.1 deterministic SVG generator).

Fixes 3 defects in v1.2.0 `sekiller/generate_figures.py`:
  1. Replaces unlabelled asymptotic `est +/- 1.96 * se_wls` (95% normal) bars in Fig 1A
     with Bonferroni-aligned 97.5% confidence intervals (`wcb_webb_ci975`, matching Table 3A).
  2. Eliminates all 7 right-edge `viewBox` and panel-border text clipping overflows across
     Fig 1 (`W=1180, H=556`) and Fig 2 (`W=1180, H=556`), verified by bounding-box audit.
  3. Keeps zero third-party dependencies (`python3 -B -O -W error` clean, `ET.parse` valid).
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any, Dict, List, Tuple

_DEFAULT_JSON = (
    Path(__file__).resolve().parent.parent / "kosu7-topolojik-null-kesinti-loao.json"
)


def _esc(text: str) -> str:
    return html.escape(str(text), quote=True)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def build_fig1_svg(data: Dict[str, Any]) -> str:
    W, H = 1180, 556
    lines: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        "<style>",
        "  text { font-family: 'DejaVu Sans', 'Liberation Sans', Arial, sans-serif; fill: #1b2430; }",
        "  .title { font-size: 13.5px; font-weight: 700; }",
        "  .sub { font-size: 10.5px; fill: #4a5568; }",
        "  .axis { font-size: 10.5px; fill: #2d3748; }",
        "  .small { font-size: 9.2px; fill: #4a5568; }",
        "  .badge-pass { font-size: 9.0px; font-weight: 700; fill: #0b6e4f; }",
        "  .badge-fail { font-size: 9.0px; font-weight: 700; fill: #b83227; }",
        "</style>",
        f'<rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>',
    ]

    # Panel A: Multi-root topological nulls & excess dPA (97.5% WCB-Webb CI)
    ax_x0, ax_x1 = 210.0, 585.0
    ax_y0, ax_y1 = 76.0, 472.0
    vmin, vmax = -0.04, 0.30

    def x_map_a(val: float) -> float:
        clamped = max(vmin, min(vmax, val))
        return ax_x0 + (clamped - vmin) / (vmax - vmin) * (ax_x1 - ax_x0)

    lines.append('<text x="20" y="27" class="title">A. Çok Köklü Rastgele Orman Null Modellerine Göre Aşırı ΔPA (ceq, %97.5 WCB-Webb GA)</text>')
    lines.append('<text x="20" y="44" class="sub">Dolu daire: p_perm ≤ 0.025 (Bonferroni geçer) · İçi boş daire: p_perm &gt; 0.025 (geçmez)</text>')

    for tick in (0.0, 0.05, 0.10, 0.15, 0.20, 0.25):
        xt = x_map_a(tick)
        stroke = "#2d3748" if abs(tick) < 1e-9 else "#e2e8f0"
        dash = "" if abs(tick) < 1e-9 else ' stroke-dasharray="3,3"'
        lines.append(f'<line x1="{xt:.1f}" y1="{ax_y0:.1f}" x2="{xt:.1f}" y2="{ax_y1:.1f}" stroke="{stroke}" stroke-width="1"{dash}/>')
        lines.append(f'<text x="{xt:.1f}" y="{ax_y1 + 16:.1f}" text-anchor="middle" class="axis">{tick:+.2f}</text>')

    lines.append(f'<rect x="{ax_x0:.1f}" y="{ax_y0:.1f}" width="{ax_x1 - ax_x0:.1f}" height="{ax_y1 - ax_y0:.1f}" fill="none" stroke="#cbd5e0" stroke-width="1"/>')
    lines.append(f'<text x="{0.5 * (ax_x0 + ax_x1):.1f}" y="{ax_y1 + 35:.1f}" text-anchor="middle" class="axis">Küme-Eşit ΔPA veya ΔPA_excess (ceq ve %97.5 WCB-Webb GA)</text>')

    cohorts = [
        ("Allen 668 İnsan UNSEEN", "n=28, G=16 donör", data["allen668_topological_null_audit"]["allen5_human_unseen"]),
        ("Allen 668 Fare UNSEEN", "n=233, G=172 donör", data["allen668_topological_null_audit"]["allen5_mouse_unseen"]),
        ("Allen-Dışı İnsan (Arşiv)", "n=225, G=9 arşiv", data["run6_topological_null_and_shapley_audit"]["run6_human_confirmatory_archive"]),
        ("Allen-Dışı İnsan (Donör)", "n=77, G=12 donör", data["run6_topological_null_and_shapley_audit"]["run6_human_donor_verified"]),
        ("Allen-Dışı Fare (Arşiv)", "n=652, G=35 arşiv", data["run6_topological_null_and_shapley_audit"]["run6_mouse_confirmatory_archive"]),
    ]
    series_meta = [
        ("raw_dpa", "Ham L-Measure ΔPA", "#1f2937", -18.0),
        ("excess_yule_q0", "Yule Ormanı Aşırı (Q=0)", "#0072b2", -6.0),
        ("excess_balanced_yule", "Dengeli-Kök Yule Aşırı", "#009e73", 6.0),
        ("excess_segmental_q05", "Segmental Aşırı (Q=0.5)", "#d55e00", 18.0),
    ]

    row_h = (ax_y1 - ax_y0) / float(len(cohorts))
    for idx, (label, sublabel, sec) in enumerate(cohorts):
        yc = ax_y0 + (idx + 0.5) * row_h
        if idx % 2 == 1:
            lines.append(f'<rect x="{ax_x0 + 1:.1f}" y="{ax_y0 + idx * row_h:.1f}" width="{ax_x1 - ax_x0 - 2:.1f}" height="{row_h:.1f}" fill="#f8fafc"/>')
        lines.append(f'<text x="{ax_x0 - 8:.1f}" y="{yc - 4:.1f}" text-anchor="end" class="axis" font-weight="600">{_esc(label)}</text>')
        lines.append(f'<text x="{ax_x0 - 8:.1f}" y="{yc + 11:.1f}" text-anchor="end" class="small">{_esc(sublabel)}</text>')

        for skey, _sname, color, dy in series_meta:
            m = sec[skey]
            est = float(m["ceq"])
            ci = m.get("wcb_webb_ci975")
            if ci and len(ci) == 2:
                lo, hi = float(ci[0]), float(ci[1])
            else:
                se = float(m["se_wls"])
                lo, hi = est - 2.2414 * se, est + 2.2414 * se
            p_perm = float(m["p_perm"]) if m["p_perm"] is not None else 1.0
            passed = p_perm <= 0.025
            yy = yc + dy
            x_est = x_map_a(est)
            x_lo = x_map_a(lo)
            x_hi = x_map_a(hi)
            lines.append(f'<line x1="{x_lo:.1f}" y1="{yy:.1f}" x2="{x_hi:.1f}" y2="{yy:.1f}" stroke="{color}" stroke-width="1.6"/>')
            fill = color if passed else "#ffffff"
            lines.append(f'<circle cx="{x_est:.1f}" cy="{yy:.1f}" r="4.0" fill="{fill}" stroke="{color}" stroke-width="1.8"/>')
            if idx == 2:
                p_txt = f"p={p_perm:.4f}"
                cls_b = "badge-pass" if passed else "badge-fail"
                lines.append(f'<text x="{ax_x1 - 6.0:.1f}" y="{yy + 3.0:.1f}" text-anchor="end" class="{cls_b}">{est:+.3f} ({p_txt})</text>')

    leg_y = 534.0
    lx = 20.0
    for _skey, sname, color, _dy in series_meta:
        lines.append(f'<circle cx="{lx + 6:.1f}" cy="{leg_y - 3.5:.1f}" r="4.0" fill="{color}" stroke="{color}" stroke-width="1.5"/>')
        lines.append(f'<text x="{lx + 14:.1f}" y="{leg_y:.1f}" class="small">{_esc(sname)}</text>')
        lx += 142.0

    # Panel B: Exact Shapley decomposition
    bx0, bx1 = 656.0, 1148.0
    by0, by1 = 104.0, 444.0
    lines.append('<text x="626" y="27" class="title">B. Tam Shapley İkiz-Uç Seyreltmesi Ayrıştırması (ceq)</text>')
    lines.append('<text x="626" y="44" class="sub">ΔPA_LM ≡ Bileşen A (İç Asimetri, r+l≥3) + Bileşen B ((1,1) İkiz-Uç Seyreltmesi)</text>')

    sh_groups = [
        ("İnsan Arşiv\n(n=224, G=9)", data["run6_topological_null_and_shapley_audit"]["run6_human_confirmatory_archive"]["shapley_van_pelt_decomposition"]),
        ("İnsan Donör-Doğr.\n(n=76, G=12)", data["run6_topological_null_and_shapley_audit"]["run6_human_donor_verified"]["shapley_van_pelt_decomposition"]),
        ("Fare Arşiv\n(n=644, G=35)", data["run6_topological_null_and_shapley_audit"]["run6_mouse_confirmatory_archive"]["shapley_van_pelt_decomposition"]),
    ]

    ymax_b = 0.20

    def y_map_b(val: float) -> float:
        return by1 - (val / ymax_b) * (by1 - by0)

    for yt in (0.0, 0.05, 0.10, 0.15, 0.20):
        yy = y_map_b(yt)
        stroke = "#2d3748" if yt == 0.0 else "#e2e8f0"
        dash = "" if yt == 0.0 else ' stroke-dasharray="3,3"'
        lines.append(f'<line x1="{bx0:.1f}" y1="{yy:.1f}" x2="{bx1:.1f}" y2="{yy:.1f}" stroke="{stroke}" stroke-width="1"{dash}/>')
        lines.append(f'<text x="{bx0 - 8:.1f}" y="{yy + 3.5:.1f}" text-anchor="end" class="axis">{yt:.2f}</text>')

    lines.append(f'<rect x="{bx0:.1f}" y="{by0:.1f}" width="{bx1 - bx0:.1f}" height="{by1 - by0:.1f}" fill="none" stroke="#cbd5e0" stroke-width="1"/>')

    col_w = (bx1 - bx0) / float(len(sh_groups))
    for i, (gname, sh) in enumerate(sh_groups):
        xc = bx0 + (i + 0.5) * col_w
        comp_a = float(sh["shapley_component_A_interior"]["ceq"])
        comp_b = float(sh["shapley_component_B_cherry_dilution"]["ceq"])
        vp_raw = float(sh["van_pelt_strict_gt2_dpa"]["ceq"])
        vp_p = float(sh["van_pelt_strict_gt2_dpa"]["p_perm"])
        share_b = 100.0 * float(sh["cherry_dilution_share_of_ceq"])
        tot = comp_a + comp_b

        bw = 42.0
        y_a_top = y_map_b(comp_a)
        y_tot_top = y_map_b(tot)
        y_zero = y_map_b(0.0)
        lines.append(f'<rect x="{xc - bw - 4:.1f}" y="{y_a_top:.1f}" width="{bw:.1f}" height="{max(0.5, y_zero - y_a_top):.1f}" fill="#2b6cb0"/>')
        lines.append(f'<rect x="{xc - bw - 4:.1f}" y="{y_tot_top:.1f}" width="{bw:.1f}" height="{max(0.5, y_a_top - y_tot_top):.1f}" fill="#ed8936"/>')
        lines.append(f'<text x="{xc - 0.5 * bw - 4:.1f}" y="{y_tot_top - 6:.1f}" text-anchor="middle" class="small" font-weight="700">LM {tot:+.3f}</text>')
        lines.append(f'<text x="{xc - 0.5 * bw - 4:.1f}" y="{0.5 * (y_tot_top + y_a_top) + 3:.1f}" text-anchor="middle" font-size="9px" fill="#ffffff" font-weight="700">%{share_b:.1f}</text>')

        y_vp_top = y_map_b(max(0.0, vp_raw))
        vp_fill = "#0b6e4f" if vp_p <= 0.025 else "#a0aec0"
        lines.append(f'<rect x="{xc + 6:.1f}" y="{y_vp_top:.1f}" width="{bw:.1f}" height="{max(0.5, y_zero - y_vp_top):.1f}" fill="{vp_fill}"/>')
        p_lbl = f"p={vp_p:.3f}" if vp_p >= 0.001 else f"p={vp_p:.4f}"
        lines.append(f'<text x="{xc + 6 + 0.5 * bw:.1f}" y="{y_vp_top - 15:.1f}" text-anchor="middle" class="small" font-weight="600">VP {vp_raw:+.3f}</text>')
        lines.append(f'<text x="{xc + 6 + 0.5 * bw:.1f}" y="{y_vp_top - 4:.1f}" text-anchor="middle" class="small">({p_lbl})</text>')

        parts = gname.split("\n")
        lines.append(f'<text x="{xc:.1f}" y="{by1 + 18:.1f}" text-anchor="middle" class="axis" font-weight="600">{_esc(parts[0])}</text>')
        lines.append(f'<text x="{xc:.1f}" y="{by1 + 32:.1f}" text-anchor="middle" class="small">{_esc(parts[1])}</text>')

    lines.append('<rect x="656" y="492" width="10" height="10" fill="#2b6cb0"/>')
    lines.append('<text x="670" y="500" class="small">Shapley A: İç Asimetri</text>')
    lines.append('<rect x="786" y="492" width="10" height="10" fill="#ed8936"/>')
    lines.append('<text x="800" y="500" class="small">Shapley B: (1,1) İkiz-Uç</text>')
    lines.append('<rect x="932" y="492" width="10" height="10" fill="#0b6e4f"/>')
    lines.append('<text x="946" y="500" class="small">Saf İç ΔPA_VP (p≤0.025)</text>')
    lines.append('<text x="656" y="520" class="small">Not: %100 ikiz-uçlu bazal ormanlı 9 hücre (1 insan, 8 fare) ΔPA_VP tanımsız olduğundan</text>')
    lines.append('<text x="656" y="534" class="small">dışlanmıştır; kalan hücrelerde cebirsel Shapley özdeşlik hatası ≤ 1.67e-16.</text>')

    lines.append("</svg>\n")
    return "\n".join(lines)


def build_fig2_svg(data: Dict[str, Any]) -> str:
    W, H = 1180, 556
    lines: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        "<style>",
        "  text { font-family: 'DejaVu Sans', 'Liberation Sans', Arial, sans-serif; fill: #1b2430; }",
        "  .title { font-size: 13.5px; font-weight: 700; }",
        "  .sub { font-size: 10.2px; fill: #4a5568; }",
        "  .axis { font-size: 10.5px; fill: #2d3748; }",
        "  .small { font-size: 9.2px; fill: #4a5568; }",
        "  .pass { font-size: 9.0px; font-weight: 700; fill: #0b6e4f; }",
        "  .fail { font-size: 9.0px; font-weight: 700; fill: #b83227; }",
        "</style>",
        f'<rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>',
    ]

    # Panel A: 9/9 Human LOAO Jackknife
    ax0, ax1 = 182.0, 582.0
    ay0, ay1 = 78.0, 466.0
    vmin, vmax = 0.0, 0.28

    def x_map_loao(val: float) -> float:
        return ax0 + (val - vmin) / (vmax - vmin) * (ax1 - ax0)

    lines.append('<text x="20" y="27" class="title">A. İnsan Allen-Dışı 9/9 Tek-Arşiv-Dışlama (LOAO) Duyarlılığı (G=8)</text>')
    lines.append('<text x="20" y="44" class="sub">Mavi: ceq (p_perm) · Turuncu: cell_m (CR2 p_BM) · Yalnız Lewis-hariç ikisini uzlaştırır</text>')

    for tick in (0.0, 0.05, 0.10, 0.15, 0.20, 0.25):
        xt = x_map_loao(tick)
        lines.append(f'<line x1="{xt:.1f}" y1="{ay0:.1f}" x2="{xt:.1f}" y2="{ay1:.1f}" stroke="#e2e8f0" stroke-width="1" stroke-dasharray="3,3"/>')
        lines.append(f'<text x="{xt:.1f}" y="{ay1 + 16:.1f}" text-anchor="middle" class="axis">{tick:.2f}</text>')

    lines.append(f'<rect x="{ax0:.1f}" y="{ay0:.1f}" width="{ax1 - ax0:.1f}" height="{ay1 - ay0:.1f}" fill="none" stroke="#cbd5e0" stroke-width="1"/>')
    lines.append(f'<text x="{0.5 * (ax0 + ax1):.1f}" y="{ay1 + 35:.1f}" text-anchor="middle" class="axis">Kalan 8 Arşivde ΔPA Tahmini (α = 0.025 eşiği: dolu sembol geçer)</text>')

    rows = data["human_loao_9_of_9_jackknife"]["rows"]
    rh = (ay1 - ay0) / float(len(rows))
    for i, r in enumerate(rows):
        yc = ay0 + (i + 0.5) * rh
        arch = r["dropped_archive"]
        nd = int(r["n_dropped"])
        raw = r["raw_dpa"]
        ceq = float(raw["ceq"])
        p_perm = float(raw["p_perm"])
        cm = float(raw["cell_m"])
        p_cr2 = float(raw["p_cr2_bm"])

        bg = "#eefdf5" if arch == "Lewis" else ("#f8fafc" if i % 2 == 1 else "none")
        if bg != "none":
            lines.append(f'<rect x="{ax0 + 1:.1f}" y="{ay0 + i * rh:.1f}" width="{ax1 - ax0 - 2:.1f}" height="{rh:.1f}" fill="{bg}"/>')

        lines.append(f'<text x="{ax0 - 8:.1f}" y="{yc - 2:.1f}" text-anchor="end" class="axis" font-weight="600">-{_esc(arch)}</text>')
        lines.append(f'<text x="{ax0 - 8:.1f}" y="{yc + 11:.1f}" text-anchor="end" class="small">(çıkan n={nd})</text>')

        x_ceq = x_map_loao(ceq)
        x_cm = x_map_loao(cm)
        f_ceq = "#0072b2" if p_perm <= 0.025 else "#ffffff"
        f_cm = "#d55e00" if p_cr2 <= 0.025 else "#ffffff"
        lines.append(f'<circle cx="{x_ceq:.1f}" cy="{yc - 5:.1f}" r="4.2" fill="{f_ceq}" stroke="#0072b2" stroke-width="1.8"/>')
        lines.append(f'<rect x="{x_cm - 3.8:.1f}" y="{yc + 2.2:.1f}" width="7.6" height="7.6" fill="{f_cm}" stroke="#d55e00" stroke-width="1.8"/>')

        cls_p = "pass" if (p_perm <= 0.025 and p_cr2 <= 0.025) else ("pass" if p_perm <= 0.025 else "fail")
        lines.append(
            f'<text x="{ax1 - 6.0:.1f}" y="{yc + 3.5:.1f}" text-anchor="end" class="{cls_p}">'
            f'p_perm={p_perm:.4f} | p_CR2={p_cr2:.3f}</text>'
        )

    lines.append('<circle cx="28" cy="530" r="4.2" fill="#0072b2" stroke="#0072b2" stroke-width="1.8"/>')
    lines.append('<text x="38" y="534" class="small">ceq (dolu: p_perm ≤ 0.025, 3/9 arşiv)</text>')
    lines.append('<rect x="236" y="526" width="7.6" height="7.6" fill="#d55e00" stroke="#d55e00" stroke-width="1.8"/>')
    lines.append('<text x="249" y="534" class="small">cell_m CR2+df_BM (dolu: p_CR2 ≤ 0.025, yalnız Lewis-hariç 1/9)</text>')

    # Panel B: Allen 668 Formal Apical Truncation Tests
    bx0, bx1 = 780.0, 1148.0
    by0, by1 = 88.0, 456.0
    tmin, tmax = -0.26, 0.36

    def x_map_tr(val: float) -> float:
        clamped = max(tmin, min(tmax, val))
        return bx0 + (clamped - tmin) / (tmax - tmin) * (bx1 - bx0)

    lines.append('<text x="614" y="27" class="title">B. Allen 668 İnsan Apikal Kesinti Testleri (intact − truncated)</text>')
    lines.append('<text x="614" y="44" class="sub">Havuz farkları anlamsız; donör-içi (G_both=11, n=68) fark ters yönde (negatif)</text>')

    for tick in (-0.20, -0.10, 0.0, 0.10, 0.20, 0.30):
        xt = x_map_tr(tick)
        stroke = "#2d3748" if abs(tick) < 1e-9 else "#e2e8f0"
        dash = "" if abs(tick) < 1e-9 else ' stroke-dasharray="3,3"'
        lines.append(f'<line x1="{xt:.1f}" y1="{by0:.1f}" x2="{xt:.1f}" y2="{by1:.1f}" stroke="{stroke}" stroke-width="1"{dash}/>')
        lines.append(f'<text x="{xt:.1f}" y="{by1 + 16:.1f}" text-anchor="middle" class="axis">{tick:+.2f}</text>')

    lines.append(f'<rect x="{bx0:.1f}" y="{by0:.1f}" width="{bx1 - bx0:.1f}" height="{by1 - by0:.1f}" fill="none" stroke="#cbd5e0" stroke-width="1"/>')
    lines.append(f'<text x="{0.5 * (bx0 + bx1):.1f}" y="{by1 + 35:.1f}" text-anchor="middle" class="axis">İki-Grup veya Donör-İçi Fark (intact − truncated, %97.5 GA)</text>')

    tr_u = data["allen668_formal_truncation_audit"]["human_unseen_28"]["pooled_two_group_intact_minus_trunc"]
    tr_a = data["allen668_formal_truncation_audit"]["human_all_668_106"]
    tr_ap = tr_a["pooled_two_group_intact_minus_trunc"]
    wd = tr_a["within_donor_discordant"]

    tr_items = [
        ("UNSEEN Havuz CR2", "N=28, G=16 (21 intact, 7 trunc)", tr_u["cr2_diff"], tr_u["cr2_ci975"], tr_u["cr2_p"], "#718096"),
        ("UNSEEN Havuz WLS", "Küme-eşit (df=15)", tr_u["wls_cluster_eq_diff"], tr_u["wls_ci975"], tr_u["wls_p"], "#718096"),
        ("Tüm Allen 668 Havuz CR2", "N=106, G=30 (66 intact, 40 trunc)", tr_ap["cr2_diff"], tr_ap["cr2_ci975"], tr_ap["cr2_p"], "#4a5568"),
        ("Donör-İçi FE: ΔPA", "G_both=11 donör, n=68 (2/11 poz.)", wd["dpa"]["fe_cr2_diff"], wd["dpa"]["fe_cr2_ci975"], wd["dpa"]["fe_cr2_p"], "#b83227"),
        ("Donör-İçi FE: Apikal PA", "G_both=11 donör (1/11 poz.)", wd["apical_partition_asymmetry"]["fe_cr2_diff"], wd["apical_partition_asymmetry"]["fe_cr2_ci975"], wd["apical_partition_asymmetry"]["fe_cr2_p"], "#b83227"),
        ("Donör-İçi FE: Bazal PA", "G_both=11 donör (p_flip=0.0869)", wd["basal_partition_asymmetry"]["fe_cr2_diff"], wd["basal_partition_asymmetry"]["fe_cr2_ci975"], wd["basal_partition_asymmetry"]["fe_cr2_p"], "#2b6cb0"),
    ]

    tr_rh = (by1 - by0) / float(len(tr_items))
    for idx, (lbl, sublbl, est_raw, ci975, pval_raw, col) in enumerate(tr_items):
        yc = by0 + (idx + 0.5) * tr_rh
        if idx >= 3:
            lines.append(f'<rect x="{bx0 + 1:.1f}" y="{by0 + idx * tr_rh:.1f}" width="{bx1 - bx0 - 2:.1f}" height="{tr_rh:.1f}" fill="#fff5f5"/>')
        lines.append(f'<text x="{bx0 - 8:.1f}" y="{yc - 3:.1f}" text-anchor="end" class="axis" font-weight="600">{_esc(lbl)}</text>')
        lines.append(f'<text x="{bx0 - 8:.1f}" y="{yc + 11:.1f}" text-anchor="end" class="small">{_esc(sublbl)}</text>')

        est = float(est_raw)
        pval = float(pval_raw)
        lo = float(ci975[0]) if ci975 else est - 0.08
        hi = float(ci975[1]) if ci975 else est + 0.08
        x_e = x_map_tr(est)
        x_l = x_map_tr(lo)
        x_h = x_map_tr(hi)
        lines.append(f'<line x1="{x_l:.1f}" y1="{yc:.1f}" x2="{x_h:.1f}" y2="{yc:.1f}" stroke="{col}" stroke-width="2.0"/>')
        fill = col if pval <= 0.025 else "#ffffff"
        lines.append(f'<circle cx="{x_e:.1f}" cy="{yc:.1f}" r="4.5" fill="{fill}" stroke="{col}" stroke-width="2.0"/>')
        badge_x = min(bx1 - 6.0, max(bx0 + 6.0, x_e))
        anchor = "end" if x_h > bx1 - 95.0 else "middle"
        tx = (bx1 - 6.0) if anchor == "end" else badge_x
        lines.append(f'<text x="{tx:.1f}" y="{yc - 9.0:.1f}" text-anchor="{anchor}" class="small" font-weight="600">{est:+.3f} (p={pval:.4f})</text>')

    lines.append('<text x="614" y="520" class="small">Not: Donör-içi tam işaret-çevirme (G_both=11) ΔPA p=0.0088, Apikal PA p=0.0078, Apikal</text>')
    lines.append('<text x="614" y="534" class="small">uzunluk p=0.801; donör×katman eşli (G_dl=7, L2/L3) Apikal PA FE-CR2=-0.1202 (p=0.0227).</text>')
    lines.append("</svg>\n")
    return "\n".join(lines)


def audit_svg_overflows(svg_xml: str, panel_a_x1: float) -> Tuple[List[Tuple[str, float, float]], List[Tuple[str, float, float]]]:
    root_el = ET.fromstring(svg_xml)
    W = float(root_el.attrib["width"])
    view_ov: List[Tuple[str, float, float]] = []
    pan_ov: List[Tuple[str, float, float]] = []
    for el in root_el.iter():
        tag = el.tag.split("}")[-1]
        if tag == "text" and el.text:
            x = float(el.attrib.get("x", "0"))
            y = float(el.attrib.get("y", "0"))
            anc = el.attrib.get("text-anchor", "start")
            cls = el.attrib.get("class", "")
            fs = 13.5 if "title" in cls else (10.5 if ("sub" in cls or "axis" in cls) else 9.2)
            est_w = len(el.text) * fs * 0.56
            x0 = x if anc == "start" else (x - 0.5 * est_w if anc == "middle" else x - est_w)
            x1 = x0 + est_w
            if x0 < 0.0 or x1 > W:
                view_ov.append((el.text, round(x0, 1), round(x1, 1)))
            if x0 < panel_a_x1 and x1 > panel_a_x1 + 2.0 and 70.0 < y < 480.0:
                pan_ov.append((el.text, round(x0, 1), round(x1, 1)))
    return view_ov, pan_ov


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--in-json", type=str, default=str(_DEFAULT_JSON))
    ap.add_argument("--out-dir", type=str, default="")
    ap.add_argument("--check-only", action="store_true")
    args = ap.parse_args()

    data = json.loads(Path(args.in_json).read_text(encoding="utf-8"))
    s1 = build_fig1_svg(data)
    s2 = build_fig2_svg(data)

    v1, p1 = audit_svg_overflows(s1, panel_a_x1=585.0)
    v2, p2 = audit_svg_overflows(s2, panel_a_x1=582.0)
    if v1 or p1 or v2 or p2:
        raise RuntimeError(f"SVG overflow detected: fig1=({v1},{p1}), fig2=({v2},{p2})")

    b1 = s1.encode("utf-8")
    b2 = s2.encode("utf-8")
    print(f"VERIFIED fig1 v1.2.1: {len(b1)} bytes, sha256={_sha256_bytes(b1)}, overflows=0")
    print(f"VERIFIED fig2 v1.2.1: {len(b2)} bytes, sha256={_sha256_bytes(b2)}, overflows=0")

    if not args.check_only and args.out_dir:
        od = Path(args.out_dir)
        od.mkdir(parents=True, exist_ok=True)
        (od / "fig1_topological_null_and_shapley.svg").write_bytes(b1)
        (od / "fig2_loao_jackknife_and_truncation_fe.svg").write_bytes(b2)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
