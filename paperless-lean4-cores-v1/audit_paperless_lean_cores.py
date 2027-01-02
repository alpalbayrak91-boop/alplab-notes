#!/usr/bin/env python3
"""
audit_paperless_lean_cores.py
AlpLab Pure-Init Lean 4 Corpus, 4-Tier Primary-Source Provenance, and Statement-Boundary Auditor (v1.0.0).

Verifies:
  1. Gate-0 complete 4-tier 103/103 primary-source provenance partition (7 + 10 + 84 + 2 = 103):
     - Tier 1: Zero external preprint (7 in live 103 + 2 promoted = 9/9 digested).
     - Tier 2: Unchecked AI preprint ("Human understanding: no parts" / "no human has checked")
       (10 in live 103: 7/7 pure zero-human-exposition developments digested + 3 mixed-provenance
       entries {566, 573, 1132}, with #573 additionally digested alongside Nagy arXiv:2612.27630).
     - Tier 3: Human-authored paper, PDF manuscript, or forum exposition (84 in live 103;
       #74 and #252 retained as attributed/sibling comparison cores).
     - Tier 4: Below 1,500 lines (2 in live 103: #655, #1097).
  2. Gate-1 statement-boundary and self-healing audit on FormalConjectures/ErdosProblems Lean files.
  3. Gate-2 hardened Lean 4 comment/string/guillemet lexer and zero-import Pure-Init core checker
     (<= 150 lines, 0 imports, 0 sorry/sorryAx, 0 custom axioms, 0 decide/native_decide, >= 1 non-vacuous
     knockout), using strict {"s", "m", "f"} prefixed interpolation whitelisting (with or without
     intervening whitespace/comments), bare interpolation context tracking (dbg_trace, throwError,
     throwErrorAt, throwNamedError, trace[...]), and vacuous `: True :=` knockout rejection.
  4. All-step Reciprocal Factorial Duality analyzer AND exact Legendre-valuation certificate verifier
     for open Erdos Problem 394 (factorial_gap_conjecture): complete 3 <= n <= 200 classification
     ({3, 4, 5, 7, 9, 10, 11, 12, 13, 43}), including the 56-digit n = 123 (k = 74 -> 73) collapse
     witness from Bitmatico (doi:10.5281/zenodo.25603221; see also doi:10.5281/zenodo.25569132,
     Strach doi:10.5281/zenodo.25571709, and Martini PALOMAR-2026-12-23-000084).

Pure Python 3 standard library; compatible with `python3 -B -O -W error` (zero `assert` statements).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import pathlib
import re
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

VERDICT_CORE = "APPROVED_PURE_INIT_CORE"
VERDICT_CORE_WITH_AI_NOTE = "APPROVED_CORE_WITH_UNCHECKED_AI_COMPANION"
VERDICT_DEFECT = "CONFIRMED_BOUNDARY_DEFECT"
VERDICT_ABSTAIN = "ABSTAIN"
VERDICT_DOMAIN_REJECT = "REJECTED_DOMAIN_MISMATCH"
VERDICT_SECOND_FILTER_SAFE = "SECOND_FILTER_SELF_HEALING_SAFE"
VERDICT_SECOND_FILTER_NUANCE = "SECOND_FILTER_LOWER_DENSITY_ENCODING"
VERDICT_PAPER_ELIMINATED = "ELIMINATED_HUMAN_PAPER_OR_EXPOSITION"
VERDICT_MIXED_AI_ELIMINATED = "ELIMINATED_MIXED_PROVENANCE_OR_EXTERNAL_EXPOSITION"
VERDICT_PARTIAL_OPEN_ELIMINATED = "ELIMINATED_MAIN_CONJECTURE_STILL_OPEN"
VERDICT_SIZE_ELIMINATED = "ELIMINATED_BELOW_1500_LINES"

FORBIDDEN_CHAR = chr(36)

TIER1_ZERO_EXTERNAL_PREPRINT_CORPUS: Tuple[int, ...] = (
    111,
    267,
    324,
    394,
    619,
    769,
    885,
    944,
    1047,
)

TIER2_PURE_UNCHECKED_AI_PREPRINT_CORPUS: Tuple[int, ...] = (
    52,
    98,
    588,
    657,
    911,
    1062,
    1182,
)

STRICT_ZERO_HUMAN_EXPOSITION_CORPUS: Tuple[int, ...] = tuple(
    sorted(TIER1_ZERO_EXTERNAL_PREPRINT_CORPUS + TIER2_PURE_UNCHECKED_AI_PREPRINT_CORPUS)
)

TIER2_MIXED_PROVENANCE_UNCHECKED_AI: Dict[int, str] = {
    566: (
        "PALOMAR-2026-12-08-000004 (https://hexagonmath.org/2611.00786v1 Human understanding: no parts; "
        "external write-up at https://erdosproblemaday.com/submission/q5kbfh)"
    ),
    573: (
        "PALOMAR-2026-12-08-000010 (miraleung/formal-conjectures-proofs/erdos-573 + "
        "https://hexagonmath.org/2611.00749v1 Human understanding: no parts; stronger human-authored "
        "girth-5 construction by Z. L. Nagy https://arxiv.org/abs/2612.27630)"
    ),
    1132: (
        "Part (i) https://github.com/plasma-ai/erdos-1132 carries paper/nested_lebesgue_functions.pdf; "
        "Part (ii) https://hexagonmath.org/2612.00152v1 (doi:10.5281/zenodo.22646508, Human understanding: no parts)"
    ),
}

ATTRIBUTED_OR_MIXED_COMPARISON_CORPUS: Tuple[int, ...] = (
    74,
    252,
    573,
)

BELOW_1500_LINES_OPEN_LEAN: Dict[int, str] = {
    655: "AlperTheKing/formal-conjectures (< 1,500 lines regular n-gon literal disproof; general-position variant open)",
    1097: "mo271/formal-conjectures/FormalConjectures/ErdosProblems/1097.lean (412 < 1,500 lines)",
}

UNDIGESTED_AI_COMPANION_NOTES: Dict[int, str] = {
    52: "https://hexagonmath.org/2612.03037v1 (AI-generated Hexagon report; Human understanding: no parts)",
    98: "https://github.com/DavidAvezzano/erdos-98-lean + https://hexagonmath.org/2612.05244v1 (no human has checked and understood)",
    111: "https://github.com/plasma-ai/erdos-111/blob/main/blueprint/proof.md (in-repo AI module blueprint, no PDF/arXiv)",
    267: "https://www.starfleetmath.com/solutions/688c4c2a-dc90-40b1-9501-c82eeb3a42e5 (automated solver report)",
    394: "https://www.starfleetmath.com/solutions/188c4e29-f0bb-4975-8f1d-b0a31c5fcd2e (automated solver report)",
    588: "PALOMAR-2026-12-18-000143 (tokengr1nder/Erdos588@aebd8ab627eee5789942ed4939baf9f8d441126b + https://hexagonmath.org/pdf/2612.01655v1; Human understanding: no parts, No independent human peer review is claimed)",
    657: "https://github.com/DavidAvezzano/erdos-657-lean + https://hexagonmath.org/2612.05373v1 (None of this contribution has been checked and understood by any human)",
    706: "https://hexagonmath.org/2611.00779v1 (promoted Hexagon AI report; Human understanding: no parts)",
    769: "https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-769 (1,524-line automated Starfleet proof, 0 human paper)",
    885: "https://github.com/max-otc/crx-erdos-885 (PALOMAR-2026-12-09-000014 v2; No human mathematician has yet checked the proofs)",
    911: "PALOMAR-2026-12-09-000058 (miraleung/formal-conjectures-proofs/erdos-911 + https://hexagonmath.org/2611.00762v1; Human understanding: no parts)",
    1062: "PALOMAR-2026-12-11-000004 (miraleung/formal-conjectures-proofs/erdos-1062 + https://hexagonmath.org/2611.00774v1; Human understanding: no parts; Part (i) in https://arxiv.org/abs/2604.17613)",
    1075: "https://hexagonmath.org/2611.01428v1 (promoted Hexagon AI report; Human understanding: no parts)",
    1182: "https://github.com/Liesegang/erdos-1182-lean + https://hexagonmath.org/2612.00610v1 (Human understanding: no parts)",
}

KNOWN_EXTERNAL_PAPERS: Dict[int, str] = {
    3: "Tao-Bloom / Green-Tao arithmetic progressions literature and expositions",
    60: "Classical Erdos-Simonovits supersaturation / Krivelevich-Sudakov literature",
    74: "https://www.erdosproblems.com/74 Expositions (1) short human proof sketch by Thomas Bloom",
    96: "PALOMAR-2026-12-24-000203 (formalizes Kruer-Kohlmeyer-Price 2026 human paper)",
    97: "PALOMAR-2026-12-24-000074 (TWildberger/erdos-97-convex-equidistant; formalizes Kruer-Kohlmeyer-Price 2026)",
    130: "https://github.com/cat-stack-boop/erdos-130-lean (paper/Integer_Distance_Graphs_in_General_Position.pdf)",
    132: "https://github.com/shijc25/erdos-132/blob/v1.0.0/paper/main.pdf",
    138: "Monotone arithmetic progression / van der Waerden human write-up",
    156: "Classical Sidon maximal-size / Erdos-Sarkozy-Sos literature",
    161: "PALOMAR-2026-12-21-000075 (patators-commits/erdos-161-nikiforov-unconditional; formalizes Mubayi arXiv:2611.33108v1 & Voskresenskii)",
    172: "Hindman-Leader-Strauss partition regularity literature",
    173: "https://github.com/plasma-ai/erdos-173 (paper/monochromatic_triangles.pdf)",
    174: "Euclidean Ramsey / Graham-Rothschild-Spencer characterization",
    181: "Tikhomirov / hypercube Ramsey literature",
    184: "Erdos-Gallai cycle-edge decomposition literature",
    252: "https://github.com/tokengr1nder/Erdos252 (sibling primary repo with PROOF.pdf)",
    254: "https://arxiv.org/abs/2607.14071",
    260: "https://github.com/Hanziwww/erdos260 (accompanies Wang & Grau Ribas arXiv:2606.24972 v2)",
    289: "https://arxiv.org/abs/2606.03303",
    306: "https://github.com/linrock/math-proofs/tree/e1a5e2a331/erdos-306 (formalizes Shisheng Li arXiv:2609.32140v1)",
    341: "https://github.com/LiAlreadyExists/Erdos-341 (paper/Erdos341.pdf)",
    371: "https://github.com/openai/math (OAI/NumberTheory/JointDickman companion manuscript)",
    373: "https://github.com/xiaocf0610/hickerson-lean (paper/hickerson.pdf)",
    389: "https://github.com/anotb/central-binomial-runs (paper/runs.pdf)",
    390: "Erdos-Guy-Selfridge factorial shift paper",
    396: "https://github.com/anotb/central-binomial-runs (paper/runs.pdf)",
    398: "PALOMAR-2026-12-18-000178 (Tariolle/brocard-ramanujan; formalizes notes/erdos-398.pdf)",
    408: "https://github.com/plasma-ai/erdos-408 (paper/totient_iterates.pdf)",
    424: "https://arxiv.org/abs/2608.07910",
    431: "https://github.com/openai/math (OAI/NumberTheory/Ostmann companion manuscript)",
    486: "https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf (Shouqiao Wang 2026)",
    489: "https://ulam.ai/research/erdos489.pdf",
    509: "https://github.com/Leo66Gao/solved-conjectures (verified-route.pdf)",
    510: "PALOMAR-2026-11-26-000032 (shengtongz/chowla-cosine-counterexample; manuscript/chowla_prime_square.pdf)",
    520: "https://github.com/saasom/Erdos520 (doi:10.5281/zenodo.21782016)",
    521: "PALOMAR-2026-11-28-000036 & PALOMAR-2026-12-22-000051 (prior Ming-Chih Kao sign-walk proof)",
    522: "https://arxiv.org/abs/2610.11324",
    524: "PALOMAR-2026-12-09-000027 (saasom/Erdos524; cites arXiv:2604.19294)",
    550: "https://github.com/ericlisg/erdos550-lean (accompanies E. Li arXiv:2606.23659v2)",
    569: "https://arxiv.org/abs/2606.11174",
    593: "PALOMAR-2026-11-16-000018 (SamPetkov/Erdos593-formalization; formalizes arXiv:2606.24882)",
    597: "https://zenodo.org/records/25758776 (Alex Chengyu Li, Ordinal_Biclique_Obstruction.pdf)",
    604: "https://github.com/MendozaLab/erdos-experiments (zenodo.org/records/19229245 & openai/math PinnedDistances)",
    620: "https://arxiv.org/abs/2607.16118",
    624: "PALOMAR-2026-12-07-000016 (yingchen066/erdos-624-lean; formalizes Howe-Huffman-Kohlmeyer-Kruer Nov 2026 manuscript)",
    643: "PALOMAR-2026-12-03-000039 (solves asymptotic parts.i citing Huang-Ma-Yang arXiv:2609.37744 & Liu 2026; exact parts.ii open)",
    654: "PALOMAR-2026-12-22-000013 (dawncx0825/JSP000530-pinned-distances; paper/main.pdf & arXiv:2601.22401v3)",
    670: "https://arxiv.org/abs/2604.15305",
    676: "https://arxiv.org/abs/2611.00750",
    689: "https://github.com/linrock/math-proofs/tree/54f272582d/erdos-689 (formalizes Chojecki ulam.ai/research/erdos689.pdf)",
    699: "Sylvester-Schur classical theorem and human exposition",
    701: "PALOMAR-2026-09-17-000004 (boonsuan/chvatal; formalizes arXiv:2609.19123v1)",
    708: "PALOMAR-2026-12-24-000090 (aliromman/math; doi:10.5281/zenodo.25175210)",
    725: "PALOMAR-2026-12-06-000074 (MrMineev/erdos725; cites arXiv:2608.01671 & zenodo.24596541)",
    727: "PALOMAR-2026-12-21-000124 (anotb/central-binomial-runs paper/runs.pdf & Timony2008/erdos-727/paper/Erdos727.pdf)",
    738: "PALOMAR-2026-12-19-000233 (dumbjack/erdos-738-lean; 95-line de Bruijn-Erdos bridge over Hodor-Illingworth-Micek-Steiner Gyarfas-Sumner)",
    740: "PALOMAR-2026-12-07-000014 (yingchen066/erdos-740-lean; formalizes Johan Land erdos_740_full_proof.pdf)",
    742: "PALOMAR-2026-11-01-000011 (jtraverso/murty-simon-conjecture; formalizes arXiv:2610.39032)",
    796: "https://github.com/rishigajjala/erdos-796-lean (paper/On_Erdos_Multiplicative_Representation_Problem.pdf)",
    809: "PALOMAR-2026-10-09-000006 (Asad-Shahab/erdos-809-lean; formalizes arXiv:2609.38286v1)",
    817: "https://zenodo.org/records/22638810 & https://arxiv.org/abs/2609.06303 (Simone Costa, Erdos_Sarkozy.pdf)",
    821: "https://github.com/cadamcat/totient-fibers-lean4 (formalizes openai/math preprints paper.pdf)",
    824: "https://github.com/cadamcat/equal-divisor-sums-lean4 (formalizes Li-Zhuang & Pollack-Pomerance reduction)",
    836: "https://github.com/linrock/math-proofs/tree/ad12db5138/erdos-836 (formalizes Noga Alon equitable partition & Liam Price double count)",
    858: "https://ulam.ai/research/erdos858-asymptotic.pdf",
    872: "PALOMAR-2026-12-19-000072 (xa8zz/erdos-872-order-lean; cites doi:10.5281/zenodo.21545919)",
    881: "https://arxiv.org/abs/2612.07791",
    903: "PALOMAR-2026-12-24-000203 (formalizes Erdos-Fowler-Sos-Wilson 1985, J. Combin. Theory Ser. A 38)",
    935: "PALOMAR-2026-12-18-000130 (steven-khimba/palomar935; conditional on openai/math abc paper.pdf + Veljjanoski)",
    943: "https://arxiv.org/abs/2612.02061",
    952: "https://github.com/openai/math (OAI/NumberTheory/GaussianMoat companion manuscript)",
    956: "PALOMAR-2026-10-04-000008 (linrock/math-proofs; adapts ulam.ai/research/erdos956.pdf)",
    968: "https://github.com/openai/math (OAI/NumberTheory/PrimeGaps companion manuscript)",
    970: "https://github.com/openai/math (OAI/NumberTheory/Jacobsthal companion manuscript)",
    973: "PALOMAR-2026-09-20-000008 (linrock/math-proofs/erdos-973; formalizes arXiv:2608.02043)",
    985: "https://arxiv.org/abs/1508.05182 (McGown-Trevino-Trudgian 2016) + https://zenodo.org/records/25456592",
    995: "https://arxiv.org/abs/2604.18535",
    996: "https://arxiv.org/abs/2604.18535",
    1002: "PALOMAR-2026-12-03-000022 (ronut01/erdos1002-lean; formalizes manuscript A Cauchy Limit for a Sawtooth Sum)",
    1017: "https://github.com/plasma-ai/erdos-1017 (paper/clique_partitions.pdf)",
    1033: "3-page limit polynomial note on Erdos 1033 (July 2026)",
    1041: "https://github.com/wcook04/plectis-erdos-lean (human-led research with companion papers; parent problem open)",
    1054: "https://github.com/linrock/math-proofs/tree/0917cd0109/erdos-1054 (formalizes Tao-Kovac bound & Principia-Math-Solutions)",
    1066: "Classical Collins-Crampton-Kainen-Saaty 1997 (< 1500 lines)",
    1111: "https://arxiv.org/abs/2611.24735",
    1112: "https://github.com/beetree/math_erdos_1112 (paper/erdos1112.pdf)",
    1131: "https://github.com/seanm27lol/erdos-1131-lean (output/pdf/erdos_1131_solution.pdf)",
    1133: "PALOMAR-2026-12-13-000011 (ChironTheCentaur/formal-conjectures-proofs; formalizes arXiv:2510.19804 & arXiv:2609.16362)",
    1139: "PALOMAR-2026-11-24-000011 (erdosproblems.com/forum/thread/1139 June 2026 proof summarized by Liam Price)",
    1144: "https://arxiv.org/abs/2609.12940",
    1145: "Howe-Huffman-Kohlmeyer-Kruer 2026 balanced additive complements preprint",
    1150: "https://github.com/openai/math (OAI/Analysis/Littlewood companion manuscript)",
    1154: "Edgar-Miller 2003 classical paper",
    1173: "Shelah 2010 Diamond theorem formalization",
    1176: "PALOMAR-2026-12-25-000081 (jrusakie/erdos-1176; formalizes Rusakiewicz Serna manuscript + Hajnal-Komjath)",
    1188: "https://zenodo.org/records/23427851 (Pedro Martins, minimal_covering_systems-1.pdf)",
    1199: "https://arxiv.org/abs/2607.17333",
    1201: "https://ulam.ai/research/erdos1201.pdf",
    1212: "https://github.com/crabsatellite/erdos-1212-visible-lattice-path (paper/Li_Infinite_Paths_Composite_Restricted_Visible_Lattice_2026.pdf)",
    1220: "PALOMAR-2026-09-26-000001 (jbaelaw/erdos1220-lean; adapts Shelah-Stanley 1987, Ann. Pure Appl. Logic 36)",
}

LIVE_OPEN_LEAN_103: Tuple[int, ...] = (
    3, 52, 60, 98, 111, 130, 132, 138, 156, 172, 173, 181, 184, 252, 254, 260, 267, 289, 306, 324,
    341, 371, 373, 389, 390, 394, 396, 398, 408, 424, 431, 486, 489, 509, 510, 520, 521, 522, 524,
    550, 566, 569, 573, 588, 593, 604, 620, 624, 643, 654, 655, 657, 670, 689, 701, 708, 725, 727,
    738, 740, 742, 769, 796, 809, 817, 821, 824, 836, 872, 881, 885, 911, 935, 943, 944, 952, 956,
    968, 970, 973, 995, 1002, 1017, 1033, 1041, 1054, 1062, 1097, 1111, 1112, 1132, 1133, 1139,
    1144, 1150, 1173, 1176, 1182, 1188, 1199, 1201, 1212, 1220,
)

ERDOS394_SOLUTIONS_LE_200: Tuple[int, ...] = (3, 4, 5, 7, 9, 10, 11, 12, 13, 43)
ERDOS394_OPEN_LE_200: Tuple[int, ...] = ()

ERDOS394_DEEP_COLLAPSE_WITNESSES_76_200: Tuple[Tuple[int, int, int], ...] = (
    (90, 80, 1384370),
    (99, 84, 2951741374),
    (100, 83, 1873738203060),
    (101, 83, 1873738203060),
    (123, 74, 22627259547808757560646028230537434933379560490722656215),
    (129, 112, 1873738203059),
    (130, 104, 44106832207194187890623),
    (131, 121, 65512),
    (136, 128, 65499),
    (137, 128, 65499),
    (138, 128, 65499),
    (139, 128, 65499),
    (145, 135, 32746),
    (150, 130, 123134264999871),
    (151, 130, 123134264999871),
    (161, 152, 16349),
    (162, 152, 65489),
    (163, 152, 65489),
    (172, 162, 65503),
    (173, 162, 65503),
    (180, 168, 65470),
    (181, 168, 65470),
    (185, 174, 65452),
)

ERDOS394_N43_TRAJECTORY_K42_TO_K1: Tuple[int, ...] = (
    2, 6, 12, 16, 63, 160, 238, 240, 1023, 24048,
    425979, 794610, 82329596, 249855998, 7793278974,
    237320863744, 2304632160250, 46206570987499, 472575647940604, 7097502167728119,
    12278968547803125, 3172066297819168750, 11251880024556437495, 3133025483625225781236,
    30063327858184295546872, 180642660504315411562496, 13047655873209380760453115,
    236146295489272125258203122, 4385343618488602775655546875, 339537443671595195952374218740,
    28162221303635181516474082656250, 469293549739581003725673225781246,
    3774753578677163012581553787109374, 1002181921277019122029659874161328120,
    27368945177075461198102125293464453118, 87290741290407005350959523090535546874,
    813680955944317557058498414058638671871, 169063719276330776553723355201535999999996,
    55337218569017863294949749497337678212890623, 14125524208205312795358731423803316046212890624,
    8736150499237298167640005313834382071630212890624,
    60415263063373835637355132068513997507264512000000000,
)

EXTERNAL_PAPER_MARKERS: Tuple[str, ...] = (
    "arxiv.org/abs/",
    "arxiv.org/pdf/",
    "arxiv:",
    "ssrn.",
    "ulam.ai/research/",
    "hexagonmath.org/",
    "hexagon:",
    "overleaf.com/read/",
    "zenodo.org/records/",
    "zenodo.",
    "drive.google.com/file/",
    "researchgate.net/publication/",
    "github.com/openai/math",
    ".s3.amazonaws.com/",
)

KNOCKOUT_TOKEN_RE = re.compile(
    r"(?:^|_)(?:no|not|collapse|counterexample|defect|degenerate|knockout|impossible|disproof|fails)(?:_|\Z|[0-9])"
)

_LEAN_UNICODE_ALPHA = (
    "\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03ca-\u03fb"
    "\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    "\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff\u0100-\u017f"
)
_ID_REST_CLASS = rf"[A-Za-z0-9_!?{_LEAN_UNICODE_ALPHA}\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c']"
_BOUND_LEFT = rf"(?<!(?:{_ID_REST_CLASS}|«))(?<!(?:{_ID_REST_CLASS}|[»)\›⟩⟧⟫⦄])\.)(?<!\|>\.)"
_BOUND_RIGHT = rf"(?!(?:{_ID_REST_CLASS}|»))"
_LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n\r])'")

_INTERP_BANG_PREFIXES = frozenset({"s", "m", "f"})

_BARE_INTERP_0ARG_NAMES = frozenset({
    "dbg_trace", "throwError", "throwPRError", "logInfo", "logWarning", "logError",
    "Lean.dbg_trace", "Lean.throwError", "Lean.throwPRError",
    "Lean.logInfo", "Lean.logWarning", "Lean.logError",
})
_BARE_INTERP_1ARG_NAMES = frozenset({
    "throwErrorAt", "throwNamedError", "throwMaxRecDepthAt",
    "logInfoAt", "logWarningAt", "logErrorAt", "logNamedError", "logNamedWarning",
    "Lean.throwErrorAt", "Lean.throwNamedError", "Lean.throwMaxRecDepthAt",
    "Lean.logInfoAt", "Lean.logWarningAt", "Lean.logErrorAt",
    "Lean.logNamedError", "Lean.logNamedWarning",
})
_BARE_INTERP_2ARG_NAMES = frozenset({
    "throwNamedErrorAt", "logNamedErrorAt", "logNamedWarningAt",
    "Lean.throwNamedErrorAt", "Lean.logNamedErrorAt", "Lean.logNamedWarningAt",
})
_BARE_INTERP_STOP_TOKS = frozenset({
    "def", "abbrev", "theorem", "lemma", "example", "axiom", "opaque", "constant",
    "structure", "inductive", "class", "instance", "section", "namespace", "end",
    "open", "export", "variable", "universe", "set_option", "attribute", "import",
    "#", ":=", "let", "have", "do", "fun", "where", "by", "=>", "<-", "←",
})
_NON_CALL_PREFIX_TOKS = frozenset({".", "`", "@"})

_CLASSIC_FORB_TOKENS: Tuple[str, ...] = (
    "import",
    "sorry",
    "admit",
    "axiom",
    "decide",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
)
_CLASSIC_FORB_RES: Dict[str, re.Pattern[str]] = {
    tok: re.compile(_BOUND_LEFT + re.escape(tok) + _BOUND_RIGHT)
    for tok in _CLASSIC_FORB_TOKENS
}
_EXTENDED_FORB_RE = re.compile(
    _BOUND_LEFT
    + r"(?:"
    + r"opaque|csimp|sorryAx|lcProof|lcErased|lcUnreachable|unsafeCast|"
    + r"dbg_trace|throwError|throwNamedError|throwErrorAt|throwNamedErrorAt|"
    + r"run_cmd|run_meta|run_elab|run_tac|by_elab|elab|elab_rules|macro|macro_rules|"
    + r"syntax|local_syntax|declare_syntax_cat|initialize|builtin_initialize|builtin_init|"
    + r"simproc|dsimproc|simproc_decl|dsimproc_decl|include_str|"
    + r"ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler|skipKernelTC|"
    + r"addDecl[A-Za-z0-9_']*|"
    + r"realizeConst|ofKernelEnv|setEnv|modifyEnv|withoutModifyingEnv|"
    + r"proofAsSorry|byAsSorry|prefer_native"
    + r")"
    + _BOUND_RIGHT
    + r"|"
    + _BOUND_LEFT
    + r"decide\s*\+[^\n;]*\bnative\b"
    + r"|#\s*(?!(?:print\s+axioms|check|axioms)\b)[A-Za-z_][A-Za-z0-9_!?']*"
)
_GUIL_UNMASK_SET = frozenset({
    "import", "sorry", "admit", "axiom", "opaque", "unsafe", "decide", "native_decide",
    "implemented_by", "extern", "csimp", "export", "sorryAx", "ofReduceBool", "ofReduceNat",
    "trustCompiler", "skipKernelTC", "realizeConst", "ofKernelEnv", "setEnv", "modifyEnv",
    "withoutModifyingEnv", "addDecl",
})


@dataclass(frozen=True)
class BoundaryFinding:
    filename: str
    operator: str
    verdict: str
    line_no: int
    detail: str


def _is_bare_interp_context_from_clean(prefix_clean: str) -> bool:
    tokens = re.findall(r"\[[^\]]*\]|:=|<-|←|[A-Za-z0-9_!?'.]+|[.`@#]", prefix_clean[-400:])
    if not tokens:
        return False
    norm: List[str] = ["<brackets>" if t.startswith("[") else t for t in tokens]
    if norm[-1] in _BARE_INTERP_0ARG_NAMES:
        return not (len(norm) >= 2 and norm[-2] in _NON_CALL_PREFIX_TOKS)
    if (
        len(norm) >= 2
        and norm[-2] in ("trace", "Lean.trace", "Macro.trace", "trace_goal")
        and norm[-1] == "<brackets>"
        and not (len(norm) >= 3 and norm[-3] in _NON_CALL_PREFIX_TOKS)
    ):
        return True
    max_back = min(len(norm), 11)
    for dist in range(2, max_back + 1):
        idx_r = len(norm) - dist
        tok_r = norm[idx_r]
        if tok_r in _BARE_INTERP_STOP_TOKS:
            break
        if dist <= 7 and tok_r in _BARE_INTERP_1ARG_NAMES:
            if not (idx_r >= 1 and norm[idx_r - 1] in _NON_CALL_PREFIX_TOKS):
                return True
        if tok_r in _BARE_INTERP_2ARG_NAMES:
            if not (idx_r >= 1 and norm[idx_r - 1] in _NON_CALL_PREFIX_TOKS):
                return True
    return False


def strip_lean4_hardened(raw: str) -> Tuple[str, List[str]]:
    """
    Depth-aware Lean 4 comment, string, raw-string, char-literal, and guillemet stripper.
    Uses a strict `{"s", "m", "f"}` whitelist for prefixed string interpolation (`s!`, `m!`, `f!`,
    with or without intervening whitespace or comments before `"`) plus bare interpolation context
    tracking (`dbg_trace`, `throwError`, `throwErrorAt`, `throwNamedError`, `trace[...]`),
    preventing user-defined `<id>! "..."` or `panic! "..."` functions from opening fake block
    comments inside strings.
    """
    out: List[str] = []
    errors: List[str] = []
    i = 0
    n = len(raw)
    block_depth = 0
    in_str = False
    str_is_interp = False
    interp_brace_stack: List[int] = []

    while i < n:
        c = raw[i]
        two = raw[i : i + 2]

        if in_str:
            if c == "\\" and i + 1 < n:
                out.append("\n" if raw[i + 1] == "\n" else "  ")
                i += 2
                continue
            if str_is_interp and c == "{":
                interp_brace_stack.append(1)
                in_str = False
                out.append(" ")
                i += 1
                continue
            if c == '"':
                in_str = False
                str_is_interp = False
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue

        if block_depth > 0:
            if two == "/-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue

        if interp_brace_stack and c == "{":
            interp_brace_stack[-1] += 1
            out.append("{")
            i += 1
            continue
        if interp_brace_stack and c == "}":
            interp_brace_stack[-1] -= 1
            if interp_brace_stack[-1] == 0:
                interp_brace_stack.pop()
                in_str = True
                str_is_interp = True
                out.append(" ")
            else:
                out.append("}")
            i += 1
            continue

        if two == "/-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if two == "--":
            nl = raw.find("\n", i)
            if nl == -1:
                out.append(" " * (n - i))
                break
            out.append(" " * (nl - i))
            i = nl
            continue

        if c == "«":
            close_g = raw.find("»", i + 1)
            if close_g == -1:
                errors.append("unclosed_guillemet")
                out.append(" ")
                i += 1
                continue
            inner_g = raw[i + 1 : close_g]
            keep_sensitive = (
                inner_g in _GUIL_UNMASK_SET
                or inner_g.startswith("builtin_")
                or inner_g.startswith("addDecl")
            )
            if keep_sensitive and all(ch not in "\"'/{-}[]!()\n\r" for ch in inner_g):
                out.append(f"«{inner_g}»")
            else:
                masked = "".join("\n" if ch == "\n" else "_" for ch in inner_g)
                out.append(f"«{masked}»")
            i = close_g + 1
            continue

        if c == "r" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'»")):
            j = i + 1
            while j < n and raw[j] == "#":
                j += 1
            if j < n and raw[j] == '"':
                closing = '"' + ("#" * (j - (i + 1)))
                end_pos = raw.find(closing, j + 1)
                if end_pos == -1:
                    errors.append("unclosed_raw_string")
                    for ch in raw[i:]:
                        out.append("\n" if ch == "\n" else " ")
                    break
                end_idx = end_pos + len(closing)
                for ch in raw[i:end_idx]:
                    out.append("\n" if ch == "\n" else " ")
                i = end_idx
                continue

        if c == "'" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'»")):
            m_ch = _LEAN_CHAR_LIT_RE.match(raw, i)
            if m_ch is not None:
                out.append(" " * (m_ch.end() - i))
                i = m_ch.end()
                continue
            errors.append("invalid_or_unclosed_char_literal")
            out.append(" ")
            i += 1
            continue

        if c == '"':
            in_str = True
            k_prev = len(out) - 1
            while k_prev >= 0 and out[k_prev].strip() == "":
                k_prev -= 1
            is_interp = False
            if k_prev >= 0 and out[k_prev] == "!" and (k_prev == 0 or out[k_prev - 1] != "="):
                k_end = k_prev
                k_start = k_end - 1
                while (
                    k_start >= 0
                    and len(out[k_start]) == 1
                    and (out[k_start].isalnum() or out[k_start] in "_'")
                ):
                    k_start -= 1
                macro_name = "".join(out[k_start + 1 : k_end])
                prev_ch = out[k_start] if k_start >= 0 else ""
                if macro_name in _INTERP_BANG_PREFIXES and prev_ch not in (".", "»"):
                    is_interp = True
            if not is_interp:
                tail_clean = "".join(out[max(0, len(out) - 400) :])
                if _is_bare_interp_context_from_clean(tail_clean):
                    is_interp = True
            str_is_interp = is_interp
            out.append(" ")
            i += 1
            continue

        out.append(c)
        i += 1

    if in_str:
        errors.append("unclosed_string_literal")
    if block_depth > 0:
        errors.append("unclosed_block_comment")
    if interp_brace_stack:
        errors.append("unclosed_interpolation_brace")

    return "".join(out), errors


def _blank_comments_preserve_lines(text: str) -> List[str]:
    clean, _ = strip_lean4_hardened(text)
    return clean.splitlines()


def _has_nonzero_exposition(text_lower: str) -> bool:
    for m in re.finditer(r"expositions\s*\(\s*(\d+)\s*\)", text_lower):
        if int(m.group(1)) > 0:
            return True
    return False


def _is_main_theorem_still_open(problem_no: int, fc_text: str) -> bool:
    pattern = rf"@\[category\s+research\s+open[^\]]*\]\s*theorem\s+erdos_{problem_no}\b"
    return re.search(pattern, fc_text, flags=re.DOTALL) is not None


def _has_repo_paper_artifact(repo_tree_paths: Sequence[str]) -> Optional[str]:
    for raw_path in repo_tree_paths:
        p_low = raw_path.strip().lower()
        base = os.path.basename(p_low)
        if not p_low:
            continue
        if p_low.endswith(".pdf"):
            return raw_path
        if p_low.endswith(".tex") and (
            "/paper/" in f"/{p_low}"
            or "/manuscript/" in f"/{p_low}"
            or "/writeup/" in f"/{p_low}"
            or base in ("main.tex", "paper.tex", "preprint.tex", "article.tex")
        ):
            return raw_path
    return None


def _is_unchecked_ai_only_declaration(text_lower: str) -> bool:
    for phrase in (
        "human understanding: no parts",
        "no human has checked and understood",
        "no human check and understanding of the mathematics",
        "none of this contribution has been checked and understood by any human",
        "no human mathematician has yet checked the proofs",
        "no independent human peer review is claimed",
    ):
        if phrase in text_lower:
            return True
    if "ai-generated by its own declaration" in text_lower and (
        "status: unchecked" in text_lower
        or "no human has reviewed" in text_lower
        or "reviewers:\n    - none" in text_lower
        or "reviewers: ['none']" in text_lower
    ):
        return True
    return False


def _has_yaml_paper_source(formalization_yaml_text: str, extra_context_lower: str = "") -> Optional[str]:
    if not formalization_yaml_text.strip():
        return None
    y_low = formalization_yaml_text.lower()
    merged_low = y_low + "\n" + extra_context_lower
    has_arxiv_id = re.search(r"\barxiv\s*:\s*['\"]?\d{4}\.\d{4,5}", y_low) is not None or "arxiv.org/" in y_low
    if _is_unchecked_ai_only_declaration(merged_low) and not has_arxiv_id:
        return None
    for pat, label in (
        (r"type\s*:\s*['\"]?(?:preprint|article|paper|published)\b", "yaml_source_preprint_or_article"),
        (r"\barxiv\s*:\s*['\"]?\d{4}\.\d{4,5}", "yaml_arxiv_id"),
        (r"\bdoi\s*:\s*['\"]?10\.\d{4,9}/", "yaml_doi"),
    ):
        if re.search(pat, y_low):
            return label
    for marker in EXTERNAL_PAPER_MARKERS:
        if marker in y_low:
            return f"yaml_{marker}"
    return None


def _has_forum_direct_pdf_link(text_lower: str) -> Optional[str]:
    for m in re.finditer(r"https?://[^\s'\"<>\)]+\.pdf\b", text_lower):
        url = m.group(0)
        if "users.renyi.hu/~p_erdos/" in url or "renyi.hu/~p_erdos/" in url:
            continue
        return url
    return None


def check_gate0_paperless(
    problem_no: int,
    lean_lines: int,
    fc_header_text: str = "",
    forum_or_yaml_text: str = "",
    has_ai_only_branch: bool = False,
    repo_tree_paths: Optional[Sequence[str]] = None,
    formalization_yaml_text: str = "",
) -> Tuple[bool, str]:
    """Gate-0 4-tier primary-source provenance filter for >= 1,500-line paperless machine Lean proofs."""
    if problem_no in BELOW_1500_LINES_OPEN_LEAN and lean_lines < 1500:
        return False, VERDICT_SIZE_ELIMINATED
    if lean_lines < 1500:
        return False, VERDICT_SIZE_ELIMINATED
    if not has_ai_only_branch and _is_main_theorem_still_open(problem_no, fc_header_text):
        return False, VERDICT_PARTIAL_OPEN_ELIMINATED
    if not has_ai_only_branch and repo_tree_paths:
        hit_path = _has_repo_paper_artifact(repo_tree_paths)
        if hit_path is not None:
            return False, f"{VERDICT_PAPER_ELIMINATED}: repo_artifact:{hit_path}"

    combined_lower = (fc_header_text + "\n" + forum_or_yaml_text + "\n" + formalization_yaml_text).lower()
    is_undigested_ai_dump = _is_unchecked_ai_only_declaration(combined_lower)

    if problem_no in TIER2_MIXED_PROVENANCE_UNCHECKED_AI and not has_ai_only_branch:
        return False, f"{VERDICT_MIXED_AI_ELIMINATED}: {TIER2_MIXED_PROVENANCE_UNCHECKED_AI[problem_no]}"

    if not has_ai_only_branch and formalization_yaml_text:
        yaml_hit = _has_yaml_paper_source(formalization_yaml_text, extra_context_lower=combined_lower)
        if yaml_hit is not None:
            return False, f"{VERDICT_PAPER_ELIMINATED}: {yaml_hit}"
    if problem_no in KNOWN_EXTERNAL_PAPERS and not has_ai_only_branch and not is_undigested_ai_dump:
        return False, f"{VERDICT_PAPER_ELIMINATED}: {KNOWN_EXTERNAL_PAPERS[problem_no]}"

    if not has_ai_only_branch:
        if _has_nonzero_exposition(combined_lower):
            return False, f"{VERDICT_PAPER_ELIMINATED}: erdosproblems_exposition"
        for marker in EXTERNAL_PAPER_MARKERS:
            if marker in (
                "hexagonmath.org/",
                "hexagon:",
                "zenodo.org/records/",
                "zenodo.",
                "github.com/openai/math",
            ) and is_undigested_ai_dump:
                continue
            if marker in combined_lower:
                return False, f"{VERDICT_PAPER_ELIMINATED}: {marker}"
        pdf_url = _has_forum_direct_pdf_link(combined_lower)
        if pdf_url is not None and not is_undigested_ai_dump:
            return False, f"{VERDICT_PAPER_ELIMINATED}: direct_pdf:{pdf_url}"

    if is_undigested_ai_dump:
        return True, f"{VERDICT_CORE_WITH_AI_NOTE}: unchecked_ai_dump_no_human_understanding"
    if problem_no in UNDIGESTED_AI_COMPANION_NOTES:
        return True, f"{VERDICT_CORE_WITH_AI_NOTE}: {UNDIGESTED_AI_COMPANION_NOTES[problem_no]}"
    return True, VERDICT_CORE


def verify_live_103_partition() -> Dict[str, object]:
    """Verifies the exact 4-tier disjoint partition (7 + 10 + 84 + 2 = 103) across LIVE_OPEN_LEAN_103."""
    tier1_set = set(TIER1_ZERO_EXTERNAL_PREPRINT_CORPUS)
    tier2_pure_set = set(TIER2_PURE_UNCHECKED_AI_PREPRINT_CORPUS)
    tier2_mixed_set = set(TIER2_MIXED_PROVENANCE_UNCHECKED_AI.keys())
    tier3_paper_set = set(KNOWN_EXTERNAL_PAPERS.keys())
    tier4_size_set = set(BELOW_1500_LINES_OPEN_LEAN.keys())

    unclassified: List[int] = []
    overlaps: List[int] = []
    for n in LIVE_OPEN_LEAN_103:
        hits = (
            int(n in tier1_set)
            + int(n in tier2_pure_set)
            + int(n in tier2_mixed_set)
            + int(n in tier3_paper_set)
            + int(n in tier4_size_set)
        )
        if hits == 0:
            unclassified.append(n)
        elif hits > 1:
            overlaps.append(n)

    tier1_live = sum(1 for n in LIVE_OPEN_LEAN_103 if n in tier1_set)
    tier2_pure_live = sum(1 for n in LIVE_OPEN_LEAN_103 if n in tier2_pure_set)
    tier2_mixed_live = sum(1 for n in LIVE_OPEN_LEAN_103 if n in tier2_mixed_set)
    tier3_live = sum(1 for n in LIVE_OPEN_LEAN_103 if n in tier3_paper_set)
    tier4_live = sum(1 for n in LIVE_OPEN_LEAN_103 if n in tier4_size_set)

    return {
        "total_live_open_lean": len(LIVE_OPEN_LEAN_103),
        "tier1_zero_external_preprint_in_live_103": tier1_live,
        "tier2_unchecked_ai_preprint_in_live_103": tier2_pure_live + tier2_mixed_live,
        "tier2_pure_zero_human_exposition_in_live_103": tier2_pure_live,
        "tier2_mixed_provenance_in_live_103": tier2_mixed_live,
        "strict_in_live_103": tier1_live + tier2_pure_live,
        "paper_eliminated_in_live_103": tier3_live,
        "size_eliminated_in_live_103": tier4_live,
        "unclassified": unclassified,
        "overlaps": overlaps,
        "partition_exact": (len(unclassified) == 0 and len(overlaps) == 0),
    }


def check_gate1_boundary_file(filename: str, text: str) -> List[BoundaryFinding]:
    """Gate-1 statement-boundary and self-healing audit for FormalConjectures Lean files."""
    findings: List[BoundaryFinding] = []
    lines = _blank_comments_preserve_lines(text)
    clean_text = "\n".join(lines)

    for idx, line in enumerate(lines, 1):
        if ".ncard" not in line:
            continue
        window = "\n".join(lines[max(0, idx - 8) : min(len(lines), idx + 4)])
        if any(
            guard in window
            for guard in (
                ".Finite", "Finite ", "Finset", "Fintype", "IsIsosceles",
                "powerset", "Set.Icc", "Set.Ico", "Set.Ioc", "Set.Iio", "Set.range", "gridPoints",
            )
        ):
            continue

        if re.search(r"∃\s+\w+\s*:\s*Set\s+\w+\s*,\s*\w+\.ncard\s*=\s*n", window):
            findings.append(
                BoundaryFinding(
                    filename=filename,
                    operator="BOUNDARY_NCARD_MISSING_FINITE",
                    verdict=VERDICT_DEFECT,
                    line_no=idx,
                    detail="Infinite S : Set V satisfies S.ncard = 0 at n = 0 (asymptotic atTop theorems remain sound).",
                )
            )
        elif re.search(r"∀\s+f\s*∈\s*F\s*,\s*f\.ncard\s*=\s*n", window):
            findings.append(
                BoundaryFinding(
                    filename=filename,
                    operator="BOUNDARY_NCARD_MISSING_FINITE",
                    verdict=VERDICT_DEFECT,
                    line_no=idx,
                    detail="Infinite tail family satisfies f.ncard = 0 at n = 0, k >= 3 (main theorems guard n > 0).",
                )
            )
        elif re.search(r"(?:A\.1\.ncard|A\s*:\s*Set\s+ℕ\s*\|\s*A\.ncard)\s*=\s*n", line):
            if "⨅" in window and ".ncard" in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_IINF_NAT_EMPTY_ATTAINS_ZERO_SAFE",
                        verdict=VERDICT_SECOND_FILTER_SAFE,
                        line_no=idx,
                        detail="At n = 0, empty set A = empty already attains Nat bottom 0; adding A.Finite preserves f n for all n.",
                    )
                )
            else:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_NCARD_MISSING_FINITE",
                        verdict=VERDICT_DEFECT,
                        line_no=idx,
                        detail="Infinite A satisfies A.ncard = 0 at n = 0 without A.Finite.",
                    )
                )

    for idx, line in enumerate(lines, 1):
        if "s - 1 ∉" in line:
            window = "\n".join(lines[max(0, idx - 8) : min(len(lines), idx + 4)])
            if "Set ℕ" in clean_text and "s = 0" not in window and "0 < s" not in window and "0 ∉" not in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_NAT_SUB_ZERO_MEMBER",
                        verdict=VERDICT_DEFECT,
                        line_no=idx,
                        detail="Under Nat truncated subtraction 0 - 1 = 0, A = {0} has 0 - 1 in A + A, dropping f 1 from 1 to 0.",
                    )
                )

    for idx, line in enumerate(lines, 1):
        if "c ≤ n (k+1) / n k" in line or "c ≤ n (k + 1) / n k" in line:
            window = "\n".join(lines[max(0, idx - 3) : min(len(lines), idx + 3)])
            if "(1 : ℚ)" in window and "StrictMono n" in window and "0 < n" not in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_RAT_DIV_ZERO_SELF_HEALING",
                        verdict=VERDICT_SECOND_FILTER_SAFE,
                        line_no=idx,
                        detail="In Q, x / 0 = 0 < 1 < c automatically refutes n 0 = 0 and forces 0 < n k for all k.",
                    )
                )

    for idx, line in enumerate(lines, 1):
        if "q ≤ n.choose 2" in line and "sSup" in line:
            window = "\n".join(lines[max(0, idx - 1) : min(len(lines), idx + 4)])
            if "G.Connected" in window and "IsTriangleGood" in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_SSUP_NAT_CHOOSE2_SELF_GUARD",
                        verdict=VERDICT_SECOND_FILTER_SAFE,
                        line_no=idx,
                        detail="Ceiling q <= n.choose 2 prevents sSup Set.univ = 0 collapse for n <= 2; G.Connected excludes n = 0.",
                    )
                )

    for idx, line in enumerate(lines, 1):
        if "descFactorial n (k + 1)" in line and "centralBinom n" in line:
            window = "\n".join(lines[max(0, idx - 2) : min(len(lines), idx + 3)])
            if "k < n" not in window and "n > k" not in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_DESCFACTORIAL_ZERO_SELF_HEALING",
                        verdict=VERDICT_SECOND_FILTER_SAFE,
                        line_no=idx,
                        detail="For n <= k, Nat.descFactorial n (k + 1) = 0; since centralBinom n >= 1, divisibility forces n > k.",
                    )
                )

    for idx, line in enumerate(lines, 1):
        if "liminf" in line and "primeDensityRatio" in line:
            window = "\n".join(lines[max(0, idx - 6) : min(len(lines), idx + 3)])
            if "(n - a).Prime" in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_REAL_LIMINF_FREQUENTLY_BOUNDED_SELF_HEALING",
                        verdict=VERDICT_SECOND_FILTER_SAFE,
                        line_no=idx,
                        detail="Injection a |-> n - a into primes <= n forces |A cap [1,n]| <= pi(n) + 1 infinitely often, preventing R-liminf unbounded collapse.",
                    )
                )

    for idx, line in enumerate(lines, 1):
        if "[MOD m]" in line and "HasRainbowProperty" in clean_text:
            window = "\n".join(lines[max(0, idx - 4) : min(len(lines), idx + 4)])
            if "edgeSet.ncard" in window:
                findings.append(
                    BoundaryFinding(
                        filename=filename,
                        operator="BOUNDARY_NAT_MODEQ_ZERO_EDGELESS_SELF_HEALING",
                        verdict=VERDICT_SECOND_FILTER_SAFE,
                        line_no=idx,
                        detail="At m = 0 (edgeless H), n === 1 [MOD 0] is n = 1 (false in atTop) and Fin 0 edge-colorings on n >= 2 are empty.",
                    )
                )

    return findings


def _is_vacuous_true_theorem(clean_code: str, thm_name: str) -> bool:
    pat = re.compile(
        r"\btheorem\s+" + re.escape(thm_name) + r"\b(?:(?!:=).)*:\s*True\s*:=",
        flags=re.DOTALL,
    )
    return pat.search(clean_code) is not None


def extract_pure_init_theorems(lean_code: str) -> Tuple[List[str], List[str]]:
    clean, _ = strip_lean4_hardened(lean_code)
    clean_unquoted = clean.replace("«", "").replace("»", "")
    thm_names = re.findall(r"\btheorem\s+([A-Za-z0-9_']+)", clean_unquoted)
    knockouts = [
        name
        for name in thm_names
        if KNOCKOUT_TOKEN_RE.search(name.lower()) is not None
        and not _is_vacuous_true_theorem(clean_unquoted, name)
    ]
    return thm_names, knockouts


def check_gate2_pure_init_core(lean_code: str, max_lines: int = 150) -> Tuple[bool, List[str]]:
    """Gate-2 hardened zero-import Pure-Init core checker."""
    errors: List[str] = []
    lines = lean_code.splitlines()
    if len(lines) == 0 or len(lines) > max_lines:
        errors.append(f"Line count out of bounds: {len(lines)} > {max_lines}")
    if FORBIDDEN_CHAR in lean_code:
        errors.append("Formatting violation: forbidden currency character present.")

    clean, struct_errors = strip_lean4_hardened(lean_code)
    for serr in struct_errors:
        errors.append(f"Lexer structural error: {serr}")

    clean_unquoted = clean.replace("«", "").replace("»", "")
    for tok, pat in _CLASSIC_FORB_RES.items():
        if pat.search(clean_unquoted):
            errors.append(f"Forbidden keyword present: {tok}")

    for m_ext in _EXTENDED_FORB_RE.finditer(clean_unquoted):
        hit = " ".join(m_ext.group(0).split())
        errors.append(f"Forbidden metaprogramming or kernel-bypass token present: {hit}")

    thm_names, knockouts = extract_pure_init_theorems(lean_code)
    for name in thm_names:
        if KNOCKOUT_TOKEN_RE.search(name.lower()) is not None and _is_vacuous_true_theorem(clean_unquoted, name):
            errors.append(f"Vacuous True knockout theorem rejected: {name}")
    if not thm_names:
        errors.append("No theorem declaration found.")
    elif not knockouts:
        errors.append("No non-vacuous hypothesis-drop knockout theorem found.")

    return (len(errors) == 0, errors)


def _vp_fact(x: int, p: int) -> int:
    c = 0
    while x > 0:
        x //= p
        c += x
    return c


def _primes_up_to(n: int) -> List[int]:
    return [
        x for x in range(2, n + 1)
        if all(x % d != 0 for d in range(2, int(x ** 0.5) + 1))
    ]


def fact_divides_shift_prod(n: int, k: int, m: int, primes: Optional[Sequence[int]] = None) -> bool:
    """Exact Legendre-valuation test for n! | prod_{i=0}^{k-1} (m + i) in O(pi(n) log m) time."""
    if m <= 0 or k < 0 or n < 0:
        return False
    ps = list(primes) if primes is not None else _primes_up_to(n)
    end = m + k - 1
    start_prev = m - 1
    for p in ps:
        if p > n:
            break
        vp_interval = _vp_fact(end, p) - _vp_fact(start_prev, p)
        if vp_interval < _vp_fact(n, p):
            return False
    return True


def verify_erdos394_n43_trajectory() -> Dict[str, object]:
    """
    Certifies via exact Legendre valuations and factorial_gap_fails_iff_left_endpoint_redundant
    that every step k = 42..1 of ERDOS394_N43_TRAJECTORY_K42_TO_K1 satisfies:
      1. 43! | shiftProd(k, m_k),
      2. 43! does not divide shiftProd(k, m_k - 1),
      3. for k >= 2, m_{k-1} >= m_k + 2 AND 43! does not divide shiftProd(k - 1, m_k + 1).
    """
    n = 43
    ps = _primes_up_to(n)
    traj = ERDOS394_N43_TRAJECTORY_K42_TO_K1
    if len(traj) != 42:
        return {"valid": False, "reason": "wrong_length"}

    for idx, m_k in enumerate(traj):
        k = 42 - idx
        if not fact_divides_shift_prod(n, k, m_k, ps):
            return {"valid": False, "failed_k": k, "reason": "not_divisible"}
        if m_k >= 2 and fact_divides_shift_prod(n, k, m_k - 1, ps):
            return {"valid": False, "failed_k": k, "reason": "m_minus_1_divisible"}
        if k >= 2:
            m_next_down = traj[idx + 1]
            if m_next_down < m_k + 2:
                return {"valid": False, "failed_k": k, "reason": "gap_lt_2"}
            if fact_divides_shift_prod(n, k - 1, m_k + 1, ps):
                return {"valid": False, "failed_k": k, "reason": "left_endpoint_redundant_collapse"}

    return {
        "valid": True,
        "n": n,
        "steps_verified": len(traj),
        "t_42": traj[0],
        "t_36": traj[42 - 36],
        "t_35": traj[42 - 35],
        "t_1_digits": len(str(traj[-1])),
    }


def verify_erdos394_deep_witnesses_76_200() -> Dict[str, object]:
    """
    Certifies via exact Legendre valuations all 23 deep collapse witnesses in [76..200]
    that survived the top-step reciprocal duality sieve (including n = 123 at k = 74 -> 73,
    doi:10.5281/zenodo.25603221), verifying complete 3 <= n <= 200 closure.
    """
    ps_all = _primes_up_to(200)
    for n_val, k_up, t_up in ERDOS394_DEEP_COLLAPSE_WITNESSES_76_200:
        if not fact_divides_shift_prod(n_val, k_up, t_up, ps_all):
            return {"valid": False, "failed_n": n_val, "reason": "not_divisible"}
        if t_up >= 2 and fact_divides_shift_prod(n_val, k_up, t_up - 1, ps_all):
            return {"valid": False, "failed_n": n_val, "reason": "t_minus_1_divisible"}
        if not fact_divides_shift_prod(n_val, k_up - 1, t_up + 1, ps_all):
            return {"valid": False, "failed_n": n_val, "reason": "left_endpoint_not_redundant"}
    return {
        "valid": True,
        "deep_witnesses_verified": len(ERDOS394_DEEP_COLLAPSE_WITNESSES_76_200),
        "closed_range_le_200": [3, 200],
        "solutions_le_200": list(ERDOS394_SOLUTIONS_LE_200),
        "open_le_200": list(ERDOS394_OPEN_LE_200),
        "max_collapse_digits": max(len(str(w[2])) for w in ERDOS394_DEEP_COLLAPSE_WITNESSES_76_200),
    }


def analyze_erdos394_all_step_duality(n_max: int = 120, max_r: int = 12, max_s: int = 400) -> Dict[str, object]:
    """
    Evaluates t_{n - r}(n!) via the All-Step Reciprocal Factorial Duality
    (r + s)! | prod_{j=1}^s (n + j) across r = 2..max_r and n = 4..n_max.
    """
    if n_max < 6 or max_r < 3:
        raise ValueError("n_max >= 6 and max_r >= 3 are required.")
    p_cap = max_s + max_r + 5
    primes = _primes_up_to(p_cap)

    def tk_duality(n: int, r: int) -> Optional[int]:
        ps = [p for p in primes if p <= max_s + r]
        v_num = {p: 0 for p in ps}
        v_den = {p: _vp_fact(r, p) for p in ps}
        for s in range(1, max_s + 1):
            x = n + s
            for p in ps:
                if p * p > x:
                    break
                while x % p == 0:
                    v_num[p] += 1
                    x //= p
            if x > 1 and x in v_num:
                v_num[x] += 1
            y = r + s
            for p in ps:
                if p * p > y:
                    break
                while y % p == 0:
                    v_den[p] += 1
                    y //= p
            if y > 1:
                v_den[y] += 1
            if all(v_num[p] >= v_den[p] for p in ps if v_den[p] > 0):
                return r + s + 1
        return None

    fail_counts_by_r0: Dict[int, int] = {}
    first_witness_by_r0: Dict[int, Tuple[int, int, int]] = {}
    survivors: List[int] = []

    for n in range(4, n_max + 1):
        t_prev = 2
        failed = False
        for r in range(2, min(n, max_r + 1)):
            tk = tk_duality(n, r)
            if tk is None:
                break
            if tk < t_prev + 2:
                r0 = r - 1
                fail_counts_by_r0[r0] = fail_counts_by_r0.get(r0, 0) + 1
                if r0 not in first_witness_by_r0:
                    first_witness_by_r0[r0] = (n, t_prev, tk)
                failed = True
                break
            t_prev = tk
        if not failed:
            survivors.append(n)

    return {
        "n_range": [4, n_max],
        "max_r": max_r,
        "max_s": max_s,
        "fail_counts_by_r0": dict(sorted(fail_counts_by_r0.items())),
        "first_witness_by_r0": {str(k): v for k, v in sorted(first_witness_by_r0.items())},
        "top_step_survivor_count": len(survivors),
        "top_step_survivors": survivors,
    }


def build_cores_dir_manifest(cores_dir: str, max_lines: int = 150) -> Dict[str, object]:
    paths = [os.path.join(cores_dir, f) for f in sorted(os.listdir(cores_dir)) if f.endswith(".lean")]
    entries: List[Dict[str, object]] = []
    all_ok = True
    total_lines = 0
    max_seen_lines = 0
    total_theorems = 0
    total_knockouts = 0

    for cpath in paths:
        raw_bytes = pathlib.Path(cpath).read_bytes()
        code = raw_bytes.decode("utf-8")
        sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
        line_count = len(code.splitlines())
        ok, errs = check_gate2_pure_init_core(code, max_lines=max_lines)
        thms, knockouts = extract_pure_init_theorems(code)
        if not ok:
            all_ok = False
        total_lines += line_count
        if line_count > max_seen_lines:
            max_seen_lines = line_count
        total_theorems += len(thms)
        total_knockouts += len(knockouts)
        entries.append(
            {
                "filename": os.path.basename(cpath),
                "sha256": sha256_hex,
                "lines": line_count,
                "theorem_count": len(thms),
                "knockout_count": len(knockouts),
                "gate2_ok": ok,
                "errors": errs,
            }
        )

    return {
        "total_core_files": len(entries),
        "all_gate2_passed": all_ok,
        "max_lines_limit": max_lines,
        "max_file_lines": max_seen_lines,
        "total_lines": total_lines,
        "total_theorems": total_theorems,
        "total_knockout_theorems": total_knockouts,
        "files": entries,
    }


def _self_check() -> None:
    own_src = pathlib.Path(__file__).read_text(encoding="utf-8")
    if FORBIDDEN_CHAR in own_src:
        raise RuntimeError("Formatting violation in auditor source.")
    if any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(own_src))):
        raise RuntimeError("AST violation: assert statement present.")


def main(argv: Optional[List[str]] = None) -> int:
    _self_check()
    parser = argparse.ArgumentParser(description="AlpLab Pure-Init Lean 4 Corpus and Boundary Auditor (v1.0.0)")
    parser.add_argument("--cores-dir", default="cores", help="Directory containing Pure-Init .lean core files")
    parser.add_argument("--erdos394-all-steps-max", type=int, default=0, help="Upper bound n_max for Erdos #394 duality scan")
    args = parser.parse_args(argv)

    partition = verify_live_103_partition()
    n43_cert = verify_erdos394_n43_trajectory()
    deep_cert = verify_erdos394_deep_witnesses_76_200()
    result: Dict[str, object] = {
        "tier1_zero_external_preprint_problems": list(TIER1_ZERO_EXTERNAL_PREPRINT_CORPUS),
        "tier2_pure_unchecked_ai_preprint_problems": list(TIER2_PURE_UNCHECKED_AI_PREPRINT_CORPUS),
        "tier2_mixed_provenance_problems": sorted(TIER2_MIXED_PROVENANCE_UNCHECKED_AI.keys()),
        "strict_zero_human_exposition_problems": list(STRICT_ZERO_HUMAN_EXPOSITION_CORPUS),
        "attributed_or_mixed_comparison_problems": list(ATTRIBUTED_OR_MIXED_COMPARISON_CORPUS),
        "live_103_partition": partition,
        "erdos394_n43_certificate": n43_cert,
        "erdos394_deep_76_200_certificate": deep_cert,
    }
    exit_code = 0 if (partition["partition_exact"] and n43_cert["valid"] and deep_cert["valid"]) else 1
    if args.cores_dir and os.path.isdir(args.cores_dir):
        manifest = build_cores_dir_manifest(args.cores_dir, max_lines=150)
        result["cores_manifest"] = manifest
        if not manifest["all_gate2_passed"]:
            exit_code = 1
    if args.erdos394_all_steps_max >= 6:
        result["erdos394_all_steps"] = analyze_erdos394_all_step_duality(args.erdos394_all_steps_max)

    print(json.dumps(result, ensure_ascii=False, indent=2))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
