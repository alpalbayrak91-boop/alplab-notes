# An explicit threshold for Sundaram’s conjecture and strict minima on long rows

Alp Albayrak · 1 January 2027 · Research preprint for independent review

[Read the preprint](Effective.pdf) · [LaTeX source](Effective.tex) · [Numerical checks](verify.sh) · [Lean lemmas](SundaramArithmetic.lean)

[Lijie Yang](https://arxiv.org/abs/2612.28218) proved eventual nonnegativity of the initial character sums. This preprint proposes the explicit sufficient threshold **n ≥ 10¹⁰**. It builds on the [corrected long-column estimates, version 2.0.1](https://doi.org/10.5281/zenodo.25682210). The conjecture for all positive orders remains open in this work.

* The interior argument combines a Jucys–Murphy expansion for permutations moving at most 50,000 points with simultaneous restriction to blocks of a common cycle length and a weighted generating function.
* For long rows with defect k ≥ 2, order n ≥ 216 and 8k ≤ n, the paper gives a strict minimum at the identity. For 2 ≤ k ≤ 8 the proposed sharp starting point is 2k+3.
* For columns of defect k ≥ 5, the proposed strip has n ≥ 2048 and 5n ≥ 37k.

## Reproduction

On Linux with Python 3.10 or later, run `bash verify.sh` from this folder. The Python checks use the standard library. Do not disable assertions. The script runs the rational estimates, the finite row certificates, and finite stress tests of the collision and sign-space counts. The 12,369 and 20,426 finite ranges overlap. The primary constants in [exact.log](exact.log) use q = 0.885. The alternative parameter settings are auxiliary. The column table uses [strips.log](strips.log). The v201 folder contains the earlier Python modules, licence, and historical column output. Those large historical computations are not rerun by this script.

For the eight Lean declarations use Lean 4.37.0-rc1, Mathlib at the commit pinned in lakefile.toml, and GNU coreutils. Set PACKAGES to an existing Lake packages directory with compiled dependencies, or obtain the pinned dependencies in a fresh checkout with `lake update` and `lake exe cache get`. Run `bash replay.sh`. See [lean.log](lean.log) for the compiled file digest and kernel replay. The Lean file covers the shuffled-sign recurrence, growth inequalities and scalar steps. The full representation-theoretic argument requires mathematical review.

The author directed the work with substantial AI assistance, as detailed in the manuscript. Comments on the collision count, the simultaneous character restriction and the signed coefficient shifts are particularly welcome. The manuscript and documentation are CC BY 4.0. Original software is MIT under the repository licence. Earlier material retains its stated licence.
