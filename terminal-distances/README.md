# Sharp terminal distance bounds via random cuts and vertex covers

Alp Albayrak · 1 January 2027 · Research preprint and Lean development

[Preprint](Terminals.pdf) · [LaTeX](Terminals.tex) · [Lean sources and replay logs](lean/)

Let h be the minimum independence number induced by a vertex cover of a connected graph. For arbitrary nonnegative demands on pairs of distinct marked vertices, with total weight W and maximum cut value M, the paper gives the exact maximum weighted distance sum at prescribed h as **3W + 3(h−1)M**. It studies the extremal profiles on the positive support, quantitative stability and the separate case of local degree maxima.

The maximum for k marked peaks is determined if k ≤ 4 or h ≤ 3. In the remaining range, the additive terms in the lower and upper bounds are 1 and 5/2. The paper discusses related work and the limitations of scalar bounds on small terminal sets. Priority and manuscript review remain open.

## Checking the proofs

* Run `python3 replay_check.py` from this directory for a fast check that each of the 75 source files matches a recorded successful replay. This checks historical logs only.
* For a fresh kernel check use Lean 4.37.0-rc1, GNU coreutils and Mathlib at the revision specified in [lakefile.toml](lean/lakefile.toml). In the lean directory use `lake update` and `lake exe cache get`, or set PACKAGES to a compiled Lake packages directory. Run `bash replay.sh`. Local modules are built into a new temporary directory in dependency order with trust level zero. Each is replayed with leanchecker.
* Start with [Main](lean/Main.lean) and [Optimal](lean/Optimal.lean) for the cut bound and attainment. See [BudgetProfiles](lean/BudgetProfiles.lean) for equivalence on the supported distances, [Robust](lean/Robust.lean) for robustness, [TreeMain](lean/TreeMain.lean) and [StabilitySharp](lean/StabilitySharp.lean) for the stability theorem and exponent, and [Finale](lean/Finale.lean) and [DoubleFinal](lean/DoubleFinal.lean) for the peak results.
* The formalization uses compatible cuts and successive leaf attachments. Some examples in the text differ from the witnesses in the Lean files. Literature comparisons and open questions are outside the formal proofs.

AI systems assisted with proof development, drafting and checks under the author's direction. Documentation is CC BY 4.0 and original software is MIT under the repository licence.
