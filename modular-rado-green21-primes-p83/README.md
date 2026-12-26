# Exact 3-Variable Modular Rado Chromatic Numbers for the First 23 Primes (p = 2..83), Prime p = 89 Zero-Slack Spectrum, and Green Problem 21 Lean 4 Formalizations

- **Clean-Room CI Workflow:** [`../.github/workflows/verify-modular-rado-green21.yml`](../.github/workflows/verify-modular-rado-green21.yml)
- **Verification Archive (`archive/`):** [`./archive/`](archive/) (compact `7,648`-orbit coloring certificates for `p = 2..83`, complete `p = 79` and `p = 89` independence-number witness spectra, 128/192-bit C++17 exact independence and block-MRV deferral cover solver, and `python3 -O`-safe standard-library verifier)
- **Pure-Init Lean 4 Structural Invariants (`v4.37.1`):** [`./ModularRadoInvariants.lean`](ModularRadoInvariants.lean)
- **Lean 4 + Mathlib Green Problem 21 / Fox-Kleitman Formalization (19 theorems):** [`./Green21FoxKleitmanModularVariants.lean`](Green21FoxKleitmanModularVariants.lean)
- **License:** Prose, datasets, and metadata under CC-BY-4.0; C++17, Python, shell, and Lean 4 code under MIT (see root [`LICENSE`](../LICENSE)).

## What is shown

For a prime `p`, let `Omega(p)` denote the set of ordered coefficient pairs `(a, b)` in `{2, ..., p - 1}^2` with `a + b != 0, 1 (mod p)`, corresponding to 3-variable homogeneous linear equations `a*x + b*y - z == 0 (mod p)` on `(Z/pZ)*` having no non-empty vanishing coefficient subset sum modulo `p` (the prime-modular setting introduced by Fox and Kleitman (2006) in connection with Rado's single-equation boundedness conjecture, Ben Green's Open Problem 21). Let `c_p(a, b, -1)` be the minimum number of colors needed to color `(Z/pZ)*` with no monochromatic solution, and define

`f_mod(3; p) = max_{(a, b) in Omega(p)} c_p(a, b, -1)` (with `f_mod(3; 2) = f_mod(3; 3) = 0`),

together with the independence lower bound `L(p) = ceil((p - 1) / min_alpha(p))`, where `min_alpha(p) = min_{(a, b) in Omega(p)} alpha(p; a, b)`.

1. **Exact 23-Term Sequence (`p = 2..83`):** Across the first `23` primes `p_1 = 2, ..., p_23 = 83` (`7,648` canonical projective `S_3` orbits covering all `43,428` ordered pairs in `Omega(p)` for `5 <= p <= 83`), the exact values of `f_mod(3; p_n)` are:

   `0, 0, 4, 6, 5, 6, 6, 6, 6, 7, 7, 8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8`.

   | `n` | `p_n` | `(p-1)(p-2)/6` orbits | `min_alpha(p)` | `L(p)` | `f_mod(3; p)` | Regime & Lower-Bound Witness Orbit `(a*, b*)` |
   |---|---|---|---|---|---|---|
   | 1..2 | 2, 3 | 0 | 0 | 0 | 0 | `Omega(p)` empty |
   | 3 | 5 | 2 | 1 | 4 | 4 | Equality `(2, 2)` (`alpha = 1`) |
   | 4 | 7 | 5 | 1 | 6 | 6 | Equality `(2, 3)` (`alpha = 1`) |
   | 5 | 11 | 15 | 2 | 5 | 5 | Equality `(2, 2)` (`alpha = 2`) |
   | 6 | 13 | 22 | 2 | 6 | 6 | Equality `(2, 7)` (`alpha = 2`) |
   | 7 | 17 | 40 | 3 | 6 | 6 | Equality `(2, 3)` (`alpha = 3`) |
   | 8 | 19 | 51 | 3 | 6 | 6 | Equality `(2, 5)` (`alpha = 3`) |
   | 9 | 23 | 77 | 4 | 6 | 6 | Equality `(2, 3)` (`alpha = 4`) |
   | 10 | 29 | 126 | 5 | 6 | **7** | **Strict `L(p) + 1`** on `(2, 18)` (`K = 6` UNSAT) |
   | 11 | 31 | 145 | 5 | 6 | **7** | **Strict `L(p) + 1`** on `(2, 7)` (`K = 6` UNSAT) |
   | 12 | 37 | 210 | 5 | 8 | 8 | Equality `(7, 20)` (`alpha = 5`) |
   | 13 | 41 | 260 | 6 | 7 | 7 | Equality `(2, 5)` (`alpha = 6`) |
   | 14 | 43 | 287 | 6 | 7 | 7 | Equality `(3, 13)` (`alpha = 6`) |
   | 15 | 47 | 345 | 7 | 7 | 7 | Equality `(2, 6)` (`alpha = 7`) |
   | 16 | 53 | 442 | 8 | 7 | **8** | **Strict `L(p) + 1`** on `(10, 39)` (`K = 7` UNSAT) |
   | 17 | 59 | 551 | 8 | 8 | 8 | Equality `(2, 16)` (`alpha = 8`) |
   | 18 | 61 | 590 | 9 | 7 | **8** | **Strict `L(p) + 1`** on `(13, 15)` (`K = 7` UNSAT; `(2, 5)` is `7`-colorable) |
   | 19 | 67 | 715 | 9 | 8 | 8 | Equality `(2, 25)` (`alpha = 9`) |
   | 20 | 71 | 805 | 10 | 7 | **8** | **Strict `L(p) + 1`** on `(3, 26)` (`K = 7` UNSAT) |
   | 21 | 73 | 852 | 10 | 8 | 8 | Equality `(2, 5)` (`alpha = 10`) |
   | 22 | 79 | 1,001 | 10 | 8 | 8 | Equality `(9, 60)` and `(15, 55)` (`alpha = 10`; remaining `999` orbits `alpha >= 11`) |
   | 23 | 83 | 1,107 | 11 | 8 | 8 | Equality `(2, 7)` (`alpha = 11`) |

2. **Sound Block-by-Size MRV Deferral Exact Cover & `(61, 2, 5)` Refutation:** Naive minimum-remaining-values (MRV) exact-cover branching across unequal class sizes without an explicit vertex-deferral budget (`skip_allow = popcnt(pool) - m * s`) is incomplete when `slack = K * alpha - (p - 1) > 0`: at `(p, a, b) = (61, 2, 5)` (`alpha = 9, K = 7, slack = 3`), naive unequal-part branching falsely reports `K = 7` impossible, whereas `modular_rado_exact_solver 61 2 5 7 9` finds a valid `[9, 9, 9, 9, 9, 9, 6]` `7`-coloring of `F_61*` while proving `c_{61}(13, 15, -1) = 8` (`K = 7` `NONE`).
3. **Prime `p = 89` Complete `1,276`-Orbit Independence Spectrum & Zero-Slack `[11^8]` Coset Coloring:** Across all `1,276` canonical `S_3` orbits of `Omega(89)` (`7,396` ordered pairs), `(8, 69)` is the unique canonical orbit with `alpha(89; 8, 69) = 11` (`1,275` explicit `12`-element witnesses in `archive/p89_alpha_spectrum_witnesses.json`), giving `min_alpha(89) = 11`, `L(89) = ceil(88 / 11) = 8`, and `slack = 0`. Despite zero slack (`[11^8]`), `c_{89}(8, 69, -1) = 8` holds via the `8` multiplicative cosets `3^r * H_11` (`r = 0..7`) of the index-8 subgroup `H_11 = <2> = {1, 2, 4, 8, 16, 32, 39, 45, 64, 67, 78} <= F_89*`, which simultaneously `8`-colors `268 / 1,276` canonical orbits of `Omega(89)`.
4. **Lean 4 Formalizations:**
   - `ModularRadoInvariants.lean` (Mathlib-free Pure-Init Lean 4.37.1, zero `sorry`, zero `decide`, zero custom axioms) proves the `(p - 3)^2` pair count, the Burnside `S_3` closed form `(p - 1)(p - 2) / 6` for primes `p >= 5`, constructive soundness of the dynamic 2-section Tomita coloring bound, the Fox-Kleitman color-capacity obstruction (`f_mod(3; p) >= 9` for `p in {107, 109, 127, 131, 137, 139}`), block-MRV deferral budget conservation, the `p = 79` two-profile `slack = 2` reduction, and `p = 89` zero-slack `[11^8]` forced-size tightness.
   - `Green21FoxKleitmanModularVariants.lean` (19 theorems in Lean 4 + Mathlib, standard 3 axioms, zero `sorry`) proves `f(1) = 1`, `f(2) = 3` (`decide`-free across all primes), `c_7(2, 3, -1) = 6`, `c_{37}(7, 20, -1) = 8` (via index-4 subgroup `H_9` coset decomposition), all-arity `p`-adic leading-unit subset-product lifting (`bounded_arity_modular_implies_rado`, `fox_kleitman_modular_implies_green_21`), and minimal failure-arity localization.

## How it was verified

- Running `bash run_all.sh` inside `archive/` checks `SHA256SUMS.txt`, compiles `modular_rado_exact_solver.cpp` (`g++ -O2 -std=c++17 -Wall -Wextra -Werror`), and executes `python3 -O verify_modular_rado_p2_to_p89.py`:
  1. Directly checks all `7,648` canonical `S_3` orbit colorings (`43,428` pairs in `Omega(p)`) across `p = 5..83` and emptiness of `Omega(2), Omega(3)`.
  2. Re-proves all `16` pigeonhole lower bounds via 192-bit dynamic 2-section exact `alpha(p; a*, b*)` and all `5` strict `L(p) + 1` lower bounds (`{29, 31, 53, 61, 71}`) via exhaustive block-MRV deferral exact-cover `NONE`, plus the `(61, 2, 5)` `K = 7` `FOUND` refutation coloring.
  3. Verifies all `999` explicit `11`-element witnesses on `p = 79` (plus exact `alpha = 10` on `(9, 60)` and `(15, 55)`) and all `1,275` explicit `12`-element witnesses on `p = 89` (plus exact `alpha = 11` and `[11^8]` coset `8`-coloring on `(8, 69)` covering `268 / 1,276` orbits).
- `ModularRadoInvariants.lean` is checked on every push/PR in GitHub Actions with Lean `v4.37.1` (`-DwarningAsError=true`).

## What was not verified

- **Open problem status:** Determining whether `f_mod(3; p)` is uniformly bounded across all primes `p` (the `k = 3` Fox-Kleitman conjecture and `3`-variable integer Rado boundedness, Green's Open Problem 21) remains open; note `f_mod(3; p) >= 9` already holds at `p in {107, 109, 127, 131, 137, 139}`.
- **Exact value `f_mod(3; 89)`:** At `p = 89`, `f_mod(3; 89) >= L(89) = 8` and the unique `alpha = 11` zero-slack orbit `(8, 69)` satisfies `c_{89}(8, 69, -1) = 8` (`268 / 1,276` orbits colored), while the remaining `1,008` canonical orbits (`alpha >= 12`) are not yet exhaustively `8`-colored.
- `Green21FoxKleitmanModularVariants.lean` targets a Mathlib4 workspace (such as `google-deepmind/formal-conjectures`); CI compiles the Mathlib-free `ModularRadoInvariants.lean` directly.

## References

- J. Fox and D. J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A **113**(1) (2006), 84-100, DOI: `10.1016/j.jcta.2005.07.004`.
- B. Green, *100 Open Problems*, Problem 21.

## AI contribution

AI reasoning and coding models assisted in designing the dynamic 2-section independence solver and block-MRV deferral exact-cover engine, generating and cross-checking the orbit certificates, writing the Lean 4 proofs, and drafting the documentation under Alp Albayrak's direction. Alp Albayrak directed the scope, verification rules, and holds responsibility for this archive.
