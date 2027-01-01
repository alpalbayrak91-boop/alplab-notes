# Self-Monitoring Backfire: Stochastic LQG Control, Delayed Stability Window `ln(12/7)`, and Pure-Init Lean 4 Closure

- **Turkish Working Note:** [`elster_wuwei_lqg_v4_tr.md`](elster_wuwei_lqg_v4_tr.md) (v1.0.2 / Rev. 4 R3)
- **Pure-Init Lean 4 Formalization:** [`ElsterWuWeiLQGPhaseAndDelayClosure.lean`](ElsterWuWeiLQGPhaseAndDelayClosure.lean) (`0` external imports, `0 sorry`, `0 axiom`, `36` declarations, including definitions and classes, over an ordered field with the stated hypotheses)
- **Verification Scripts:** [`elster_wuwei_lqg_repro.py`](elster_wuwei_lqg_repro.py) (`20/20 PASS` in `--mode full` and `--mode stdlib`) · [`elster_wuwei_lqg_cleanroom_verify_20261226.py`](elster_wuwei_lqg_cleanroom_verify_20261226.py) (`CLEANROOM_ALL_PASS`)
- **License:** Documentation under CC-BY-4.0; Python scripts and Lean 4 proofs under MIT ([`LICENSE`](LICENSE)).

## What is shown
1. **Elster Phase Transition and Insomnia Trap (Theorems 1-2):** In a continuous-time Kalman-Bucy / LQG controller `dx_t = (-alpha x_t + b u_t + mu_a m) dt + sigma_w dW_t + sqrt(lambda m) dB_t` with observation precision scaling as `m` (`dy_t = x_t dt + (sigma_v / sqrt(m)) dV_t`) and endogenous monitoring backfire `sqrt(lambda m) dB_t`, the dimensionless Elster number `El = 2 alpha sigma_v sqrt(lambda) / sigma_w^2` induces a sharp phase boundary at `El_c(k) = sqrt(gamma)` (`gamma = b k / (alpha + b k)`). Whenever `El >= sqrt(gamma)`, every `m > 0` strictly inflates stationary variance above passive Wu Wei (`m* = 0`, `V_0 = sigma_w^2 / (2 alpha)`), whereas a backfire-blind agent (`lambda_hat = 0`) locks onto `m_max`. As `m -> infinity`, the fully naive-to-aware variance ratio `Var_n0(m) / Var_aw(m) = 1 + (2 b k sigma_v / sigma_w) m^{-1/2} + O(m^{-1}) -> 1` forms a finite intermediate hump (`1.4449x` at `m_peak = 33.2529` in baseline parameters) while `Var_n0(m) - Var_aw(m) = O(sqrt(m)) -> +infinity`.
2. **Delayed 1D Stability Window `ln(12/7)` vs. Backfire-Free 2D Somatic Proxy (Theorem 3 & Delay Closure):**
   - For arbitrary `0 < El < sqrt(gamma) < 1`, differentiating the 1D delayed Parseval integral at `m = 0+` yields the closed-form slope `(d/dm) Var(x_inf; m, tau)|_{m=0+} = [sigma_w^4 / (8 alpha^3 sigma_v^2 (2 - gamma))] * [(2 - gamma) El^2 + gamma^2 - 2 gamma exp(-alpha tau)]`, proving `lim_{m -> 0+} alpha tau_c(m) = ln(2 gamma / ((2 - gamma) El^2 + gamma^2))` and the universal lower bound `sup_{m > 0} alpha tau_c(m) >= lim_{m -> 0+} alpha tau_c(m)`.
   - In baseline Regime I (`El = 0.50, k = 3.0, gamma = 3/4`), the 1D delay threshold increases strictly as `m` decreases (`alpha tau_c(5) = 0.221834`, `alpha tau_c(1) = 0.419477`, `alpha tau_c(0.5) = 0.470231 > 0.47`), and the exact global supremum across all `m > 0` equals `sup_{m > 0} alpha tau_c(m) = lim_{m -> 0+} alpha tau_c(m) = ln(12/7) = 0.5389965007...` (second-order right coefficient `c_2(7/12) = 42413 / 2949120 > 0`).
   - By contrast, the backfire-free 2D somatic proxy (`lambda_z = 0, c = 1.5, beta = 1.0, sigma_z = 0.3, m_z = 10.0, k = 3.0`) achieves stationary variance `0.406793 < V_0 = 0.5000` at zero delay via Kalman estimation-error orthogonality and sustains delay tolerance up to `alpha tau_{z,c} = 0.815363` (`+51.3%` above the entire `m > 0` 1D Regime I ceiling `ln(12/7)`).
3. **Sleep-Onset First-Passage Time and Confluent Hypergeometric Dirichlet Spectrum (Theorem 4):** Under the effective 1D Markov Ornstein-Uhlenbeck projection (`r = eps / s_eq in [0.4275, 1.4142]` on the `aware` grid), classical Kramers escape asymptotics underestimate the true confluent hypergeometric principal Dirichlet eigenvalue `1F1(-lambda_1 / (2 alpha_eff); 1/2; r^2/2) = 0` by `1.92x-41.79x` (`64.25x` under `naive_lam0`) and invert barrier monotonicity for `r < 1`, whereas the first-order perturbed diffusion-box eigenvalue matches `1F1` within `0.0734%` for `r <= sqrt(2)` (`0.1244%` up to `r = 1.50`). Three counter-regimes (`T_hold = 0.05`, weak proxy in Regime I, and `tau_z in {1.20, 2.00}`) bound the domain of 2D proxy superiority.

## How it was verified
- **Deterministic reproduction (`elster_wuwei_lqg_repro.py`):** Passes `20/20` checks under both `python3 -B -O -W error elster_wuwei_lqg_repro.py --mode full` (`n = 4000, dt = 0.005`) and `--mode stdlib` (zero third-party packages).
- **Independent clean-room verification (`elster_wuwei_lqg_cleanroom_verify_20261226.py`):** Zero shared code; verifies symbolic Lyapunov/dome asymptotics via SymPy, 4x4 continuous-time algebraic Riccati + adaptive quadrature via SciPy, 60-node Chebyshev spectral PDE collocation against `1F1`, and the 3-part gap-free Regime I continuum proof of `sup_{m > 0} alpha tau_c(m) = ln(12/7)` via 35-digit outward-rounded `mpmath.iv` dual/interval arithmetic (`80` corner boxes with `inf dF/dm >= 3.22e-5` + `937` complement boxes with `inf F >= 2.45e-6`) plus the analytic causal innovation tail bound on `m > 112/95`.
- **Pure-Init Lean 4 formalization (`ElsterWuWeiLQGPhaseAndDelayClosure.lean`):** Machine-checked with `lean --trust=0 -DwarningAsError=true` (Lean 4.37.1, `0` external imports, `0 sorry`, `0 axiom`, `0 Int`); proves the continuum algebraic phase transition, Aristotelian effort-noise interior optimum, naive derivative collapse, large-`m` dome decomposition, 2D Kalman orthogonality reduction, `m -> 0+` delayed slope sign equivalence, and the exact rational tail factorization `(49 + 193 m / 16)^2 - (49 - 95 m / 16)^2 (1 + m + m^2 / 16) = m (m + 16) (1456 - 95 m) (95 m - 112) / 4096 > 0` closing `m in (112/95, infinity)`.

## Scope of the evidence

The formal results are conditional on the square-root and exponential/logarithm properties stated in the Lean file. The underlying stochastic model is a theoretical proposal. Its variables are not calibrated clinical measurements, and the first-passage analysis does not constitute guidance for treating sleep disorders.

## What was not verified
- **Global equality outside baseline Regime I:** The global supremum equality `sup_{m > 0} alpha tau_c(m) = lim_{m -> 0+} alpha tau_c(m)` is certified by interval + algebraic proof for baseline Regime I (`El = 1/2, gamma = 3/4`); for arbitrary `0 < El < sqrt(gamma) < 1`, only the exact `m -> 0+` limit and universal lower bound `sup >= lim` are claimed.
- **Effective 1D OU projection vs. full 2D hypoelliptic operator:** The `1F1` Dirichlet eigenvalue characterizes the variance- and diffusion-matched 1D Markov OU projection; full coupled `(x_t, xhat_t)` band-holding times are evaluated numerically via common-random-number Euler-Maruyama trajectories (`T_max = 30.0` right-censoring).
- **Observational non-identifiability:** Empirical human or LLM pass-count logs confound monitoring intensity with latent task difficulty; causal estimation of `El` requires prospective randomized monitoring/delay interventions.

## Quickstart
```bash
sha256sum -c SHA256SUMS.txt
python3 -B -O -W error elster_wuwei_lqg_repro.py --mode full
python3 -B -O -W error elster_wuwei_lqg_repro.py --mode stdlib
python3 -B -O -W error elster_wuwei_lqg_cleanroom_verify_20261226.py
lean --trust=0 -DwarningAsError=true ElsterWuWeiLQGPhaseAndDelayClosure.lean
```

## AI contribution
Large language models assisted with analytical derivations, Python verification suites, Pure-Init Lean 4 formalization, and working-note text. Scope boundaries, verification gates, and editorial responsibility rest with Alp Albayrak.
