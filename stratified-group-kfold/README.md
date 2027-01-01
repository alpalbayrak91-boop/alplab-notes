# Correction to the StratifiedGroupKFold audit

Alp Albayrak · 1 January 2027 · Version 1.0.1

[Corrected note](verification/Albayrak_2027_SGKF.pdf) · [Reproduction instructions](verification/README.md) · [Original version 1.0.0](https://doi.org/10.5281/zenodo.25863210)

**Correction.** I withdraw the claim that the largest observed spread over 100 seeds is a seed-invariant upper bound that can establish the version used to create a saved split. A sampled exceedance is a prompt to investigate. It cannot establish the historical runtime on its own. Numerical scores rounded to a finite number of decimal places need not uniquely determine their denominators either. The upstream mapping correction remains relevant.

The second six-group example gives a direct test. With three folds, the largest within-class spread over seeds 0–99 under the corrected rule is 23/56. At seed 170 that same rule gives a spread of 1/2. The legacy rule also gives 1/2 at that seed, with different fold memberships. The corrected **partition** at seed 170 is impossible under all 720 legacy group orders, even if fold labels are ignored. The scalar and the partition therefore answer different questions.

There is a useful extension to the distinct-priority calculation in Section 2. For a uniform shuffle, if fold names are ignored, the probability of obtaining the corrected partition is

    (product over nonempty folds of n_k!) × (product over r ≥ 1 of m_r!) / G!

Here n_k counts groups in fold k, and m_r counts folds containing r groups. One may interchange folds of equal group count and then permute the groups within each block. This counts every successful shuffle exactly once. The first example has three folds of two groups, so ignoring fold names changes 1/90 to 1/15.

The eight comparisons on one shared split are dependent observations. I withdraw the independence-based significance interpretation. The corrected note separates the synthetic and cross-version tests from the archived observations about outside projects. It does not assign fault to those authors. The archived models were not retrained for this correction.

For the exact argument, two complete permutation enumerations and reproducible comparisons on 500 inputs per runtime, see the linked note and files. The note describes its scope and AI assistance. Independent replication and comments are welcome.
