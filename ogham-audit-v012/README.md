# ogham-audit (v0.1.2)

- **Active Software Repository:** [`alpalbayrak91-boop/ogham-audit`](https://github.com/alpalbayrak91-boop/ogham-audit)
- **Former/Source Zenodo Record:** `10.5281/zenodo.25640929` (2026-12-25)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License & Third-Party Attribution:** Software code under MIT (`zenodo/LICENSE`); prose under CC-BY-4.0. Inside `ogham-audit-0.1.2.zip`, `data/ogham_datav1_audit_snapshot.json` derives from `ogi-ogham/ogham-datav1` (CC BY 4.0, `10.5281/zenodo.4849646`), while `data/dias_3d_arris_audit.json` contains derived scalar roughness metrics citing DIAS *Ogham in 3D* v2.0 (`CC BY-NC-SA 4.0`, `https://ogham.celt.dias.ie`; raw `.ply` meshes are not redistributed, and upstream `CC BY-NC-SA 4.0` attribution terms apply to that derived table).

## What is shown
`ogham-audit` is a zero-dependency Python package and CLI evaluating early medieval Ogham inscriptions across four checks: (H1) chisel stroke cost against an optimal 4x5 frequency bijection and exact `5! = 120` intra-aicme permutation test; (H2) unspaced word-boundary synchronization under global and vowel-fixed null models; (H3) stone-clustered comparison of editorial `[...]` bracketing between Macalister and later readings across 96 paired stones (non-Macalister readings bracket consonants more often on 21 vs. 4 stones; exact sign test `p = 9.11e-4`, sign-flip permutation `p = 0.0108`); and (3D) scale-invariant arris-vs-face surface roughness ratios on `N = 24` meshes (`N = 18` DIAS EpiDoc `<dimensions>`-verified subset: MAD median `1.315x`, 16/18, sign `p = 0.00131`; p90 median `1.558x`, 18/18, sign `p = 7.63e-6`).

## How it was verified
- 23-test unit suite (`python3 -O -W error -m unittest discover -s tests -v`), including cross-process `PYTHONHASHSEED` determinism.
- Frozen audit snapshots for `ogham-datav1` (`perms=5000, seed=42`) and DIAS 3D scalar metrics (`BUNDLE_MANIFEST_SHA256.txt` covering all 23 canonical package files).
- File checksums verified 7/7 against Zenodo MD5s and `zenodo/SHA256SUMS.txt`.

## What was not verified
- Character-level Fisher p-values are non-confirmatory due to within-stone clustering; confirmatory inference relies on the stone-level paired tests.
- Low-degree-of-freedom axial bowing/twist sensitivity on curved stones remains open experimental work (`ogham-audit` PR #1, held from release).
- No external peer review or typeset LaTeX/PDF article is included.

## AI contribution
AI coding and research models assisted in implementing the Python package, unit tests, statistical checks, and methods note draft. Alp Albayrak directed the research design and release criteria.
