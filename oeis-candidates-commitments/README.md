# AlpLab Open Archive of AI-Assisted Integer Sequence Candidates & Salted Priority Commitments (v1.0.0)

- **Former/Source Zenodo Record:** `10.5281/zenodo.25528373` (2026-12-20)
- **Original Files (byte-for-byte):** [`./zenodo/`](zenodo/)
- **License:** Dataset, documentation, and commitments under CC-BY-4.0; `verify.py` code under MIT (`zenodo/LICENSE` and root [`LICENSE`](../LICENSE)).

## What is shown
An open dataset archive published in place of bulk submission to the OEIS, respecting OEIS human-authorship and AI submission rules. Inside `zenodo/alplab_oeis_open_dataset_v1.tar.gz`, it contains `data/candidates.jsonl` (1,160 public sequence candidates, including 283 flagged duplicate term lists and 170 unreviewed Turkish `ADAY` entries), `data/needs_review/` (111 quarantined records across 4 files), `data/oeis_matches.json` (local January 2026 OEIS substring checks), `data/verification.json` + `verify.py` (bounded computational checks), and `commitments.json` (30 salted SHA-256 priority commitments `CMT-01`..`CMT-30` with 256-bit random salts withheld for curated manual review).

## How it was verified
- Bounded Python recomputation (`verify.py`) verified `291 / 1,271` (`22.9%`) total entries against stored generating scripts, and checked term substrings against a local OEIS snapshot (January 2026).
- File checksums verified 6/6 against live Zenodo MD5s.

## What was not verified
- **77.1% (`980 / 1,271`) of entries are unverified** by independent second-engine recomputation, and 170 `ADAY` entries carry raw Turkish working descriptions.
- The 30 withheld sequence definitions in `commitments.json` cannot be verified from their salted SHA-256 hashes until preimage/salt disclosure.
- Subsequent internal audit flagged three sequence-offset/import cleanup items for a future dataset revision; treat unverified rows strictly as raw exploratory candidates.

## AI contribution
Sequence generation scripts, OEIS snapshot filtering, and packaging were produced by AI models (Gemini and Claude families) under Alp Albayrak's direction.
