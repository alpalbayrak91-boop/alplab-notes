# alplab-oeis-candidates

An open, independently audited archive of **AI-assisted integer sequence candidates** produced at AlpLab under the direction of **Alp Albayrak** (Istanbul, Türkiye; ORCID: `0009-0008-9737-4477`).

> **Attribution & Collaboration Notice:** This dataset is licensed under **CC-BY-4.0** (code: **MIT**). Zenodo DOI: `10.5281/zenodo.25528373`. **If you wish to submit any sequence from this dataset to the OEIS, please cite this DOI and contact us via [GitHub Issues](https://github.com/alpalbayrak91-boop/alplab-oeis-candidates/issues); we are open to joint submission.**

## Why This Repository Exists (OEIS AI Policy Compliance)

We **do not** bulk-submit or automate submissions to the OEIS. In accordance with the [OEIS policy on the use of AI for submissions](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions), sequences in the OEIS must be curated, understood, and manually submitted by a human author.

Instead of flooding OEIS editors with over a thousand candidates, we publish the broader archive here transparently with independent verification logs and OEIS cross-checks, while holding back a curated shortlist of **30 candidates** for careful manual review and individual submission (respecting the OEIS limit of 3 pending submissions per account).

## Priority Commitments (`commitments.json`)

The 30 highest-priority candidates (and their 23 prefix-overlapping duplicate rows) are **not** included in this repository or the open dataset archive prior to manual OEIS submission. To establish verifiable priority without prematurely disclosing those sequences — and to prevent offline dictionary guessing — [`commitments.json`](commitments.json) publishes 30 **salted** SHA-256 hashes (schema v2.0):

```text
sha256(canonical_json({"date": "YYYY-MM-DD", "definition": "...", "salt_hex": "<256-bit random hex>", "terms": [...first 30...]}))
```

Canonical JSON uses UTF-8 NFC normalization, `sort_keys=True`, `separators=(",", ":")`, and `ensure_ascii=False`. The exact same `commitments.json` file is archived with a timestamped **Zenodo DOI** (`10.5281/zenodo.25528373`). Both the private `salt_hex` and preimage are disclosed when each sequence is manually submitted or upon priority-verification request.

## Contents & Counts

- **Clean open archive (`data/candidates.jsonl`)**: **1160** candidates (`283` duplicate term lists flagged via `duplicate_of`). Note: unreviewed `ADAY` entries include 170 records tagged `"language": "tr"` (Turkish) alongside 1101 English records across the 1271 public entries.
- **Quarantined (`data/needs_review/`) — DO NOT SUBMIT TO OEIS**: **111** total entries separated into 4 files: **17** `duzelt.jsonl` (`DUZELT`), **5** `terim_uyusmazligi.jsonl` (`TERIM_UYUSMAZLIGI`), **6** `verifier_mismatch.jsonl` (5 automated `verify.py` `MISMATCH` + 1 referee-refuted entry `OEIS-32611-74AD24-2` whose automated run returned `OUTPUT_NO_MATCH`), and **83** `corrupted_import.jsonl` (pipe-truncated or column-shifted import rows).
- **Excluded**: **43** `RED` (rejected) entries, **30** privately held shortlist entries (`commitments.json`), and **23** prefix-duplicate rows of those same shortlisted sequences (held back to avoid indirect disclosure).
- **OEIS 2026-01 cross-check (`data/oeis_matches.json`)**: checked against 392,167 sequences from the local January 2026 stripped snapshot. After filtering out **19** short/coincidental substring hits (e.g., `<= 7` terms), **18** entries are flagged as **`possible_oeis_substring_match`** — these are **not** guaranteed semantic equivalents and require manual checking on `oeis.org`. Sequences added after January 2026 are absent from the snapshot.
- **Independent verification (`data/verification.json`)**: **291/1271 (22.9%)** verified (`VERIFIED_EXACT` or `VERIFIED_PREFIX`) and **980/1271 (77.1%)** unverified (`NOT_RUNNABLE`, `TIMEOUT`, `OUTPUT_NO_MATCH`, `ERROR`, or `MISMATCH`).
- **Readable catalog ([`INDEX.md`](INDEX.md))**: summary tables and browsable listings.

## How Sequences Were Generated

Candidates emerged from AI-assisted mathematical research workflows directed by Alp Albayrak, combining Gemini (Carbon and Neon families) and Claude for conjecture exploration, implementation, and independent cross-family review, alongside Python 3, C/C++17 enumerators, and Lean 4 formalization checks for selected claims.

Review statuses and boolean approval flags are strictly synchronized (`carbon_approved` is `true` iff status is `IKILI_ONAYLI` or `CARBON_ONAY`; `neon_approved` is `true` iff status is `IKILI_ONAYLI` or `NEON_ONAY`). Unpromoted referee records are noted separately under `approvals.approval_note`.

## How Independent Verification Works (`verify.py`) & Reproducibility Scope

Because GitHub Actions minutes are exhausted on the hosting account, verification is executed locally on the research VM under strict resource bounds (`unshare -rn` network isolation, `nice -n 19`, `RLIMIT_AS` 1 GiB, 10s wall-clock timeout per script, deduplicated per unique source script) and committed as evidence in `data/verification.json`.

**Important reproducibility note:** Full internal generator scripts are **not** bundled in this repository (entries record an anonymized `program_id` hash and optional sanitized `program_snippet` up to 4 KiB). External users can verify the tool itself via `python3 verify.py --self-test`, or re-run verification on their own generator directory via `--root <path>`.

Latest verification counts across the **1271** public entries (22.9% verified / 77.1% unverified):

| Status | Count |
|---|---|
| `NOT_RUNNABLE` | 435 |
| `TIMEOUT` | 311 |
| `VERIFIED_EXACT` | 255 |
| `OUTPUT_NO_MATCH` | 171 |
| `ERROR` | 58 |
| `VERIFIED_PREFIX` | 36 |
| `MISMATCH` | 5 |

## Author, Contact & License

- **Author**: Alp Albayrak (Istanbul, Türkiye) — ORCID [`0009-0008-9737-4477`](https://orcid.org/0009-0008-9737-4477)
- **Contact**: Please open an issue at [https://github.com/alpalbayrak91-boop/alplab-oeis-candidates/issues](https://github.com/alpalbayrak91-boop/alplab-oeis-candidates/issues)
- **Data & Documentation License**: [CC-BY-4.0](LICENSE) (Creative Commons Attribution 4.0 International)
- **Verification Script (`verify.py`) License**: MIT
- **Zenodo DOI**: `10.5281/zenodo.25528373`
