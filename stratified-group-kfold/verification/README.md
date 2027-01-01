# What Fold Assignments Can Reveal About StratifiedGroupKFold

Version 1.0.1 · 1 January 2027 · [Read the methods note](Albayrak_2027_SGKF.pdf) · [LaTeX source](Albayrak_2027_SGKF.tex)

This version [corrects version 1.0.0](https://doi.org/10.5281/zenodo.25863210). We withdraw the claim of a seed-invariant detection threshold and the independence-based significance interpretation of eight comparisons on a shared split. See the [correction notice](../README.md).

The [upstream fix](https://github.com/scikit-learn/scikit-learn/pull/32540) corrected a shuffle mapping. Our two six-group examples separate exact identification from screening. A 100-seed screen flags a valid corrected split at seed 170. The legacy rule cannot generate that partition in any of the 720 orders. Both mappings can also produce nine identical labelled vectors on this design.

## Repeat the synthetic checks

Use Python 3.11.2, NumPy 2.4.6, SciPy 1.17.1 and scikit-learn 1.9.1. The code runs offline with these dependencies installed. The legacy simulator uses the private greedy routine of the installed version. Recheck before using a different solver.

~~~sh
sha256sum -c SHA256SUMS.txt
python -B -O -W error exact_orders.py
python -B -O -W error sgkf_audit_and_backport.py
~~~

Compare stdout with [exact_orders.json](exact_orders.json) and [verify_output.txt](verify_output.txt). The spread reference is a finite sample. Its flag prompts an examination of run metadata. It does not assign a version. Supply complete integer fold IDs from zero through K minus one and consistent one-dimensional group IDs.

## Compare actual releases

Set PY172, PY180 and PY191 to Python executables with the corresponding scikit-learn releases installed. Use the same NumPy and SciPy versions. The three processes run the same 500 synthetic inputs. Intermediate files contain ordered index fingerprints.

~~~sh
"$PY172" -B compare_versions.py > ./sgkf172.json
"$PY180" -B compare_versions.py > ./sgkf180.json
"$PY191" -B compare_versions.py > ./sgkf191.json
"$PY191" -B compare_versions.py ./sgkf172.json ./sgkf180.json ./sgkf191.json
~~~

The reference comparison is [version_checks.json](version_checks.json). The adaptation matched native 1.8.0 on every trial in each specific environment. This check makes no claim about earlier releases or other Python versions.

## Interpret the tables

- [Repository summaries](audited_studies_summary.csv) cover the 11 tabulated executions out of 13 reported. The two missing sample-data runs are excluded. Comparison labels describe archived observations and cannot establish the historical runtime. The source identifiers refer to earlier work.
- [Model summaries](retrained_models_summary.csv) include 16 comparisons on four datasets. Deltas use percentage points and can differ by up to 0.01 point when recalculated from rounded scores. The eight models on a single superseded design share the same folds. The script checks their reported directions without treating them as independent replications. Reproducing model training requires additional data and logs.

Compile Albayrak_2027_SGKF.tex twice with pdfLaTeX. See [LICENSE](LICENSE) for the software and documentation licenses and [CITATION.cff](CITATION.cff) for citation metadata.
