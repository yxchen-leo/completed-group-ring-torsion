# Reproducing version 1.2.0

Use a clean checkout. Run the commands in the repository root except for the indicated Lake steps. The scripts require Python 3.10 or later and its standard library. Use `python3` where appropriate.

## Files and finite calculations

```sh
python -B scripts/verify_all.py --quick
```

This verifies the SHA-256 inventory, repeats the [computations](../computations/README.md) with assertions enabled and builds the source ZIP. It omits both compilers. The manifest lists the release assets separately from the source and ancillary ZIP.

## Formal proofs

Use Git and [elan](https://github.com/leanprover/elan). The [toolchain](../lean/lean-toolchain) selects Lean 4.35.0. Keep [lake-manifest.json](../lean/lake-manifest.json) unchanged.

```sh
cd lean
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py
```

The last command starts with a new temporary build directory. For prebuilt dependencies, omit the Lake commands and pass `--mathlib PATH` pointing to the pinned Mathlib checkout, with the other checkouts in its `.lake/packages`. The default runs one Lean process at a time. Pass `--jobs 4` to build independent modules concurrently when memory permits. Use `--temp-dir PATH` to choose an existing writable parent for the temporary build and exports.

The script checks the nine dependency revisions and verifies the [module list](../lean/audit.json). It rebuilds the 66 modules and reads the axiom reports for 1,023 declarations. The [comparison](../scripts/CheckTypes.lean) uses Lean's Lake.Check libraries on two separate exports. Only the 75 theorem proofs may differ in the selected statements and their defining data. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The solution is replayed with `leanchecker --from-export` in an empty environment.

On Linux with working unprivileged user namespaces and bubblewrap, append `--lake-comparator` to run the Lake command as an additional check. See the [workflow](../.github/workflows/verify.yml) for the exact invocation and the fallback when user namespaces are unavailable.

## Manuscript

Install Tectonic or XeLaTeX. Use Poppler's `pdfinfo` and `pdftoppm` for the separate layout test.

```sh
python -B scripts/verify_all.py --paper-only --engine tectonic
python -B scripts/check_pdf.py build/GroupRingTorsion.pdf
```

Use `--cached` with a populated Tectonic cache, or `--engine xelatex` for XeLaTeX. The script checks the final log, repeats the exact examples, creates `build/GroupRingTorsion-arXiv.zip` and rebuilds the paper from an isolated extraction. The ZIP includes ancillary proofs and computations. It is a local packaging format and implies no submission to a preprint service. The release also supplies `paper-source.zip` with just the article sources. Both have `main.tex` at the top level.

## Combined check

```sh
python -B scripts/verify_all.py --engine tectonic
```

For a modified checkout use `--worktree` to skip comparison with the published hashes. The [record](../verification/README.md) gives the tool versions, checks and digests. Different TeX installations can produce different PDF bytes.
