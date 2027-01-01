# Verification record

Version 1.2.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [How to reproduce the checks](../docs/reproducibility.md)

| Check | Result |
| --- | --- |
| [Fresh build](lean.log) | 66 modules built from the pinned Lean and Mathlib sources with cached dependencies |
| Axiom audit | 1,023 declarations, each using a subset of `Classical.choice`, `Quot.sound` and `propext` |
| Independent comparison | `Lake.Check` matched the 75 selected statements and their referenced definitions |
| Kernel replay | `leanchecker --from-export` accepted the solution with all audited declarations and their dependencies |
| [Finite examples](computations.log) | The recorded output agrees with the new run |
| [Manuscript](paper.log) | Tectonic compiled the manuscript from source and again from a fresh extraction |
| [Margins](../scripts/check_pdf.py) | All 22 pages passed the one-inch check, including running heads and page numbers |

The separate `Challenge.lean` file contains 75 deliberate placeholders. The solution imports none of them. The comparison used the public Lake libraries and Lean kernel on Windows. The optional Linux comparator has its own CI output. The [theorem map](../docs/theorem-map.md) describes the relation of the formal statements to the mathematics in the paper.

Run `python scripts/verify_release.py` to check the file inventory. The manifest covers the source files, PDF and logs. The checksum list also covers the manifest and excludes itself. Checksums establish file identity. They make no claim about mathematical novelty or peer review.

## Two source archives

The release attachment `paper-source.zip` contains the TeX sources for the article. Its digest is `3d775478c0c7755f2e591d70df659bb1e1b308a2f547107c9cbbc6a95d550c42`. Rebuilding from an isolated extraction with the recorded environment produced a byte-identical PDF with SHA-256 `a1e236f256e0e1d20fce46d042891cb37cdb8c59313b1bfdaec3d0acbfaa47d0`.

Running `python scripts/package_arxiv.py --test` also includes the Lean library, verification scripts and programs for the examples. The resulting `GroupRingTorsion-arXiv.zip` has 95 files. Its SHA-256 is `08a8ac422046bebd6642448aed94057ba6c6e264ef05b69e8ee584db5fc3ca3f`. Both source archives are included in the release.
