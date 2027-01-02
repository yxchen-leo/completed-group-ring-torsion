# Verification record

Version 1.3.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [Reproduction instructions](../docs/reproducibility.md)

## Formal proofs

| Check | Result |
| --- | --- |
| [Fresh compilation](lean.log) | 343 Lean modules, rebuilt with pinned dependencies and no project build artifacts |
| Independent comparison | Lake.Check matched all 139 statements and checked their referenced definitions |
| Axiom audit | All 2,670 named theorems and lemmas use a subset of `Classical.choice`, `Quot.sound` and `propext` |
| Kernel replay | `leanchecker --from-export` accepted the solution and the audited declarations with their dependencies in an empty environment |
| [Supplement](provenance.json) | All 50 theorem texts, including proofs, agree with the supplement. Seven of the eight files are unchanged. |

[Challenge](../lean/Challenge.lean) contains the 139 deliberate placeholders and imports Mathlib alone. The solution imports none of them. There are no proof placeholders in the solution or its library. The 139 statements consist of the previous 75, the 50 supplemental results and 14 additional results. Another 2,531 named theorems and lemmas are in the axiom audit and replay. The [theorem map](../docs/theorem-map.md) and [index](../docs/lean-index.md) identify both sets.

A second full build from a fresh extraction of the ancillary source archive reproduced the same module set, axiom reports, statement comparisons and successful kernel replay. Only the order of parallel builds changed. The local comparison and replay used Lean 4.35.0 on Windows. The [workflow](../.github/workflows/verify.yml) runs a separate Linux build and requests the additional Lake comparator when unprivileged namespaces are available.

## Manuscript and independent computations

The [article](../output/pdf/GroupRingTorsion.pdf) was rebuilt from source and from both source archives. The three PDFs were byte-identical with the recorded environment. The [paper log](paper.log) includes ink margins for all 24 pages, including running heads and page numbers.

The [finite checks](computations.log) reproduce all 12,727 marked grid tests, 4,080 sets of wedge parameters and 19,008 scaled outputs. The [corresponding proofs](../computations/README.md) establish the counts and algebraic identities. The execution of the Python programs is checked separately.

## Release files

| File | Contents | SHA-256 |
| --- | --- | --- |
| `GroupRingTorsion.pdf` | 24-page article | `a5e7c2fec78ffd796c8754f21eca869e9fd10dd5e587ba87ef5334e985f97a8c` |
| `paper-source.zip` | Ten TeX files with `main.tex` at the top level | `0a6122b00ecc59b73e0549e040a560ff826a73d485835e4ffd1656dca85474a6` |
| `GroupRingTorsion-arXiv.zip` | 373 files, including all Lean sources, checks and ancillary programs | `aa48c3fbfad0ddff0207fa090e59ffb567d0b7cf5f9b912c58a16aa0cd634236` |
| `SHA256SUMS.txt` | Digests of the preceding three files | `75680d297a05dae1c4250e8360f7aeb526f83f5def10e784acd6b8da74f1050e` |

The manuscript ZIP with ancillary files is a reproduction package. Its name implies no submission to a preprint service. The [release page](https://github.com/yxchen-leo/completed-group-ring-torsion/releases/tag/v1.3.0) supplies both source archives.

Run `python -B scripts/verify_release.py` to check the repository inventory, recorded proof scope, 50 supplemental proof digests and generated declaration index. The manifest covers all tracked files except itself and the checksum list. The checksum list also covers the manifest. File identity and formal verification address different questions. Neither establishes priority or peer review.
