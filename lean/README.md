# Completed group rings in Lean

Lean 4.35.0 · [Mathlib 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) · [Theorem map](../docs/theorem-map.md)

[GroupRingTorsion.lean](GroupRingTorsion.lean) is the library entry. [Solution.lean](Solution.lean) gives the answer and the implications from the library. [Challenge.lean](Challenge.lean) is a separate comparison file. Its 16 placeholders belong only to that file. [Audit.lean](Audit.lean) imports the solution and reports the 16 selected theorems and 181 other declarations.

| Module | Purpose |
| --- | --- |
| [TorsionSpec](TorsionSpec.lean) | Completed group ring, two balancing presentations, question and catalogue formulation |
| [TorsionPlane](TorsionPlane.lean) | Port of the order-two witness to Lean 4.35.0, including the strengthened parameter choice |
| [RankSix](RankSix.lean) | Identify the abstract subgroup with the free abelian group on six generators |
| [TorsionGrid](TorsionGrid.lean) | Formal power series, compactness, coordinate shifts and independence modulo two |
| [TensorBridge](TensorBridge.lean) | Change of scalars in the abelian case, balancing, saturation and transport of independent elements |
| [TensorUniversal](TensorUniversal.lean) | Universal property for balanced biadditive maps and the test by multiplication by p |
| [IntegralGrid](IntegralGrid.lean) | Integral identities and the conditional direct-sum argument for arbitrary m greater than one |

The chosen basis in [RankSix](RankSix.lean) uses the horizontal coordinates a and c and the vertical coordinates −b and −d. Thus the subgroup agrees with the one in Section 2.2 after changing the signs of the vertical parameters. The arbitrary-order lemma in [IntegralGrid](IntegralGrid.lean) assumes that the corner has the specified order after reduction.

Run these commands from this directory.

```sh
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py
```

See [reproduction](../docs/reproducibility.md) for a separate dependency cache and the export checks. The [module inventory](audit.json) gives the import order. [Source attribution](../docs/contributions.md) and [upstream notice](UPSTREAM-NOTICE.txt) cover reused work.
