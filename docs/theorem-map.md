# Paper and Lean correspondence

[Paper](../output/pdf/GroupRingTorsion.pdf) · [Solution](../lean/Solution.lean) · [Axiom audit](../lean/Audit.lean) · [Rebuild log](../verification/lean.log)

## Reading the statement

[TorsionSpec.lean](../lean/TorsionSpec.lean) forms the inverse limit over open normal subgroups. In the algebraic tensor over the coefficient ring, a class vanishes after balancing precisely when its representative belongs to the span of the displayed differences. A finite sum of group elements gives a finite sum of these relations by bilinearity. Thus the formal test covers the ordinary dense subgroup ring.

`Target` is a proposition asking for torsion-freeness for every prime, group and dense finitely generated subgroup. A single witness at two disproves it. No hypothesis for the general classification is used in this refutation.

## Audited declarations

The first row gives the public interface. The remaining rows identify declarations used to check the argument and examples.

| Paper or role | Module | Lean declaration |
|---|---|---|
| Introduction and Section 7, negation of the universal torsion-free assertion | [Solution](../lean/Solution.lean) | `GroupRingTorsionClaim.counterexample` |
| Section 1, negation of the original universal claim | [TorsionPlane](../lean/TorsionPlane.lean) | `OMA.disproof` |
| Section 7, nonzero class killed by two | [TorsionPlane](../lean/TorsionPlane.lean) | `PadicBalance.witness` |
| Section 7, independent binary family | [TorsionGrid](../lean/TorsionGrid.lean) | `PadicBalance.infinite_binary_torsion` |

## Boundary of the formalization

The Lean result refutes the original universal claim and proves independence modulo two in one construction. It does not formalize the full all-prime theorem, the exterior-square classification, minimal rank or the two-generator theorem.

[Challenge.lean](../lean/Challenge.lean) is a specification with 1 intentional placeholder. The proof imports no such file. The type comparison reads the two compiled environments independently. See [reproduction instructions](reproducibility.md) for how to repeat it.
