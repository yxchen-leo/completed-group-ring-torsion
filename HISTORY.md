# Version history

## Repository release v1.2.0 · 1 January 2027

The [paper](output/pdf/GroupRingTorsion.pdf) and [Lean proof](lean/PrimeFamily.lean#L132) describe a common parameter choice for all positive exponents at a fixed prime. The dense rank-six subgroup varies with the scaling. The countable direct sum embeds in the original algebraic tensor and survives reduction.

Fifty-five new Lean modules include finite witnesses, countable avoidance, the prime-power grid, recovery from supported boundary data, exterior squares, localization, elementary factors and transfer. They also cover the power series isomorphism, both open-subgroup formulas, a single torsion-free virtually abelian group for each prime and the exclusion of one generator. The proof of the exact [two-generator minimum](lean/MinimumGenerators.lean) uses a direct retraction independent of the plane classification. The [theorem map](docs/theorem-map.md) lists the hypotheses of the later deductions and the remaining written arguments.

The [verification record](verification/README.md) covers 75 independent statement comparisons (the original 16 and 59 additions), 1,023 axiom reports, kernel replay, the finite tests and both manuscript source archives.

## Repository release v1.1.0 · 20 December 2026

The [paper](output/pdf/GroupRingTorsion.pdf) clarifies the order test, the maps on homology with support, the choice of parameters for different orders and the integral factor in the two-generator construction. The computation now traces the signed commutator to the scaled vectors in every basis position.

The formal proof moves to Lean 4.35.0. The new [theorem map](docs/theorem-map.md) distinguishes the 16 separately compared statements from the 181 auxiliary proofs and the paper arguments. The earlier [catalogue submission](https://github.com/lefttosolve2/open-math-agents/pull/307328) was merged on 19 December 2026.

## Repository release v1.0.1 · 18 December 2026

Clarify the dense subgroup assumption and the algebraic tensor product. Repair the inline prime notation on GitHub. The manuscript and proof sources are unchanged from v1.0.0.

## 1.0.0 · 18 December 2026

First standalone edition of *Torsion in algebraic tensor products of completed group rings*.

The algebraic tensor square of a completed group ring over a dense subgroup ring can have additive torsion. We give prescribed orders, compute the torsion in the p-adic plane, and construct fixed torsion-free ambient groups admitting two-generator examples.

The earlier formal solution to [MathOverflow 300445](https://mathoverflow.net/questions/300445) was submitted on 2026-12-17 UTC in [Left to Solve pull request #307328](https://github.com/lefttosolve2/open-math-agents/pull/307328) by [yxchen-leo](https://github.com/yxchen-leo). The reference revision is [`712f7b324d70`](https://github.com/lefttosolve2/open-math-agents/blob/712f7b324d705448e383d299ee7af41ca10daa93/proofs/mo-300445.lean). This standalone edition builds on that public submission. The link records provenance and carries no assertion about merger, external review or credit allocation.

The [tagged release](https://github.com/yxchen-leo/completed-group-ring-torsion/releases/tag/v1.0.0) includes the PDF and a TeX archive. The [verification manifest](https://github.com/yxchen-leo/completed-group-ring-torsion/blob/v1.0.0/verification/manifest.json) identifies the checked files, toolchain and scope. The release date follows the author's local calendar.
