# Completed group rings in Lean

Lean 4.35.0 · [Mathlib 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) · [Theorem map](../docs/theorem-map.md)

[GroupRingTorsion.lean](GroupRingTorsion.lean) is the library entry. [Solution.lean](Solution.lean) gives the answer and the implications from the library. [Challenge.lean](Challenge.lean) is a separate comparison file. Its 75 placeholders belong only to that file. [Audit.lean](Audit.lean) imports the solution and reports the 75 selected theorems and 948 other declarations.

| Module | Purpose |
| --- | --- |
| [TorsionSpec](TorsionSpec.lean) | Completed group ring, two balancing presentations, question and catalogue formulation |
| [TorsionPlane](TorsionPlane.lean) | Port of the order-two witness to Lean 4.35.0, including the strengthened parameter choice |
| [RankSix](RankSix.lean) | Identify the abstract subgroup with the free abelian group on six generators |
| [TorsionGrid](TorsionGrid.lean) | Formal power series, compactness, coordinate shifts and independence modulo two |
| [TensorBridge](TensorBridge.lean) | Change of scalars in the abelian case, balancing, saturation and transport of independent elements |
| [TensorUniversal](TensorUniversal.lean) | Universal property for balanced biadditive maps and the test by multiplication by p |
| [IntegralGrid](IntegralGrid.lean) | Integral identities and the conditional direct-sum argument for arbitrary m greater than one |
| [FiniteRelations](FiniteRelations.lean) | §2.4. Finite witnesses of tensor equalities and countable avoidance over arbitrary countable bases |
| [PrimeChoice](PrimeChoice.lean) | §2.4. Simultaneous choices over a finite coefficient ring by lists of linear functional values |
| [PrimeAxes](PrimeAxes.lean) | §2.1–2.2. Integral axes, pro-p quotients, compactness and character jets in the inverse limit |
| [PrimeCorner](PrimeCorner.lean) | §2.3. Corner descent and detection of every nonzero scalar including nonunits |
| [PrimeSeparation](PrimeSeparation.lean) | §2.3–2.4. Separation over prime powers and divisibility by every coordinate power |
| [PrimeEvaluation](PrimeEvaluation.lean) | §2.1. Finite quotient evaluation and passage to two-variable series |
| [PrimeChart](PrimeChart.lean) | §2.3–2.4. The axis agreement quotient and the six balancing equations |
| [PrimeGroup](PrimeGroup.lean) | §2.2. Rank, density and the passage to balanced relations |
| [PrimeGrid](PrimeGrid.lean) | §2.2–2.3. Integral remainders, annihilation and independence tests in finite characteristic |
| [PrimeFamily](PrimeFamily.lean) | §1.1 and 6.1. The prime-power embedding and one parameter choice for all exponents |
| [PlaneSupport](PlaneSupport.lean) | §4.5–4.6. Integral recovery from boundary data, separatedness and cycle lifting |
| [ExteriorLines](ExteriorLines.lean) | §3.1 and 5.1. Exterior squares of split line submodules and the rank obstruction |
| [PlaneRecovery](PlaneRecovery.lean) | §3.1 and 4.6. Conditional additive formula and rank bound with explicit inputs |
| [PairFactors](PairFactors.lean) | §5.2. Two-axis wedge expansion, saturation and the elementary divisors of all the blocks |
| [LocalSteps](LocalSteps.lean) | §3.4–5.3. Descent of finite systems, regular pairs, denominator clearing and patching |
| [CosetTensor](CosetTensor.lean) | §5.3 and 6.1. Decomposition and transfer from finite coset coordinates |
| [OrderTransfer](OrderTransfer.lean) | §6.4. Index bound and lifting countably many independent elements after transfer |
| [GeneratorAction](GeneratorAction.lean) | §6.2–6.3. Orders, residue permutations, cyclotomic orthogonality and clearing factors |
| [CountableAvoidance](CountableAvoidance.lean) | §2.4. Finite relations and countability of exceptional differences over a countable ring |
| [OrderDetection](OrderDetection.lean) | §2.3. Residue gaps and the corner order test |
| [PrimeCharacters](PrimeCharacters.lean) | §2.3–2.4. Characters on the two axes and simultaneous regular choices |
| [PadicPlane](PadicPlane.lean) | §2.1. Plane topology, group-ring jets and congruence neighborhoods |
| [CharacterEvaluation](CharacterEvaluation.lean) | §2.1. Reduction of integral characters on both axes |
| [IntegralTensors](IntegralTensors.lean) | §2.2–2.3. The integral grid and its test against the reduced character tensor |
| [ArbitraryOrder](ArbitraryOrder.lean) | §1.1 and 2. Passage to the algebraic tensor and a direct sum indexed by the natural numbers |
| [CompletedMaps](CompletedMaps.lean) | §5.3. Continuous group maps, finite coordinates and cutting down to an open subgroup |
| [Cosets](Cosets.lean) | §5.3. Left and right coordinates in completed group rings |
| [BalancedMaps](BalancedMaps.lean) | §5.3. Functoriality, retractions, products and the ordinary tensor |
| [OpenSubgroups](OpenSubgroups.lean) | §5.3. One and two coset indices for the two balancing subgroups |
| [FiniteTensor](FiniteTensor.lean) | §5.3. Collapse of the tensor over a dense subgroup of a finite group |
| [Transfer](Transfer.lean) | §6.1. Finite-index transfer and the index multiple |
| [Survival](Survival.lean) | §6.1. Passage through a finite-index subgroup with a bounded loss of order |
| [SeriesFlat](SeriesFlat.lean) | §2.1. Flatness of power series and of the polynomial tensor |
| [StageApproximation](StageApproximation.lean) | §2.1. Approximation through finite group-ring stages |
| [Iwasawa](Iwasawa.lean) | §2.1. Integral power series isomorphism on the p-adic plane |
| [AxisDifference](AxisDifference.lean) | §2.1–2.2. Characters and division along each axis |
| [RingPresentations](RingPresentations.lean) | §2.1. Universal presentations of commutative rings by balancing equations |
| [PolynomialTensor](PolynomialTensor.lean) | §2.1. Polynomial balancing, equations and reduction modulo a prime power |
| [GroupEquations](GroupEquations.lean) | §2.1. Comparison of the ordinary subgroup tensor with the ring of equations |
| [CyclotomicPeriod](CyclotomicPeriod.lean) | §6.2. Orders and cyclotomic periods of the finite action |
| [AffineGroup](AffineGroup.lean) | §6.2. The finite affine p-group and its action |
| [IntegralColumns](IntegralColumns.lean) | §6.2. Integral column operations in the cyclotomic construction |
| [PureColumns](PureColumns.lean) | §6.2. Isolation of the selected columns |
| [TwoLifts](TwoLifts.lean) | §6.2–6.3. The two generating lifts and the recovered translations |
| [GeneratorIndex](GeneratorIndex.lean) | §6.4. Index bounds for the recovered translations |
| [ProductLattice](ProductLattice.lean) | §6.1–6.4. Products of the underlying lattices and transfer to the generated group |
| [AffineTopology](AffineTopology.lean) | §6.3. Topology of the ambient semidirect product |
| [ClosedCongruences](ClosedCongruences.lean) | §6.3. Closed congruence restrictions and absence of finite-order elements |
| [ProEnvelope](ProEnvelope.lean) | §6.3. The pro-p property and the open abelian subgroup |
| [AmbientChange](AmbientChange.lean) | §6.4. Invariance of the closed ambient group under rescaling |
| [TranslationKernel](TranslationKernel.lean) | §6.3–6.4. The open translation kernel |
| [FixedEnvelope](FixedEnvelope.lean) | §6.1–6.4. A fixed torsion-free virtually abelian ambient group for every order at a prime |
| [CyclicCoordinates](CyclicCoordinates.lean) | §5.3. Closed graph of integer powers and coordinates for a dense infinite cyclic subgroup |
| [CyclicTensor](CyclicTensor.lean) | §5.3. The cyclic tensor as a retract of the tensor for the integral axes |
| [MinimumGenerators](MinimumGenerators.lean) | §6.1. Exclusion of all cyclic generating sets and the exact two-generator minimum |

The chosen basis in [RankSix](RankSix.lean) uses the horizontal coordinates a and c and the vertical coordinates −b and −d. Thus the subgroup agrees with the one in Section 2.2 after changing the signs of the vertical parameters. The arbitrary-order lemma in [IntegralGrid](IntegralGrid.lean) assumes that the corner has the specified order after reduction.

The [prime-power proof](PrimeFamily.lean#L132) establishes the required order for every nonzero residue, including nonunits. It chooses the four parameters before quantifying over the exponent. The additive embedding lands in the algebraic tensor over the ordinary subgroup ring. The proof of Theorem 1.1 uses no plane classification.

A second implementation in [ArbitraryOrder](ArbitraryOrder.lean) indexes the family by natural numbers. [FixedEnvelope](FixedEnvelope.lean) uses it to realize every order in a single group at a fixed prime. [CyclicTensor](CyclicTensor.lean) proves that one generator cannot suffice by a retraction to the two coordinate axes. [MinimumGenerators](MinimumGenerators.lean#L40) combines the two bounds. Both coset decompositions for completed rings are proved in [OpenSubgroups](OpenSubgroups.lean).

For the plane classification, read the hypotheses in [PlaneRecovery](PlaneRecovery.lean) together with the [scope table](../docs/theorem-map.md#arguments-in-the-paper-and-finite-checks). The additive comparison uses specified maps and lifting data. The required geometric construction for all dense subgroups remains in the manuscript.

Run these commands from this directory.

```sh
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py
```

See [reproduction](../docs/reproducibility.md) for a separate dependency cache and the export checks. The [module inventory](audit.json) gives the import order. [Source attribution](../docs/contributions.md) and [upstream notice](UPSTREAM-NOTICE.txt) cover reused work.
