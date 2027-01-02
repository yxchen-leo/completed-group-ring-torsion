# Completed group rings in Lean

Lean 4.35.0 · [Mathlib 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) · [Theorem map](../docs/theorem-map.md) · [All declarations](../docs/lean-index.md)

Import [GroupRingTorsion](GroupRingTorsion.lean) for the library. [Solution](Solution.lean) gives the answer and several combined statements. [Challenge](Challenge.lean) is compiled separately from Mathlib imports alone. Its 139 placeholders specify the comparison tasks. [Audit](Audit.lean) imports only the solution and requests axiom reports for 139 compared and 2,531 additional named theorems and lemmas.

## Reading paths

* **General plane formula.** Start with [PlaneObjects](PlaneObjects.lean) and [supported_tensor](Solution.lean#L266). The subgroup is given before the coordinate system. The hypothesis list consists of finite generation and density at a prime. [PlaneTheorem](PlaneTheorem.lean) constructs the comparison, [PlaneClassification](PlaneClassification.lean) gives the bounded additive invariant and [PlaneRecovery](PlaneRecovery.lean) retains the older conditional deduction as a separate lemma.
* **Homology with support.** [SupportedHomology](SupportedHomology.lean) gives the integral and reduced descriptions in total degree $n-2$. [LocalizedNaturality](LocalizedNaturality.lean) gives both comparison squares. [LocalizedRow](LocalizedRow.lean), [LocalizedBoundaryImage](LocalizedBoundaryImage.lean) and [LocalizedLifting](LocalizedLifting.lean) treat the exact row, the image of the connecting map and the lift of degree-one classes.
* **Order and sharpness.** [PrimeFamily](PrimeFamily.lean) proves the direct construction for all exponents. The vertical parameters there have the opposite signs to those in Section 2.2. [ExplicitFamily](ExplicitFamily.lean) chooses the corresponding signed inputs. [ExplicitGrid](ExplicitGrid.lean) identifies the class indexed by $(i,j)$ in Lean with the paper's $T_{i+1,j+1}$. [MixedFactors](MixedFactors.lean) allows zero exponents.
* **Ambient groups.** [LineTheorem](LineTheorem.lean) proves the one-variable case by localization. [OpenDimension](OpenDimension.lean) also uses the plane calculation. [FixedEnvelope](FixedEnvelope.lean) and [MinimumGenerators](MinimumGenerators.lean) prove the two-generator minimum directly from the prime-power construction and the cyclic retraction.

## Build and verify

Run from this directory.

```sh
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py --jobs 2
```

See [reproduction](../docs/reproducibility.md) for cache, export and replay options. [The audit configuration](audit.json) gives the import order. [Credits](../docs/contributions.md) and the [upstream notice](UPSTREAM-NOTICE.txt) cover reused work.

## Module directory

The numbers refer to sections of the [article](../output/pdf/GroupRingTorsion.pdf). The [declaration index](../docs/lean-index.md) gives individual source lines. All 339 library source files below are included by the library entry point.

| Section | Purpose | Modules |
| --- | --- | --- |
| 1 and 2 | Passage to the algebraic tensor and a direct sum indexed by the natural numbers | [ArbitraryOrder](ArbitraryOrder.lean) |
| 1 and 6.1 | The prime-power embedding and one parameter choice for all exponents | [PrimeFamily](PrimeFamily.lean) |
| 2 | Identify the abstract subgroup with the free abelian group on six generators | [RankSix](RankSix.lean) |
| 2 | Formal power series, compactness, coordinate shifts and independence modulo two | [TorsionGrid](TorsionGrid.lean) |
| 2 | Integral identities and the conditional direct-sum argument for arbitrary m greater than one | [IntegralGrid](IntegralGrid.lean) |
| 2.1 | Finite quotient evaluation and passage to two-variable series | [PrimeEvaluation](PrimeEvaluation.lean) |
| 2.1 | Plane topology, group-ring jets and congruence neighborhoods | [PadicPlane](PadicPlane.lean) |
| 2.1 | Reduction of integral characters on both axes | [CharacterEvaluation](CharacterEvaluation.lean) |
| 2.1 | Flatness of power series and of the polynomial tensor | [SeriesFlat](SeriesFlat.lean) |
| 2.1 | Approximation through finite group-ring stages | [StageApproximation](StageApproximation.lean) |
| 2.1 | Integral power series isomorphism on the p-adic plane | [Iwasawa](Iwasawa.lean) |
| 2.1 | Universal presentations of commutative rings by balancing equations | [RingPresentations](RingPresentations.lean) |
| 2.1 | Polynomial balancing, equations and reduction modulo a prime power | [PolynomialTensor](PolynomialTensor.lean) |
| 2.1 | Comparison of the ordinary subgroup tensor with the ring of equations | [GroupEquations](GroupEquations.lean) |
| 2.1–2.2 | Integral axes, pro-p quotients, compactness and character jets in the inverse limit | [PrimeAxes](PrimeAxes.lean) |
| 2.1–2.2 | Characters and division along each axis | [AxisDifference](AxisDifference.lean) |
| 2.2 | Rank, density and the passage to balanced relations | [PrimeGroup](PrimeGroup.lean) |
| 2.2 and 5.2 | Grid cycles and negative monomials in the ordinary tensor | [GridCycle](GridCycle.lean) · [CyclicSupport](CyclicSupport.lean) · [GridVector](GridVector.lean) · [GridCoordinates](GridCoordinates.lean) · [GridEntries](GridEntries.lean) · [GridFractions](GridFractions.lean) · [ExplicitGrid](ExplicitGrid.lean) |
| 2.2–2.3 | Integral remainders, annihilation and independence tests in finite characteristic | [PrimeGrid](PrimeGrid.lean) |
| 2.2–2.3 | The integral grid and its test against the reduced character tensor | [IntegralTensors](IntegralTensors.lean) |
| 2.3 | Corner descent and detection of every nonzero scalar including nonunits | [PrimeCorner](PrimeCorner.lean) |
| 2.3 | Residue gaps and the corner order test | [OrderDetection](OrderDetection.lean) |
| 2.3–2.4 | Separation over prime powers and divisibility by every coordinate power | [PrimeSeparation](PrimeSeparation.lean) |
| 2.3–2.4 | The axis agreement quotient and the six balancing equations | [PrimeChart](PrimeChart.lean) |
| 2.3–2.4 | Characters on the two axes and simultaneous regular choices | [PrimeCharacters](PrimeCharacters.lean) |
| 2.4 | Filtered colimits, finite relations and uniform avoidance | [TensorLimits](TensorLimits.lean) · [FiniteRowLimits](FiniteRowLimits.lean) · [UniformAvoidance](UniformAvoidance.lean) · [FilteredAvoidance](FilteredAvoidance.lean) |
| 2.4 | Finite witnesses of tensor equalities and countable avoidance over arbitrary countable bases | [FiniteRelations](FiniteRelations.lean) |
| 2.4 | Simultaneous choices over a finite coefficient ring by lists of linear functional values | [PrimeChoice](PrimeChoice.lean) |
| 2.4 | Finite relations and countability of exceptional differences over a countable ring | [CountableAvoidance](CountableAvoidance.lean) |
| 3.1 | The lattice kernel and the rank of a line intersection | [LatticeCoordinates](LatticeCoordinates.lean) · [LineGenerator](LineGenerator.lean) · [LineRank](LineRank.lean) |
| 3.1 | Shared definitions of the plane, lines, principal parts and the left module formula | [PlaneObjects](PlaneObjects.lean) |
| 3.1 and 4.6 | Conditional additive formula and rank bound with explicit inputs | [PlaneRecovery](PlaneRecovery.lean) |
| 3.1 and 5.1 | Split integral line lattices and the rank obstruction | [IntegralLines](IntegralLines.lean) · [IntegralExterior](IntegralExterior.lean) |
| 3.1 and 5.1 | Exterior squares of split line submodules and the rank obstruction | [ExteriorLines](ExteriorLines.lean) |
| 3.1–3.2 | Changing the plane axes in the subgroup, the tensor and the lattice | [CoordinatePresentation](CoordinatePresentation.lean) · [DenseAxes](DenseAxes.lean) · [VariableChange](VariableChange.lean) · [LatticeChange](LatticeChange.lean) |
| 3.1–3.3 | Fractions on two opens and negative monomials | [DoubleFractions](DoubleFractions.lean) · [PlaneFractions](PlaneFractions.lean) |
| 3.1, 4.6 and 5.1 | The general left-module formula and the rank obstruction | [GeneralComparison](GeneralComparison.lean) · [PlaneTheorem](PlaneTheorem.lean) |
| 3.2 | Eliminating entries and flat extension of the polynomial diagonal | [AxisElimination](AxisElimination.lean) · [PolynomialRegular](PolynomialRegular.lean) · [DiagonalFlat](DiagonalFlat.lean) |
| 3.2 | Acyclicity and elimination in all positive degrees | [DropExterior](DropExterior.lean) · [AcyclicProjection](AcyclicProjection.lean) · [KoszulHomology](KoszulHomology.lean) · [PairElimination](PairElimination.lean) |
| 3.2 | Coset bases and elimination for arbitrary independent pairs | [OpenPair](OpenPair.lean) · [FiniteExpansion](FiniteExpansion.lean) · [CosetBasis](CosetBasis.lean) · [ReducedBasis](ReducedBasis.lean) · [IndependentElimination](IndependentElimination.lean) |
| 3.2 | Zeroth homology of the full tensor and coefficient reduction | [ZerothBalance](ZerothBalance.lean) · [ZerothReduction](ZerothReduction.lean) |
| 3.2 | The universal tensor after eliminating two entries | [PairTensor](PairTensor.lean) |
| 3.2–3.3 | Finite denominators, changes of support and the low Koszul complex | [CechSupport](CechSupport.lean) · [SupportChange](SupportChange.lean) · [KoszulLow](KoszulLow.lean) |
| 3.2–3.3 | Projection to the polynomial tensor and its reduction | [AxisProjection](AxisProjection.lean) · [PlaneReduction](PlaneReduction.lean) |
| 3.2–3.3 | Regularity and diagonal quotients for nonunit determinants | [CompactDivision](CompactDivision.lean) · [CharacterPairs](CharacterPairs.lean) · [PairRegularity](PairRegularity.lean) · [SupportPairs](SupportPairs.lean) |
| 3.2–3.3 | Integral basis changes and all-degree transport | [BasisMoves](BasisMoves.lean) · [MarkedBasis](MarkedBasis.lean) · [WindowIsomorphism](WindowIsomorphism.lean) · [ExteriorIsomorphism](ExteriorIsomorphism.lean) · [ReadLiftedBasis](ReadLiftedBasis.lean) · [FullTransport](FullTransport.lean) · [AllPresentations](AllPresentations.lean) |
| 3.3 | The diagonal after balancing the coordinate entries | [ThickDiagonal](ThickDiagonal.lean) · [KoszulStage](KoszulStage.lean) |
| 3.3 | Reading the exterior coefficient in total degree zero | [PlaneTensor](PlaneTensor.lean) · [ReadTop](ReadTop.lean) · [PlaneComparison](PlaneComparison.lean) |
| 3.3 | Exterior differentials, finite levels and the limit isomorphism | [KoszulExterior](KoszulExterior.lean) · [SupportedLimit](SupportedLimit.lean) · [SupportEquivalence](SupportEquivalence.lean) |
| 3.3 | All degrees of the comparison after coordinate elimination | [KoszulWindows](KoszulWindows.lean) · [AllDegreeComparison](AllDegreeComparison.lean) · [LatticeImage](LatticeImage.lean) |
| 3.3 | Determinant rule for enlargement of support | [EnlargeFractions](EnlargeFractions.lean) · [EnlargeSupport](EnlargeSupport.lean) |
| 3.3 | Reduction of the comparison at every precision | [FractionReduction](FractionReduction.lean) · [ExteriorReduction](ExteriorReduction.lean) · [PrecisionReduction](PrecisionReduction.lean) · [SupportReduction](SupportReduction.lean) · [PrecisionComparison](PrecisionComparison.lean) |
| 3.3 | The full tensor and the kernel of exterior projection on thickenings | [FullRegular](FullRegular.lean) · [InterchangeBlocks](InterchangeBlocks.lean) · [WedgePrefix](WedgePrefix.lean) · [AxialKernel](AxialKernel.lean) · [ThickKernel](ThickKernel.lean) |
| 3.3 | Logarithmic differentiation and the boundary criterion | [LogarithmicJet](LogarithmicJet.lean) · [SupportedDetection](SupportedDetection.lean) · [FullTest](FullTest.lean) |
| 3.3 | Corrected sections and the full diagonal isomorphism | [ExteriorReading](ExteriorReading.lean) · [FullImage](FullImage.lean) · [FullControl](FullControl.lean) · [CorrectedSections](CorrectedSections.lean) · [FullComparison](FullComparison.lean) · [FullLatticeComparison](FullLatticeComparison.lean) |
| 3.3 | Naturality on the full supported complex | [FullCoefficients](FullCoefficients.lean) · [FullEnlargement](FullEnlargement.lean) · [FullNaturality](FullNaturality.lean) · [FullPrecision](FullPrecision.lean) |
| 3.3 | Exactness, changes of denominator and equal supports | [SupportSequence](SupportSequence.lean) · [MatrixCharts](MatrixCharts.lean) · [DescentOfCharts](DescentOfCharts.lean) · [PuncturedChange](PuncturedChange.lean) · [EqualSupports](EqualSupports.lean) |
| 3.3 | Naturality of the comparison under lifts of basis changes | [NaturalBasis](NaturalBasis.lean) |
| 3.3 | Localized modules and the finite-denominator limit | [ModuleFractions](ModuleFractions.lean) · [AugmentedTotal](AugmentedTotal.lean) · [ClearTotal](ClearTotal.lean) · [TotalIsomorphism](TotalIsomorphism.lean) |
| 3.3 | Total differentials, the overlap formula and its naturality | [TotalDifferential](TotalDifferential.lean) · [KoszulTotal](KoszulTotal.lean) · [LocalizedComparison](LocalizedComparison.lean) · [LocalizedNaturality](LocalizedNaturality.lean) |
| 3.3 | The unaugmented complex and the exact row on both opens | [OpenTotal](OpenTotal.lean) · [OpenTotalOne](OpenTotalOne.lean) · [OpenTotalZero](OpenTotalZero.lean) · [LocalizedRow](LocalizedRow.lean) |
| 3.3 | The full localized comparison for every degree and both coefficient rings | [SupportedHomology](SupportedHomology.lean) |
| 3.3 and 4.4 | The diagonal maps in the exact row with their values on cycles | [DiagonalClasses](DiagonalClasses.lean) · [RowComparison](RowComparison.lean) · [DiagonalBoundary](DiagonalBoundary.lean) |
| 3.3 and 4.5–4.6 | The exact row and the overlap in lattice coordinates | [IntegralConnecting](IntegralConnecting.lean) · [SupportedRow](SupportedRow.lean) · [LatticeReading](LatticeReading.lean) · [FullSupportRow](FullSupportRow.lean) |
| 3.3 and 4.6 | Comparison in low degrees and forgetting support | [LowCoordinates](LowCoordinates.lean) · [CutRead](CutRead.lean) · [OrdinaryProjection](OrdinaryProjection.lean) · [OriginComparison](OriginComparison.lean) · [AugmentedFace](AugmentedFace.lean) · [ForgetSupport](ForgetSupport.lean) |
| 3.4 | Frobenius descent, separating derivations and ranks of forms | [DescendingFields](DescendingFields.lean) · [DifferentialTest](DifferentialTest.lean) · [SeparatingDerivations](SeparatingDerivations.lean) · [CurveRank](CurveRank.lean) |
| 3.4 | Degree characters, saturation and logarithmic independence | [DegreeCharacters](DegreeCharacters.lean) · [SaturatedLattice](SaturatedLattice.lean) · [IndependentLogs](IndependentLogs.lean) |
| 3.4 | Truncating integral relations and bounding transcendence degree | [KernelTruncation](KernelTruncation.lean) · [FaithfulCurve](FaithfulCurve.lean) |
| 3.4 | The Laurent field estimate for rank at most two | [FormalCurve](FormalCurve.lean) |
| 3.4 | Frobenius intersections and logarithmic independence | [CurveFields](CurveFields.lean) · [CurveForms](CurveForms.lean) · [LogCoordinates](LogCoordinates.lean) |
| 3.4–5.3 | Descent of finite systems, regular pairs, denominator clearing and patching | [LocalSteps](LocalSteps.lean) |
| 4.1 | Character independence and the primes of lines | [CharacterIndependence](CharacterIndependence.lean) · [GraphPrimes](GraphPrimes.lean) · [GraphCharacters](GraphCharacters.lean) |
| 4.1 | The curve parameter and finite extensions of the Laurent field | [LaurentDescent](LaurentDescent.lean) · [CurveParameter](CurveParameter.lean) |
| 4.1 | Application of the curve estimate away from the line primes | [PuncturedComparison](PuncturedComparison.lean) |
| 4.1 | Vanishing at points with faithful character group | [FaithfulLocalization](FaithfulLocalization.lean) |
| 4.1–4.2 | Local flatness and regularity of normalized character differences | [FlatCut](FlatCut.lean) · [RegularRatios](RegularRatios.lean) · [PrimeFlatness](PrimeFlatness.lean) · [FullSupport](FullSupport.lean) |
| 4.1–4.3 | Homology on two charts and their intersection | [LeadingRow](LeadingRow.lean) · [PlaneOverlap](PlaneOverlap.lean) · [PlaneCharts](PlaneCharts.lean) |
| 4.1–4.3 | Line primes and support of positive homology | [ChartClearing](ChartClearing.lean) · [DetectSupport](DetectSupport.lean) · [PuncturedPoints](PuncturedPoints.lean) · [StalkIndex](StalkIndex.lean) · [LineSupport](LineSupport.lean) · [PuncturedStalks](PuncturedStalks.lean) |
| 4.2 | Koszul syzygies for regular entries followed by zero entries | [KoszulWedges](KoszulWedges.lean) · [RegularBlocks](RegularBlocks.lean) |
| 4.2 | An integral basis adapted to a line | [LatticeBasis](LatticeBasis.lean) · [LineGeometry](LineGeometry.lean) |
| 4.2 | Regular blocks and positive Koszul homology | [ExteriorRows](ExteriorRows.lean) · [PositiveKoszul](PositiveKoszul.lean) · [RegularCuts](RegularCuts.lean) · [LineRegularity](LineRegularity.lean) |
| 4.2 | Localization and the line calculation at all thicknesses | [GraphLocalization](GraphLocalization.lean) · [TransverseBlock](TransverseBlock.lean) · [LocalLine](LocalLine.lean) · [AdaptedLines](AdaptedLines.lean) |
| 4.2–4.3 | Change of coefficients, clearing denominators and division at a line | [LocalClearing](LocalClearing.lean) · [KoszulBase](KoszulBase.lean) · [LineDivision](LineDivision.lean) |
| 4.2–4.3 | Adapted bases, words and local homology of the full tensor | [AdaptedFrames](AdaptedFrames.lean) · [GroupWords](GroupWords.lean) · [FullLines](FullLines.lean) |
| 4.2–4.3 | Corrected words and generators at the chosen line prime | [JetWords](JetWords.lean) · [AdaptedRegular](AdaptedRegular.lean) · [FirstDirection](FirstDirection.lean) · [AdaptedGeneration](AdaptedGeneration.lean) · [ChoosePoint](ChoosePoint.lean) · [LineRepresentatives](LineRepresentatives.lean) |
| 4.2–4.4 | Integral characters, primitive directions and divided wedges | [CharacterJets](CharacterJets.lean) · [LineCharacters](LineCharacters.lean) · [MarkedWedges](MarkedWedges.lean) · [PrimitiveDirections](PrimitiveDirections.lean) · [IntegralRelators](IntegralRelators.lean) · [LineComparison](LineComparison.lean) |
| 4.3 | Patching finitely supported germs on a principal open | [StalkSupport](StalkSupport.lean) · [DiscreteStalks](DiscreteStalks.lean) · [StalkPatching](StalkPatching.lean) · [PrincipalStalks](PrincipalStalks.lean) |
| 4.3 | Gluing on two opens and the direct sum of stalks | [OverlapStalks](OverlapStalks.lean) · [OpenFaces](OpenFaces.lean) · [OpenOverlap](OpenOverlap.lean) · [PuncturedGerms](PuncturedGerms.lean) · [StalkDecomposition](StalkDecomposition.lean) |
| 4.3 | Integral numerators with a single transverse denominator | [CorrectedFrame](CorrectedFrame.lean) · [IntegralNumerators](IntegralNumerators.lean) · [LiftMarked](LiftMarked.lean) · [TransverseDenominator](TransverseDenominator.lean) · [StalkRepresentatives](StalkRepresentatives.lean) |
| 4.3–4.4 | A punctured representative supported at one line | [LinePair](LinePair.lean) · [IsolatedGerms](IsolatedGerms.lean) · [IsolatedLine](IsolatedLine.lean) · [SingleLineImage](SingleLineImage.lean) |
| 4.3–4.6 | Stalk coordinates and the connecting images on the localized charts | [LocalizedBoundaryImage](LocalizedBoundaryImage.lean) |
| 4.4 | Injectivity of integral projection by the adjugate identity | [ExteriorCancellation](ExteriorCancellation.lean) · [IntegralProjection](IntegralProjection.lean) |
| 4.4–4.5 | The integral line basis and realization of its exterior image | [DifferenceBasis](DifferenceBasis.lean) · [LineBasis](LineBasis.lean) · [LineRealization](LineRealization.lean) |
| 4.4–4.5 | Elimination on the punctured plane and integral extension | [ChartElimination](ChartElimination.lean) · [FreeFractions](FreeFractions.lean) · [IntegralExtension](IntegralExtension.lean) · [LineExtension](LineExtension.lean) |
| 4.4–4.6 | Transport of the line relations into exterior coordinates | [TransportLines](TransportLines.lean) · [BoundaryIdentification](BoundaryIdentification.lean) |
| 4.4–4.6 | Projection, connecting homomorphisms and integral lifting | [ExactAxes](ExactAxes.lean) · [PuncturedProjection](PuncturedProjection.lean) · [OpenDivision](OpenDivision.lean) · [OpenOne](OpenOne.lean) · [ProjectedBoundary](ProjectedBoundary.lean) · [FullPunctured](FullPunctured.lean) |
| 4.4–4.6 | Corrected words and the integral and reduced line images | [CorrectedWord](CorrectedWord.lean) · [LineBoundary](LineBoundary.lean) · [BoundaryReduction](BoundaryReduction.lean) · [IntegralImage](IntegralImage.lean) · [FiniteImage](FiniteImage.lean) |
| 4.5 | Reduction of the two-open complex and lifting at every precision | [OpenSpecialization](OpenSpecialization.lean) · [KoszulCoefficients](KoszulCoefficients.lean) · [ChartSpecialization](ChartSpecialization.lean) · [PuncturedSurjection](PuncturedSurjection.lean) |
| 4.5–4.6 | Lifting cycles on two charts and integral recovery | [ChartLift](ChartLift.lean) · [OverlapLift](OverlapLift.lean) · [SupportBridge](SupportBridge.lean) |
| 4.5–4.6 | Cycles on the punctured plane, image and lifting | [OpenZero](OpenZero.lean) · [OpenBoundary](OpenBoundary.lean) · [ConnectingImage](ConnectingImage.lean) · [PuncturedHomology](PuncturedHomology.lean) |
| 4.5–4.6 | Lifting for the localized complex and integral regularity | [LocalizedLifting](LocalizedLifting.lean) |
| 4.5–4.6 | Integral recovery from boundary data, separatedness and cycle lifting | [PlaneSupport](PlaneSupport.lean) |
| 4.6 | Left-module torsion after tensoring with principal parts | [PlaneTorsion](PlaneTorsion.lean) |
| 4.6 | Exactness and saturation of the support map in chosen coordinates | [ExactSupport](ExactSupport.lean) · [SupportedPlane](SupportedPlane.lean) |
| 4.6 | Finiteness, bounded exponent and the additive classification | [FiniteInvariant](FiniteInvariant.lean) · [PlaneClassification](PlaneClassification.lean) |
| 5.1–5.2 | The explicit lattice, its axes and all other line intersections | [PowerProducts](PowerProducts.lean) · [PowerLattice](PowerLattice.lean) · [NoOtherLines](NoOtherLines.lean) · [ActualAxes](ActualAxes.lean) |
| 5.1–5.2 | Algebraic parameters and the orders of the torsion factors | [PowerOrders](PowerOrders.lean) · [AlgebraicParameters](AlgebraicParameters.lean) · [ExplicitFamily](ExplicitFamily.lean) |
| 5.2 | The cyclic coefficient formula with the standard left action | [CyclicCoefficients](CyclicCoefficients.lean) · [ExplicitModule](ExplicitModule.lean) |
| 5.2 | Mixed elementary factors with the left module structure | [MixedFactors](MixedFactors.lean) |
| 5.2 | The horizontal and vertical wedges and their quotient | [AxisWedges](AxisWedges.lean) · [AxisQuotient](AxisQuotient.lean) · [AxisLines](AxisLines.lean) |
| 5.2 | Two-axis wedge expansion, saturation and the elementary divisors of all the blocks | [PairFactors](PairFactors.lean) |
| 5.3 | The dense line as a retract in a plane | [CyclicProjection](CyclicProjection.lean) · [DenseLine](DenseLine.lean) |
| 5.3 | Open lines and planes in compact groups | [OpenCoordinates](OpenCoordinates.lean) · [OpenDimension](OpenDimension.lean) |
| 5.3 | One-variable balancing and regularity after inversion | [OneVariableCharacters](OneVariableCharacters.lean) · [OneVariableBalance](OneVariableBalance.lean) · [LocalizedSuffix](LocalizedSuffix.lean) · [OneVariableRegular](OneVariableRegular.lean) |
| 5.3 | Division and lifting from the residue field in one dimension | [SeriesReduction](SeriesReduction.lean) · [DividedCycles](DividedCycles.lean) · [OneVariableLifting](OneVariableLifting.lean) |
| 5.3 | The one-variable chart, its equations and the direct line proof | [LineCoordinates](LineCoordinates.lean) · [LineEquations](LineEquations.lean) · [LineBalance](LineBalance.lean) · [LineTheorem](LineTheorem.lean) |
| 5.3 | Continuous group maps, finite coordinates and cutting down to an open subgroup | [CompletedMaps](CompletedMaps.lean) |
| 5.3 | Left and right coordinates in completed group rings | [Cosets](Cosets.lean) |
| 5.3 | Functoriality, retractions, products and the ordinary tensor | [BalancedMaps](BalancedMaps.lean) |
| 5.3 | One and two coset indices for the two balancing subgroups | [OpenSubgroups](OpenSubgroups.lean) |
| 5.3 | Collapse of the tensor over a dense subgroup of a finite group | [FiniteTensor](FiniteTensor.lean) |
| 5.3 | Closed graph of integer powers and coordinates for a dense infinite cyclic subgroup | [CyclicCoordinates](CyclicCoordinates.lean) |
| 5.3 | The cyclic tensor as a retract of the tensor for the integral axes | [CyclicTensor](CyclicTensor.lean) |
| 5.3 and 6.1 | Decomposition and transfer from finite coset coordinates | [CosetTensor](CosetTensor.lean) |
| 6.1 | Finite-index transfer and the index multiple | [Transfer](Transfer.lean) |
| 6.1 | Passage through a finite-index subgroup with a bounded loss of order | [Survival](Survival.lean) |
| 6.1 | Exclusion of all cyclic generating sets and the exact two-generator minimum | [MinimumGenerators](MinimumGenerators.lean) |
| 6.1–6.4 | Products of the underlying lattices and transfer to the generated group | [ProductLattice](ProductLattice.lean) |
| 6.1–6.4 | A fixed torsion-free virtually abelian ambient group for every order at a prime | [FixedEnvelope](FixedEnvelope.lean) |
| 6.2 | Orders and cyclotomic periods of the finite action | [CyclotomicPeriod](CyclotomicPeriod.lean) |
| 6.2 | The finite affine p-group and its action | [AffineGroup](AffineGroup.lean) |
| 6.2 | Integral column operations in the cyclotomic construction | [IntegralColumns](IntegralColumns.lean) |
| 6.2 | Isolation of the selected columns | [PureColumns](PureColumns.lean) |
| 6.2–6.3 | Orders, residue permutations, cyclotomic orthogonality and clearing factors | [GeneratorAction](GeneratorAction.lean) |
| 6.2–6.3 | The two generating lifts and the recovered translations | [TwoLifts](TwoLifts.lean) |
| 6.3 | Topology of the ambient semidirect product | [AffineTopology](AffineTopology.lean) |
| 6.3 | Closed congruence restrictions and absence of finite-order elements | [ClosedCongruences](ClosedCongruences.lean) |
| 6.3 | The pro-p property and the open abelian subgroup | [ProEnvelope](ProEnvelope.lean) |
| 6.3–6.4 | The open translation kernel | [TranslationKernel](TranslationKernel.lean) |
| 6.4 | Index bound and lifting countably many independent elements after transfer | [OrderTransfer](OrderTransfer.lean) |
| 6.4 | Index bounds for the recovered translations | [GeneratorIndex](GeneratorIndex.lean) |
| 6.4 | Invariance of the closed ambient group under rescaling | [AmbientChange](AmbientChange.lean) |
| 7 | Counting marked coefficient arrays | [FiniteGridChecks](FiniteGridChecks.lean) |
| 7 | Counting the lattice tests and evaluating the wedge divisors | [FiniteWedgeChecks](FiniteWedgeChecks.lean) |
| 7 | Counting the action tests and proving the scaled output | [FiniteActionChecks](FiniteActionChecks.lean) · [FiniteVectorChecks](FiniteVectorChecks.lean) |
| 7 | Completed group ring, two balancing presentations, question and catalogue formulation | [TorsionSpec](TorsionSpec.lean) |
| 7 | Port of the order-two witness to Lean 4.35.0, including the strengthened parameter choice | [TorsionPlane](TorsionPlane.lean) |
| 7 | Change of scalars in the abelian case, balancing, saturation and transport of independent elements | [TensorBridge](TensorBridge.lean) |
| 7 | Universal property for balanced biadditive maps and the test by multiplication by p | [TensorUniversal](TensorUniversal.lean) |
