# From the article to the Lean proofs

[Paper](../output/pdf/GroupRingTorsion.pdf) · [Proof strategy](proof-outline.md) · [Complete declaration index](lean-index.md) · [Reproduction](reproducibility.md)

The main result for the plane is [`PlaneDiagonal.supported_tensor`](../lean/Solution.lean#L266). Its subgroup is arbitrary subject to finite generation and density. It computes the **additive** torsion of the ordinary tensor over the subgroup ring, with its module structure from the left copy of the completed ring. The isomorphism includes a change of coordinates, specified on both generators of the power series ring.

The files below connect the geometric steps of the proof to this result. Each link in the first column leads to a theorem or construction in the proof library. The [full index](lean-index.md) also includes the supporting algebra and earlier, conditional versions of the comparison.

## Sections 3 and 4

| Formal result | Interpretation in the paper |
| --- | --- |
| [`PlaneDiagonal.integral_supported_homology`](../lean/SupportedHomology.lean#L85) and [`PlaneDiagonal.finite_supported_homology`](../lean/SupportedHomology.lean#L93) | Lemma 3.2 for both coefficient rings. The coordinate basis and the Koszul basis may differ. Two character directions with nonzero determinant suffice, including pairs with nonunit determinant. |
| [`PlaneDiagonal.FullComparison.localized`](../lean/SupportedHomology.lean#L53) | Identifies cycles with the kernel and boundaries with the image of the augmented localized differentials. The comparison is linear over the left series ring. Multiplication on the overlap reads the class after exterior inclusion. |
| [`PlaneDiagonal.FullComparison.total_enlarge_value`](../lean/LocalizedNaturality.lean#L66) and [`PlaneDiagonal.FullComparison.total_reduction_value`](../lean/LocalizedNaturality.lean#L103) | Naturality on representatives for change of support and coefficient reduction. The overlap numerator transforms by the determinant of the change of denominators. |
| [`Support.Low.chart_row`](../lean/LocalizedRow.lean#L49) and [`Support.Low.chart_connect`](../lean/LocalizedRow.lean#L70) | Exactness at the three middle terms of (3.2) and the sign of the connecting map. |
| [`CurveDescent.formal_curve`](../lean/FormalCurve.lean#L132) | Lemma 3.3 for a subgroup presented by a finite p-adic module of rank at most two. The proof controls saturation by degrees and norms and uses separating derivations. |
| [Local line calculation](../lean/LocalLine.lean), [choice of the frame](../lean/AdaptedLines.lean) and [transverse regularity](../lean/TransverseBlock.lean) | Lemma 4.1 and the separation of the line and transverse entries. |
| [`PlaneDiagonal.chart_stalk_restriction`](../lean/LocalizedBoundaryImage.lean#L150) and [representatives](../lean/StalkRepresentatives.lean) | The stalk coordinates in (4.1) agree with restriction, and the representatives giving (4.2) can be chosen one line at a time. |
| [`PlaneDiagonal.integral_chart_image`](../lean/LocalizedBoundaryImage.lean#L95) and [`PlaneDiagonal.finite_chart_image`](../lean/LocalizedBoundaryImage.lean#L100) | The connecting images in Sections 4.4–4.6. Modulo a prime power the formula takes the image of the tensor of the inclusion. |
| [`PlaneDiagonal.line_extension`](../lean/LineExtension.lean#L133) and [`PlaneDiagonal.localized_lifting`](../lean/LocalizedLifting.lean#L76) | Lemma 4.2. The correction at one line gives the lift on the original punctured plane. |
| [`PlaneDiagonal.localized_regular`](../lean/LocalizedLifting.lean#L87) and [`PlaneDiagonal.chart_forget`](../lean/LocalizedBoundaryImage.lean#L106) | Multiplication by each positive integer is injective on the punctured degree-zero homology. The projection from support reads the degree-zero component. |
| [`PlaneDiagonal.plane_theorem`](../lean/PlaneTheorem.lean#L50) and [`PlaneDiagonal.plane_classification`](../lean/PlaneClassification.lean#L68) | Theorem 3.1 and the finite invariant in Section 4.6. The additive group is either torsion-free or has infinite torsion of bounded exponent. |

The exterior degree $n\ge0$ represents total degree $n-2$. There are no chains in total degrees below $-2$. In finite numerator coordinates $\partial w=f^Nv-h^Nu$, so the overlap of the corresponding localized representative is $-w/(fh)^N$. The comparison reads the **actual overlap**. In the older numerator coordinates an overall sign reverses the boundary value and preserves its image. The two ideals $I$ and $J$ can have different radicals over the integral ring. Their radicals agree modulo each positive power of $p$.

## Other results

| Formal result | Interpretation in the paper |
| --- | --- |
| [`PrimeGrid.uniform`](../lean/PrimeFamily.lean#L132) and [`PrimeGrid.family`](../lean/PrimeFamily.lean#L146) | Theorem 1.1. The four parameters can be fixed for each prime. The subgroup changes with the exponent. The direct sum still embeds after reduction. |
| [`FiniteRelations.countable_bad`](../lean/FiniteRelations.lean#L173) and [`UniformAvoidance.universal`](../lean/UniformAvoidance.lean#L102) | Lemma 2.1 by finite witnesses and by filtered colimits. In the latter, the countable exceptional set is chosen before the module. |
| [`PlaneDiagonal.five_generators`](../lean/PlaneTheorem.lean#L122) and [`PowerPlane.explicit_torsion`](../lean/Solution.lean#L346) | Corollary 5.1 and the sharpness example. Rank six is minimal in the plane. |
| [`PowerPlane.integral_grid`](../lean/ExplicitGrid.lean#L61) and [`PowerPlane.mixed_tensor`](../lean/Solution.lean#L333) | Section 5.2. The explicit isomorphism identifies each negative monomial with the indexed torsion class. For mixed exponents each increasing pair contributes the smaller exponent, possibly zero. |
| [`GroupRingTorsionClaim.open_formula`](../lean/Solution.lean#L150), [`GroupRingTorsionClaim.dimension_one`](../lean/Solution.lean#L299) and [`GroupRingTorsionClaim.dimension_two`](../lean/Solution.lean#L306) | Lemma 5.2, Proposition 5.3 and the open-plane consequence. The open subgroup need not be normal. |
| [`GroupRingTorsionClaim.minimum_two`](../lean/Solution.lean#L235) | Theorem 6.1. One torsion-free virtually abelian pro-p group at each prime realizes every positive exponent. The dense subgroup is generated by two elements and is not cyclic. |
| [`GroupRingTorsionClaim.catalogue_iff_original`](../lean/Solution.lean#L84) and [`GroupRingTorsionClaim.original_false`](../lean/Solution.lean#L92) | Section 7. The universal catalogue assertion agrees with the tensor question, also for noncommuting groups. Both are false. |
| [`FiniteChecks.grid_total`](../lean/FiniteGridChecks.lean#L95), [`FiniteChecks.family_total`](../lean/FiniteWedgeChecks.lean#L125), [`FiniteChecks.action_total`](../lean/FiniteActionChecks.lean#L105) and [`FiniteChecks.output_vector`](../lean/FiniteVectorChecks.lean#L86) | The three counts and the identities behind the finite tests. [The programs](../computations/README.md) are rerun separately. Lean makes no claim about the Python interpreter or the code's execution. |

## Independent comparison

The [comparison list](../lean/comparator.json) has 139 entries. These comprise the 75 from v1.2.0, all 50 supplemental proofs and 14 further results. Each number links to an independently compiled statement. The name links to the proof and the last column gives its meaning. Earlier lemmas that accept boundary or lifting data retain those explicit hypotheses. Theorem 3.1 in entry 126 proves the required result for the subgroup itself.

The remaining 2,531 named theorems and lemmas, including the all-degree comparison in Lemma 3.2, belong to the [axiom audit and kernel replay](../verification/README.md). A separate comparison obligation is present exactly when the full index has a statement link. Definitions and constructions are linked from the files in the guide.

### Catalogue problem and binary construction

| Statement | Proof | Result |
| --- | --- | --- |
| [1](../lean/Challenge.lean#L120) | [`GroupRingTorsionClaim.counterexample`](../lean/Solution.lean#L13) | Section 7. Negation of the catalogue assertion, by the pro-2 plane. |
| [2](../lean/Challenge.lean#L124) | [`GroupRingTorsionClaim.balance_span`](../lean/Solution.lean#L24) | Section 7. The subgroup and its ordinary group ring generate the same balancing submodule. |
| [3](../lean/Challenge.lean#L128) | [`GroupRingTorsionClaim.torsion_criterion`](../lean/Solution.lean#L36) | Section 7. Saturation by positive integers is equivalent to additive torsion-freeness of the quotient. |
| [4](../lean/Challenge.lean#L133) | [`GroupRingTorsionClaim.comparison`](../lean/Solution.lean#L51) | Section 7. For commutative groups the comparison to the tensor over the subgroup ring is onto with the required kernel. |
| [5](../lean/Challenge.lean#L137) | [`GroupRingTorsionClaim.binary_family`](../lean/Solution.lean#L61) | Sections 2 and 7. Rank-six binary family, independent even modulo two. |
| [6](../lean/Challenge.lean#L140) | [`GroupRingTorsionClaim.direct_sum`](../lean/Solution.lean#L75) | Theorem 1.1 for p = 2 and e = 1. Embedding of the countable direct sum remaining injective modulo two. |
| [7](../lean/Challenge.lean#L148) | [`GroupRingTorsionClaim.catalogue_iff_original`](../lean/Solution.lean#L84) | Sections 1 and 7. Equivalence of the two universal positive assertions without assuming commutativity. |
| [8](../lean/Challenge.lean#L149) | [`GroupRingTorsionClaim.original_false`](../lean/Solution.lean#L92) | MathOverflow 300445. Negation in the presentation with the universal property over the subgroup ring. |
| [9](../lean/Challenge.lean#L150) | [`GroupRingTorsionClaim.actual_torsion`](../lean/Solution.lean#L97) | MathOverflow 300445. Rank-six counterexample in the tensor over the commutative subgroup ring. |
| [10](../lean/Challenge.lean#L113) | [`TensorBalance.ring_presentation`](../lean/TensorUniversal.lean#L87) | Section 7. Universal property for additive maps in two arguments balanced by every element of the group ring. |
| [11](../lean/Challenge.lean#L114) | [`TensorBalance.relation_space`](../lean/TensorUniversal.lean#L93) | Section 7. The defining submodule of that presentation equals the span used by the catalogue. |
| [12](../lean/Challenge.lean#L116) | [`TensorBalance.prime_test`](../lean/TensorUniversal.lean#L99) | Section 1. For modules over the p-adic integers it suffices to test multiplication by p. |
| [13](../lean/Challenge.lean#L232) | [`IntegralGrid.binomial_remainder`](../lean/IntegralGrid.lean#L20) | Section 2.2. Remainder after removing the constant and linear terms of a binomial power. |
| [14](../lean/Challenge.lean#L233) | [`IntegralGrid.entry_identities`](../lean/IntegralGrid.lean#L32) | Section 2.2. The three identities for one entry given q Bᵢ = v Cᵢ. |
| [15](../lean/Challenge.lean#L241) | [`IntegralGrid.annihilation`](../lean/IntegralGrid.lean#L47) | Section 2.2. Annihilation by both coordinate powers and by m under the two additional relations. |
| [16](../lean/Challenge.lean#L247) | [`IntegralGrid.direct_sum`](../lean/IntegralGrid.lean#L62) | Section 2.2. Direct sum and independence modulo any m greater than one under the power and corner hypotheses. |

### All prime powers and countable avoidance

| Statement | Proof | Result |
| --- | --- | --- |
| [17](../lean/Challenge.lean#L254) | [`PrimeGrid.lift_independent`](../lean/PrimeFamily.lean#L20) | Section 2.2. In a quotient detected in characteristic m, independent corner tests for all nonzero residues give an embedding surviving reduction modulo m. |
| [18](../lean/Challenge.lean#L288) | [`PrimeGrid.pro_prime`](../lean/PrimeAxes.lean#L152) | Section 2.1. Every open normal quotient of the p-adic plane is a p-group. |
| [19](../lean/Challenge.lean#L289) | [`PrimeGrid.jets_hor`](../lean/PrimeAxes.lean#L406) | Section 2.2. Integral jets exist at every horizontal exponent and depth. |
| [20](../lean/Challenge.lean#L290) | [`PrimeGrid.jets_ver`](../lean/PrimeAxes.lean#L408) | Section 2.2. Integral jets exist at every vertical exponent and depth. |
| [21](../lean/Challenge.lean#L298) | [`PrimeGrid.gamma_fg`](../lean/PrimeGroup.lean#L27) | Section 2.2. The abstract subgroup generated by the displayed six elements is finitely generated. |
| [22](../lean/Challenge.lean#L299) | [`PrimeGrid.gamma_dense`](../lean/PrimeGroup.lean#L31) | Section 2.2. The two integral axes give density for every choice of parameters. |
| [23](../lean/Challenge.lean#L300) | [`PrimeGrid.gamma_rank`](../lean/PrimeGroup.lean#L96) | Section 2.2. Nonzero scaling and the stated integral independence conditions give free rank six. |
| [24](../lean/Challenge.lean#L314) | [`PrimeGrid.series_sep`](../lean/PrimeSeparation.lean#L100) | Sections 2.3 and 2.4. Distinct axis characters with the given power law, generator and divisibility separate after inverting that coordinate over Z/p^e. |
| [25](../lean/Challenge.lean#L327) | [`PrimeGrid.uniform`](../lean/PrimeFamily.lean#L132) | Theorem 1.1 and Section 6.1. For each p, one quadruple works for all positive e, with the two horizontal generators scaled by p^e. |
| [26](../lean/Challenge.lean#L334) | [`PrimeGrid.family`](../lean/PrimeFamily.lean#L146) | Theorem 1.1. For every prime p and positive e, the actual algebraic tensor over the subgroup ring contains a countable direct sum of cyclic groups of order p^e, independent modulo p^e. |
| [27](../lean/Challenge.lean#L346) | [`FiniteRelations.finite_witness`](../lean/FiniteRelations.lean#L83) | Section 2.4. Every equality of finite tensor sums persists under all right substitutions preserving some finite set of linear relations. |
| [28](../lean/Challenge.lean#L351) | [`FiniteRelations.countable_bad`](../lean/FiniteRelations.lean#L173) | Lemma 2.1. Over a countable base, only countably many separated parameters can be zero divisors in the tensor square of a Noetherian algebra. |

### Support and line deductions with their original hypotheses

| Statement | Proof | Result |
| --- | --- | --- |
| [29](../lean/Challenge.lean#L357) | [`PlaneSupport.direct_torsion`](../lean/PlaneSupport.lean#L34) | Section 4.6. Additive torsion commutes with arbitrary direct sums of copies of a group. |
| [30](../lean/Challenge.lean#L361) | [`PlaneSupport.lift_cycles`](../lean/PlaneSupport.lean#L89) | Sections 4.5 and 4.6. Lifting cycles modulo p makes multiplication by p injective in degree zero under the stated exactness and regularity hypotheses. |
| [31](../lean/Challenge.lean#L364) | [`PlaneSupport.no_torsion`](../lean/PlaneSupport.lean#L103) | Section 4.6. A p-adic module with injective multiplication by p has no additive torsion. |
| [32](../lean/Challenge.lean#L367) | [`PlaneSupport.separated`](../lean/PlaneSupport.lean#L122) | Section 4.6. In a finite p-adic module the intersection of all p-power multiples vanishes. |
| [33](../lean/Challenge.lean#L368) | [`PlaneSupport.recover`](../lean/PlaneSupport.lean#L137) | Section 4.6. Given integral annihilation, boundary containment at every precision, exactness and p-regularity, recover the direct sum of the coefficient quotient's torsion. |
| [34](../lean/Challenge.lean#L383) | [`PlaneLines.small`](../lean/ExteriorLines.lean#L22) | Section 3.1. A summand of rank at most one has zero exterior-square image. |
| [35](../lean/Challenge.lean#L385) | [`PlaneLines.line_saturated`](../lean/ExteriorLines.lean#L33) | Section 5.1. A retraction on the underlying module splits the exterior-square image, which is saturated. |
| [36](../lean/Challenge.lean#L388) | [`PlaneLines.rank_five_quotient`](../lean/ExteriorLines.lean#L78) | Corollary 5.1, algebraic step. For disjoint rational spans in dimension at most five and the indicated split submodules, the exterior quotient has no additive torsion. |
| [37](../lean/Challenge.lean#L417) | [`PlaneLines.formula`](../lean/PlaneRecovery.lean#L40) | Theorem 3.1, conditional additive comparison. The explicit boundary, exactness and cycle-lifting data imply the torsion formula as an additive group. |
| [38](../lean/Challenge.lean#L419) | [`PlaneLines.threshold`](../lean/PlaneRecovery.lean#L45) | Corollary 5.1, conditional lower bound. With the same data and line rank and splitting hypotheses, nonzero torsion forces dimension at least six. |

### Elementary factors and local algebra

| Statement | Proof | Result |
| --- | --- | --- |
| [39](../lean/Challenge.lean#L433) | [`PairFactors.factor`](../lean/PairFactors.lean#L25) | Section 5.2. Each two-axis row factors by p to the smaller exponent. |
| [40](../lean/Challenge.lean#L454) | [`PairFactors.normal`](../lean/PairFactors.lean#L53) | Section 5.2. After dividing the rows by their common factors the block map has the displayed normal form. |
| [41](../lean/Challenge.lean#L456) | [`PairFactors.saturation`](../lean/PairFactors.lean#L90) | Section 5.2. A nonzero integer multiple in the relation image forces membership in the primitive image. |
| [42](../lean/Challenge.lean#L458) | [`PairFactors.elementary_divisors`](../lean/PairFactors.lean#L101) | Section 5.2. For any finite family of the displayed three-coordinate blocks, the torsion factors have orders p to the pairwise minimum exponents, including exponent zero. |
| [43](../lean/Challenge.lean#L462) | [`PairFactors.wedge_row`](../lean/PairFactors.lean#L141) | Section 5.2. The vertical wedge minus the horizontal wedge has exactly the three stated coefficients. |
| [44](../lean/Challenge.lean#L466) | [`LocalSteps.descend`](../lean/LocalSteps.lean#L20) | Lemma 3.3, descent step. A finite linear system with no nonzero solution over an intersection of descending subfields already has none over some member. |
| [45](../lean/Challenge.lean#L472) | [`LocalSteps.patch`](../lean/LocalSteps.lean#L77) | Lemma 4.2, diagram argument. A lift extends after an m-fold correction under the stated naturality, boundary and exactness hypotheses. |
| [46](../lean/Challenge.lean#L477) | [`LocalSteps.divide_cycle`](../lean/LocalSteps.lean#L97) | Proposition 5.3, lifting step. Division of a boundary gives an integral cycle lifting a class under the two regularity hypotheses. |
| [47](../lean/Challenge.lean#L482) | [`LocalSteps.regular_pair`](../lean/LocalSteps.lean#L110) | Section 3.2. A regular pair gives exactness of the two-element Koszul complex in positive degrees. |
| [48](../lean/Challenge.lean#L484) | [`LocalSteps.clear`](../lean/LocalSteps.lean#L121) | Section 4. An equality after inverting a single element is witnessed by a finite power. |

### Cosets, transfer and the finite action

| Statement | Proof | Result |
| --- | --- | --- |
| [49](../lean/Challenge.lean#L517) | [`CosetTensor.decompose`](../lean/CosetTensor.lean#L95) | Lemma 5.2, algebraic step. Given the coset expansion and matrix data, the balanced quotient is additively equivalent to the corresponding finite product. |
| [50](../lean/Challenge.lean#L519) | [`CosetTensor.transfer`](../lean/CosetTensor.lean#L154) | Section 6.1. With dual coset matrices the transfer sum descends and its projection is multiplication by the number of representatives. |
| [51](../lean/Challenge.lean#L539) | [`OrderTransfer.finite_layers`](../lean/OrderTransfer.lean#L30) | Section 6.4. Finiteness of the first torsion layer forces all bounded layers of that image to be finite. |
| [52](../lean/Challenge.lean#L542) | [`OrderTransfer.detect_infinite`](../lean/OrderTransfer.lean#L53) | Section 6.4. A bounded family with distinct scaled values in a finite product gives an infinite torsion layer in one copy. |
| [53](../lean/Challenge.lean#L544) | [`OrderTransfer.lift_layer`](../lean/OrderTransfer.lean#L95) | Section 6.4. An infinite p-torsion layer in the image of p^(a-1) yields a countable independent family of order p^a for positive a. |
| [54](../lean/Challenge.lean#L546) | [`OrderTransfer.survive`](../lean/OrderTransfer.lean#L145) | Section 6.4. An initial embedding of order p^(a+C) and transfer to a finite product with index dividing p^C give an embedding of order p^a in one factor. |
| [55](../lean/Challenge.lean#L550) | [`OrderTransfer.index_bound`](../lean/OrderTransfer.lean#L174) | Section 6.4. The given surjection from the finite rank-six product implies the index divides p^(6d(b+2)). |
| [56](../lean/Challenge.lean#L557) | [`GeneratorAction.order`](../lean/GeneratorAction.lean#L27) | Section 6.2. The power of the prescribed unit is one modulo p^(c+b) precisely at multiples of p^b, with c equal to two at the prime two and one otherwise. |
| [57](../lean/Challenge.lean#L558) | [`GeneratorAction.residues`](../lean/GeneratorAction.lean#L92) | Section 6.2. The powers enumerate the residues congruent to one modulo p^c exactly once. |
| [58](../lean/Challenge.lean#L561) | [`GeneratorAction.orthogonal`](../lean/GeneratorAction.lean#L115) | Section 6.2. The root-of-unity sum separates all coordinate indices below p^b. |
| [59](../lean/Challenge.lean#L565) | [`GeneratorAction.clear_factor`](../lean/GeneratorAction.lean#L155) | Section 6.3. A geometric sum clears a cyclotomic factor integrally when the indicated power is a primitive p-th root. |
| [60](../lean/Challenge.lean#L567) | [`GeneratorAction.recover_word`](../lean/GeneratorAction.lean#L165) | Section 6.3. The two polynomial operators recover p squared times the input from the signed scalar commutator. |

### Ordinary tensor, open subgroups and the exact generator minimum

| Statement | Proof | Result |
| --- | --- | --- |
| [61](../lean/Challenge.lean#L155) | [`GroupRingTorsionClaim.arbitrary_order`](../lean/Solution.lean#L110) | Theorem 1.1. For every prime and every positive exponent, the pro-p plane has a dense rank-six free abelian subgroup giving a direct sum of the prescribed order indexed by the natural numbers, still independent after reduction. |
| [62](../lean/Challenge.lean#L164) | [`GroupRingTorsionClaim.countable_avoidance`](../lean/Solution.lean#L122) | Lemma 2.1. Over a countable commutative base, a Noetherian commutative algebra and a family with pairwise unit differences have only countably many exceptional tensor differences. |
| [63](../lean/Challenge.lean#L175) | [`GroupRingTorsionClaim.product_summand`](../lean/Solution.lean#L142) | Section 5.3. The first factor is a direct summand of the tensor for a product of groups and subgroups. |
| [64](../lean/Challenge.lean#L179) | [`GroupRingTorsionClaim.open_formula`](../lean/Solution.lean#L150) | Lemma 5.2. For a dense balancing subgroup the decomposition has a single coset index. |
| [65](../lean/Challenge.lean#L182) | [`GroupRingTorsionClaim.inside_formula`](../lean/Solution.lean#L157) | Lemma 5.2. For a balancing subgroup contained in the open subgroup both coset indices occur. |
| [66](../lean/Challenge.lean#L185) | [`GroupRingTorsionClaim.finite_torsion_free`](../lean/Solution.lean#L164) | Proposition 5.3. The finite-group case over a coefficient ring with torsion-free additive group. |
| [67](../lean/Challenge.lean#L188) | [`GroupRingTorsionClaim.survive_subgroup`](../lean/Solution.lean#L170) | Section 6.1. If the subgroup index divides p^C, independent copies of order p^(a+C) give copies of order p^a after passage to the subgroup in its closure. |
| [68](../lean/Challenge.lean#L193) | [`GroupRingTorsionClaim.plane_power_series`](../lean/Solution.lean#L182) | Section 2.1. Isomorphism of the completed plane ring with two-variable integral power series, with both axis identities and coefficientwise continuity. |
| [69](../lean/Challenge.lean#L201) | [`GroupRingTorsionClaim.flat_series`](../lean/Solution.lean#L193) | Section 2.1. Power series over a Noetherian ring are flat over the polynomial ring in a finite set of variables. |
| [70](../lean/Challenge.lean#L203) | [`GroupRingTorsionClaim.flat_polynomial_tensor`](../lean/Solution.lean#L197) | Section 2.1. Flatness over the series ring for the tensor balanced over polynomials. |
| [71](../lean/Challenge.lean#L205) | [`GroupRingTorsionClaim.polynomial_tensor_torsion_free`](../lean/Solution.lean#L201) | Sections 2.1 and 5.3. Torsion-freeness of the polynomial tensor over a Noetherian base with torsion-free additive group. |
| [72](../lean/Challenge.lean#L208) | [`GroupRingTorsionClaim.fixed_two`](../lean/Solution.lean#L208) | Theorem 6.1. For each prime a single torsion-free virtually abelian pro-p group supports a two-generated dense subgroup for each prescribed order. |
| [73](../lean/Challenge.lean#L214) | [`GroupRingTorsionClaim.generator_coordinates`](../lean/Solution.lean#L218) | Section 5.3. An infinite-order dense generator gives a topological group isomorphism taking it to the additive unit coordinate in the p-adic integers. |
| [74](../lean/Challenge.lean#L219) | [`GroupRingTorsionClaim.one_generator`](../lean/Solution.lean#L227) | Section 5.3. For every pro-p group and every dense cyclic subgroup, the balanced tensor has no additive torsion. |
| [75](../lean/Challenge.lean#L223) | [`GroupRingTorsionClaim.minimum_two`](../lean/Solution.lean#L235) | Theorem 6.1. In one fixed ambient group at each prime, every positive exponent has an example whose dense subgroup is generated by two elements and cannot be generated by one. |

### Supplement · Line lattices

| Statement | Proof | Result |
| --- | --- | --- |
| [76](../lean/Challenge.lean#L576) | [`IntegralLines.split_kernel`](../lean/IntegralLines.lean#L19) | Sections 3.1 and 5.1. Over a principal ideal domain the kernel of a linear map from a finite module to a torsion-free module splits. |
| [77](../lean/Challenge.lean#L597) | [`IntegralLines.split_W`](../lean/IntegralLines.lean#L43) | Sections 3.1 and 5.1. The intersection defining W on each line has a retraction from V. |
| [78](../lean/Challenge.lean#L599) | [`IntegralLines.line_disjoint`](../lean/IntegralLines.lean#L66) | Sections 3.1 and 5.1. Under an injective lattice map, the preimages of distinct lines are disjoint submodules. |
| [79](../lean/Challenge.lean#L601) | [`IntegralLines.pair_bound`](../lean/IntegralLines.lean#L87) | Sections 3.1 and 5.1. The ranks of two distinct line preimages sum to at most the rank of the lattice. |
| [80](../lean/Challenge.lean#L603) | [`IntegralLines.rank_cost`](../lean/IntegralLines.lean#L103) | Sections 3.1 and 5.1. If W has rank at least two then the subgroup on that line has rank at least three. |
| [81](../lean/Challenge.lean#L604) | [`IntegralLines.unique_large`](../lean/IntegralLines.lean#L144) | Sections 3.1 and 5.1. In lattice rank at most five, at most one line can supply a nonzero exterior square. |
| [82](../lean/Challenge.lean#L609) | [`IntegralLines.one_large`](../lean/IntegralExterior.lean#L30) | Sections 3.1 and 5.1. For split summands with at most one of rank at least two, the sum of the exterior images is p-saturated. |
| [83](../lean/Challenge.lean#L614) | [`IntegralLines.free_quotient`](../lean/IntegralExterior.lean#L55) | Sections 3.1 and 5.1. Under the same splitting and rank hypotheses the exterior quotient has zero additive torsion. |
| [84](../lean/Challenge.lean#L617) | [`IntegralLines.torsion_vanish`](../lean/IntegralExterior.lean#L70) | Sections 3.1 and 5.1. Given PlaneLines.Data, vanishing of torsion in the exterior quotient gives vanishing in the target. |
| [85](../lean/Challenge.lean#L623) | [`IntegralLines.rank_five_exterior`](../lean/IntegralExterior.lean#L88) | Sections 3.1 and 5.1. For any embedded lattice of rank at most five, the exterior quotient has zero additive torsion. |
| [86](../lean/Challenge.lean#L625) | [`IntegralLines.rank_five_with_data`](../lean/IntegralExterior.lean#L97) | Sections 3.1 and 5.1. With PlaneLines.Data the preceding rank bound implies that the target has zero additive torsion. |

### Supplement · Axis wedges and quotient

| Statement | Proof | Result |
| --- | --- | --- |
| [87](../lean/Challenge.lean#L645) | [`AxisWedges.minor_wedge`](../lean/AxisWedges.lean#L33) | Section 5.2. A pair of linear functionals evaluates a decomposable wedge by its two-by-two determinant. |
| [88](../lean/Challenge.lean#L660) | [`AxisWedges.normalize`](../lean/AxisWedges.lean#L52) | Section 5.2. Subtracting the horizontal relation from the vertical one gives the primitive column times the pairwise power of p. |
| [89](../lean/Challenge.lean#L665) | [`AxisWedges.sep`](../lean/AxisWedges.lean#L64) | Section 5.2. Two increasing index pairs cannot be reversals of one another. |
| [90](../lean/Challenge.lean#L666) | [`AxisWedges.first_hor`](../lean/AxisWedges.lean#L72) | Section 5.2. The horizontal minor reads its horizontal generator and kills all other horizontal generators. |
| [91](../lean/Challenge.lean#L667) | [`AxisWedges.first_prim`](../lean/AxisWedges.lean#L78) | Section 5.2. The horizontal minor vanishes on every primitive generator. |
| [92](../lean/Challenge.lean#L668) | [`AxisWedges.mixed_hor`](../lean/AxisWedges.lean#L81) | Section 5.2. The chosen mixed minor vanishes on every horizontal generator. |
| [93](../lean/Challenge.lean#L669) | [`AxisWedges.mixed_prim`](../lean/AxisWedges.lean#L85) | Section 5.2. The mixed minor reads its primitive generator and kills the other primitive generators. |
| [94](../lean/Challenge.lean#L677) | [`AxisWedges.h_read`](../lean/AxisQuotient.lean#L29) | Section 5.2. The horizontal coordinate map recovers the entire horizontal input. |
| [95](../lean/Challenge.lean#L678) | [`AxisWedges.h_zero`](../lean/AxisQuotient.lean#L33) | Section 5.2. The horizontal coordinate map vanishes on the primitive lift. |
| [96](../lean/Challenge.lean#L679) | [`AxisWedges.v_read`](../lean/AxisQuotient.lean#L37) | Section 5.2. The mixed coordinate map recovers the entire primitive input. |
| [97](../lean/Challenge.lean#L680) | [`AxisWedges.v_zero`](../lean/AxisQuotient.lean#L41) | Section 5.2. The mixed coordinate map vanishes on horizontal inputs. |
| [98](../lean/Challenge.lean#L681) | [`AxisWedges.difference`](../lean/AxisQuotient.lean#L45) | Section 5.2. For a full column family the vertical map minus the horizontal map is the primitive lift of the scaled coordinates. |
| [99](../lean/Challenge.lean#L683) | [`AxisWedges.span_iff`](../lean/AxisQuotient.lean#L52) | Section 5.2. The relation span consists of horizontal inputs plus primitive lifts of scaled coordinates. |
| [100](../lean/Challenge.lean#L687) | [`AxisWedges.in_rel`](../lean/AxisQuotient.lean#L71) | Section 5.2. A primitive lift is a relation exactly when every reduced coordinate vanishes. |
| [101](../lean/Challenge.lean#L688) | [`AxisWedges.project`](../lean/AxisQuotient.lean#L89) | Section 5.2. Every element with some positive multiple in the relation span is recovered by the two coordinate projections. |
| [102](../lean/Challenge.lean#L690) | [`AxisWedges.elementary`](../lean/AxisQuotient.lean#L100) | Section 5.2. The additive torsion of the relation quotient has one cyclic factor for each increasing pair, with the smaller exponent. |
| [103](../lean/Challenge.lean#L693) | [`AxisWedges.line_eq`](../lean/AxisLines.lean#L23) | Section 5.2. The exterior image of a span is generated by its pairwise wedges. |
| [104](../lean/Challenge.lean#L698) | [`AxisWedges.rel_eq`](../lean/AxisLines.lean#L54) | Section 5.2. The two axis images generate precisely the relation span. |
| [105](../lean/Challenge.lean#L700) | [`AxisWedges.boundaries_eq`](../lean/AxisLines.lean#L63) | Section 5.2. Other submodules of rank at most one add no further relations to the two specified axes. |
| [106](../lean/Challenge.lean#L702) | [`AxisWedges.axes_torsion`](../lean/AxisLines.lean#L78) | Section 5.2. The exterior quotient by both axis images has the stated cyclic factors. |
| [107](../lean/Challenge.lean#L706) | [`AxisWedges.formula_with_data`](../lean/AxisLines.lean#L89) | Section 5.2. With the stated axes, the other rank bounds and PlaneLines.Data, the target torsion is a countable direct sum of these factors. |

### Supplement · Descending fields and logarithmic derivatives

| Statement | Proof | Result |
| --- | --- | --- |
| [108](../lean/Challenge.lean#L720) | [`CurveFields.mem`](../lean/CurveFields.lean#L26) | Section 3.4. Membership in the mth Frobenius image is equivalent to having a p^m-th root in the Laurent field. |
| [109](../lean/Challenge.lean#L721) | [`CurveFields.order_eq`](../lean/CurveFields.lean#L29) | Section 3.4. A Laurent series in all Frobenius images has order zero, with the convention for the zero series in Lean. |
| [110](../lean/Challenge.lean#L722) | [`CurveFields.decreasing`](../lean/CurveFields.lean#L36) | Section 3.4. The Frobenius images decrease with the index. |
| [111](../lean/Challenge.lean#L724) | [`CurveFields.constant_mem`](../lean/CurveFields.lean#L44) | Section 3.4. Every coefficient-field constant belongs to every stage. |
| [112](../lean/Challenge.lean#L725) | [`CurveFields.intersection`](../lean/CurveFields.lean#L49) | Section 3.4. A series in all stages is exactly a constant series. |
| [113](../lean/Challenge.lean#L732) | [`CurveFields.antitone`](../lean/CurveFields.lean#L65) | Section 3.4. Intersecting with the given subfield preserves the descending order of the stages. |
| [114](../lean/Challenge.lean#L733) | [`CurveFields.common`](../lean/CurveFields.lean#L69) | Section 3.4. The common intersection inside that subfield is its field of constants. |
| [115](../lean/Challenge.lean#L735) | [`CurveFields.proper_power`](../lean/CurveFields.lean#L81) | Section 3.4. A non-pth-power produces at every positive level a p-power in the stage with no pth root there. |
| [116](../lean/Challenge.lean#L738) | [`CurveFields.independent_at`](../lean/CurveFields.lean#L98) | Section 3.4. A finite family independent over the constants is independent over some stage. |
| [117](../lean/Challenge.lean#L741) | [`CurveFields.dimension`](../lean/CurveFields.lean#L114) | Section 3.4. Common vectors independent over the constants occupy at most d minus one dimensions under the stated nontrivial-kernel hypotheses. |
| [118](../lean/Challenge.lean#L750) | [`CurveForms.extend`](../lean/CurveForms.lean#L22) | Section 3.4. Stability of relations under extracting Frobenius roots extends linear independence from the prime field to the constant field. |
| [119](../lean/Challenge.lean#L753) | [`CurveForms.log_independent`](../lean/CurveForms.lean#L64) | Section 3.4. The logarithmic identity on a separating family of coordinates gives independence over the constant field. |
| [120](../lean/Challenge.lean#L761) | [`LogCoordinates.derive_coefficients`](../lean/LogCoordinates.lean#L20) | Section 3.4. Differentiating polynomial coefficients commutes with evaluation on natural numbers. |
| [121](../lean/Challenge.lean#L763) | [`LogCoordinates.unit_power`](../lean/LogCoordinates.lean#L37) | Section 3.4. The derivative of a nonzero element to a natural power is that power times the exponent and the logarithmic derivative. |
| [122](../lean/Challenge.lean#L764) | [`LogCoordinates.interpolate`](../lean/LogCoordinates.lean#L47) | Section 3.4. Iterated derivatives of powers are described by a polynomial in the exponent with specified extreme coefficients. |
| [123](../lean/Challenge.lean#L768) | [`LogCoordinates.linear_term`](../lean/LogCoordinates.lean#L81) | Section 3.4. For a polynomial of degree at most p vanishing on the prime field the linear and degree-p coefficients sum to zero. |
| [124](../lean/Challenge.lean#L770) | [`LogCoordinates.log_identity`](../lean/LogCoordinates.lean#L113) | Section 3.4. A derivation with vanishing pth iterate satisfies the logarithmic derivative identity. |
| [125](../lean/Challenge.lean#L774) | [`LogCoordinates.extend_log_forms`](../lean/LogCoordinates.lean#L129) | Section 3.4. Separating logarithmic coordinates of p-nilpotent derivations extend independence to the constants. |

### General plane, curves and explicit examples

| Statement | Proof | Result |
| --- | --- | --- |
| [126](../lean/Challenge.lean#L879) | [`PlaneDiagonal.supported_tensor`](../lean/Solution.lean#L266) | Theorem 3.1 and Section 4.6. Every finitely generated dense plane subgroup has the stated left-module formula with its coordinate change, prescribed left action, exact support kernel and saturated image. |
| [127](../lean/Challenge.lean#L886) | [`PlaneDiagonal.plane_classification`](../lean/PlaneClassification.lean#L68) | Section 4.6. The plane torsion is a direct sum indexed by pairs of natural numbers of one finite p-group. It has bounded exponent and is either zero or infinite. |
| [128](../lean/Challenge.lean#L890) | [`PlaneDiagonal.rank_five`](../lean/PlaneTheorem.lean#L99) | Corollary 5.1. For a finitely generated dense plane subgroup of rank at most five the algebraic tensor has zero additive torsion. |
| [129](../lean/Challenge.lean#L892) | [`PlaneDiagonal.five_generators`](../lean/PlaneTheorem.lean#L122) | Corollary 5.1. A dense subgroup of the plane generated by at most five elements has torsion-free tensor. |
| [130](../lean/Challenge.lean#L903) | [`GroupRingTorsionClaim.dimension_one`](../lean/Solution.lean#L299) | Proposition 5.3. A finite ambient group or a compact group with an open p-adic line gives a torsion-free tensor for every finitely generated dense subgroup. |
| [131](../lean/Challenge.lean#L906) | [`GroupRingTorsionClaim.dimension_two`](../lean/Solution.lean#L306) | Section 5.3. An open p-adic plane gives one copy of the plane torsion formula for the subgroup intersection per coset. |
| [132](../lean/Challenge.lean#L917) | [`UniformAvoidance.universal`](../lean/UniformAvoidance.lean#L102) | Lemma 2.1. Over a countable base and a Noetherian algebra one countable exceptional set ensures regularity on the tensor with every module for elements with pairwise unit differences. |
| [133](../lean/Challenge.lean#L925) | [`CurveDescent.formal_curve`](../lean/FormalCurve.lean#L132) | Lemma 3.3. For a finitely generated p-adic module of rank at most two embedded in the multiplicative Laurent field over a finite field, n integrally independent elements generate a field of transcendence degree at least n minus one. |
| [134](../lean/Challenge.lean#L939) | [`PowerPlane.degree_example`](../lean/AlgebraicParameters.lean#L87) | Section 5.1. A p-adic root of an integer exists with prime degree at least the required square and with independent initial powers. |
| [135](../lean/Challenge.lean#L943) | [`PowerPlane.binary_nine`](../lean/AlgebraicParameters.lean#L105) | Section 5.1. A 2-adic ninth root of three has its first nine powers independent starting at exponent zero. |
| [136](../lean/Challenge.lean#L968) | [`PowerPlane.all_exponents`](../lean/PowerOrders.lean#L71) | Section 5.2. Under the independence of the required powers, the explicit subgroup is dense and free of rank 2+2n and its tensor has the prescribed additive torsion. |
| [137](../lean/Challenge.lean#L971) | [`PowerPlane.integral_factors`](../lean/MixedFactors.lean#L79) | Section 5.2. Under power independence, the finite invariant has the p-adic linear decomposition with pairwise minimum exponents. |
| [138](../lean/Challenge.lean#L973) | [`PowerPlane.mixed_tensor`](../lean/Solution.lean#L333) | Section 5.2. Under power independence, the tensor torsion is the left-module product of the principal-parts quotients by the pairwise powers, including zero exponents. |
| [139](../lean/Challenge.lean#L979) | [`PowerPlane.explicit_torsion`](../lean/Solution.lean#L346) | Theorems 1.1 and 3.1, Section 5.2. For each prime one algebraic parameter works for every positive exponent. The explicit rank-six subgroup gives the full stated torsion and its injection after reduction. |
