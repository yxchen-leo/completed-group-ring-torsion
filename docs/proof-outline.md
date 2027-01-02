# Proof outline

[Article](../output/pdf/GroupRingTorsion.pdf) · [Theorem map](theorem-map.md) · [All Lean declarations](lean-index.md)

## 1. A single coefficient detects a countable family

Write $D=\mathbb Z_p$, $m=p^e$ with $e>0$ and $A=D[[x,y]]$. The two coordinate generators first impose polynomial balancing. An axis difference is divisible in $A\otimes_{D[x,y]}A$ by arbitrarily high powers of the corresponding variable. The four remaining balancing equations give a family $T_{jk}$ killed by $m$ and satisfying

$$
 xT_{j+1,k}=yT_{j,k+1}=T_{jk},\qquad xT_{1,k}=yT_{j,1}=0 .
$$

In any putative finite relation modulo $m$, multiplication by $x^{j-1}y^{k-1}$ isolates the coefficient at a maximal occupied position $(j,k)$. The [corner argument](../lean/PrimeCorner.lean) tests every nonzero scalar, including nonunits, against $T_{11}$. Thus the family embeds even after reduction.

The required choices avoid countably many exceptional parameters. One proof uses [finite witnesses for equalities of tensors](../lean/FiniteRelations.lean#L83). Another passes from finite presentations to arbitrary modules by [filtered colimits](../lean/TensorLimits.lean) and [finite subsets of the relations](../lean/FiniteRowLimits.lean). The [uniform choice](../lean/PrimeFamily.lean#L132) fixes the four parameters for each prime. The subgroup varies with $m$. This proves Theorem 1.1 independently of the classification.

## 2. The comparison in every degree

Now let $\Gamma$ be any finitely generated dense subgroup of the plane. Extend $\Gamma$ to $L=D\otimes_{\mathbb Z}\Gamma$ and put $V=\ker(L\to D^2)$. Density gives a [choice of axes](../lean/DenseAxes.lean). Use the full Koszul complex of the balancing equations over $S\otimes_R S$, where $S=R[[x,y]]$ and $R=D$ or $D/p^aD$. Its zeroth homology is the tensor in the question over these coefficients.

For a pair of independent directions write $f,h$ for their characters minus one. In total degree $n-2$ the [integral comparison](../lean/SupportedHomology.lean#L85) and [comparison modulo a prime power](../lean/SupportedHomology.lean#L93) identify the supported group with

$$
 \big(S_{fh}/(S_f+S_h)\big)\otimes_D\bigwedge\nolimits_D^n V.
$$

The [thickened diagonal](../lean/ThickKernel.lean) removes the two coordinate differences at each finite level. [Logarithmic derivatives](../lean/LogarithmicJet.lean) identify the surviving generators in the kernel of evaluation. Exterior products give all degrees. The resulting map on the localized complex is specified by multiplication on the overlap. [Changing the Koszul basis](../lean/AllPresentations.lean) leaves this description valid.

For finite numerators with $\partial w=f^Nv-h^Nu$, the localized tuple is $(t,u/f^N,v/h^N,-w/(fh)^N)$. This sign is essential for identifying individual classes. The [connecting map](../lean/LocalizedRow.lean#L70) sends a punctured cycle $(u,v,w)$ to $(0,u,v,-w)$. The [change of support](../lean/EnlargeFractions.lean) multiplies the numerator by the determinant of the matrix relating the two denominator pairs. The [two comparison squares](../lean/LocalizedNaturality.lean) track this map and reduction of coefficients.

## 3. Which relations survive on the punctured plane?

The [transcendence-degree estimate](../lean/FormalCurve.lean#L132) bounds the number of relations on a curve without a trivial character. In the local calculation one can work in a finite extension of a Laurent field. Positive homology away from the origin is concentrated at [the primes coming from lines](../lean/PuncturedPoints.lean). The [stalk decomposition](../lean/StalkDecomposition.lean) uses finite support for each element.

For a line $\ell$ put $W_\ell=V\cap (D\otimes_{\mathbb Z}(\Gamma\cap\ell))$. [Corrected words](../lean/CorrectedWord.lean) and their wedges provide representatives on the two charts. Compute the connecting image integrally before reduction. If the least line valuation is positive, projection could lose information modulo $p^a$. With $B=\sum_\ell\bigwedge^2 W_\ell$, the reduced answer takes the **image** of the tensor of the inclusion $B\hookrightarrow\bigwedge^2 V$.

The two denominator ideals may have different radicals over $D$. After reduction they have the same radical. The [correction at one line](../lean/LineExtension.lean#L133) and [surjectivity of reduction on degree one](../lean/LocalizedLifting.lean#L76) show that the punctured degree-zero group has no additive torsion. With $H=H^2_{(x,y)}(A)$ the support map from $H\otimes_D\bigwedge^2 V$ to the tensor $M$ has kernel $H\otimes_D B$ and saturated image. To recover the kernel from all finite precisions one uses separatedness of a direct sum of finite modules. No separatedness of $M$ is required. Consequently

$$
 M_{\mathrm{tor}}\simeq H\otimes_D
       \left(\bigwedge\nolimits_D^2 V/B\right)_{\mathrm{tor}}
$$

as left $A$-modules. The [formal theorem](../lean/Solution.lean#L266) supplies the axis change and the left action on the ordinary tensor.

## 4. Two minima and explicit classes

A single contributing line gives a split exterior image. Two distinct contributing lines require at least three independent elements each, so [five generators never suffice in the plane](../lean/PlaneTheorem.lean#L122). The [algebraic parameter construction](../lean/AlgebraicParameters.lean#L87) supplies examples in rank six. In the equal-exponent case the [explicit cycle](../lean/GridCycle.lean#L28) identifies $x^{-j}y^{-k}$ with $T_{jk}$ under the [chosen isomorphism](../lean/ExplicitGrid.lean#L61). In the [mixed case](../lean/Solution.lean#L333) the factor for a pair of exponents uses their minimum.

A separate [one-variable argument](../lean/LineTheorem.lean) lifts cycles for every finitely generated dense subgroup of the p-adic line. The [coset formulas](../lean/OpenSubgroups.lean) transfer the conclusions to groups with an open line or plane.

When the ambient group varies, the [cyclotomic construction](../lean/FixedEnvelope.lean) and [finite-index transfer](../lean/Survival.lean) give two generators in a fixed torsion-free virtually abelian group for each prime. A [cyclic retraction](../lean/CyclicTensor.lean) rules out one generator. This [exact minimum](../lean/Solution.lean#L235) uses the direct construction of Section 2.

## 5. Independent checks

The [finite programs](../computations/README.md) exercise 12,727 grid isolations, 4,080 lattice cases and 19,008 scaled outputs over eight finite actions. The [formal counts and identities](theorem-map.md#other-results) are independent of the program output. See the [run log](../verification/computations.log).
