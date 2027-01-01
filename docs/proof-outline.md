# Proof outline

[Read the complete proofs](../output/pdf/GroupRingTorsion.pdf) · [Map to Lean](theorem-map.md)

## 1. A counterexample independent of the classification

Work in a two-variable power series ring. Elements in the balanced quotient obey two descending recurrences under multiplication by the coordinates. One coefficient test detects the full order of the corner class modulo $p^e$, and multiplication by powers of the coordinates isolates any maximal index in a finite relation. Section 2 obtains the prescribed orders directly.

## 2. Locate all additive torsion in the plane

Extend $\Gamma$ over $D=\mathbb{Z}_p$ and let $V$ be the kernel of its map to $D^2$. Each line $\ell$ through the origin gives a submodule $W_\ell$ of relations supported on that line. Put $A=D[[x,y]]$ and $I=(x,y)$. Theorem 3.1 gives

$$
 M_{\mathrm{tor}}\simeq H_I^2(A)\otimes_D
 \left(\bigwedge^2 V\big/\sum_\ell\bigwedge^2 W_\ell\right)_{\mathrm{tor}}.
$$

A Koszul complex presents the balancing relations. Sections 3 and 4 compute the image from support at $I$, determine its kernel modulo every $p^a$ from the line contributions and lift degree-one classes on the punctured spectrum. The lifting shows that the quotient by the image has no residual additive torsion.

## 3. Two different minima

Two distinct lines contributing nonzero exterior squares require at least three independent subgroup elements on each. With at most one contributing line the quotient is torsion-free. Section 5 gives the rank-six examples. Section 6 uses an open subgroup and a cyclotomic action to change the ambient group. The [construction](../lean/FixedEnvelope.lean) starts from the direct example. It uses the [coset formulas](../lean/OpenSubgroups.lean) and a transfer bound uniform in the desired exponent.

To exclude one generator in an infinite group, close the graph of the integer powers in the product with the $p$-adic integers. [Both projections are isomorphisms](../lean/CyclicCoordinates.lean) taking the chosen generator to the coordinate $1$. The line with this cyclic subgroup is a retract of the plane with its two integral axes. The latter tensor is torsion-free by flatness over polynomials. This [lower bound](../lean/CyclicTensor.lean) does not require the general statement for all dense subgroups in dimension one.

## 4. Read the formal result

The [finite-witness argument](../lean/FiniteRelations.lean) descends a tensor equality to finitely many relations. Over a countable base, the bad choices belong to a countable union of countable sets. Applying the [selection argument](../lean/PrimeChoice.lean) simultaneously for all exponents fixes four parameters for each prime. The scaling changes with the exponent.

The [corner test](../lean/PrimeCorner.lean) detects every nonzero scalar modulo $p^e$. Testing only units would leave smaller orders possible. The [integral grid](../lean/PrimeGrid.lean) and [passage to the subgroup tensor](../lean/PrimeFamily.lean) then prove Theorem 1.1, including independence after reduction. The proof is independent of the later classification. For Sections 3–6, the [scope table](theorem-map.md#arguments-in-the-paper-and-finite-checks) records which geometric inputs remain in the written argument.

## Numerical and finite checks

The tests cover 12,727 finite grid isolations, 4,080 lattice cases and eight finite cyclotomic examples including 19,008 comparisons after applying the integral operators. They exercise the recurrences, elementary divisors and finite actions. The infinite constructions also require the arguments in the paper. See [the code](../computations/check.py) and [the recorded output](../verification/computations.log).
