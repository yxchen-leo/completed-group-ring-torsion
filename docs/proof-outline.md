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

Two distinct lines contributing nonzero exterior squares require at least three independent subgroup elements on each. With at most one contributing line the quotient is torsion-free. Section 5 gives the rank-six examples. Section 6 uses an open subgroup and a cyclotomic action to change the ambient group. Its two-generator construction only needs the direct example and Lemma 5.2.

## 4. Read the formal result

At $p=2$ the counterexample is checked directly in the inverse-limit model. The direct sum embeds in the tensor over the subgroup ring, and its image stays independent after reduction modulo two. The [conditional argument](../lean/IntegralGrid.lean) separates the integral identities from the order assumption on the corner. Section 7 gives a line-by-line entry guide to the earlier proof.

## Numerical and finite checks

The tests cover 12,727 finite grid isolations, 4,080 lattice cases and eight finite cyclotomic examples including 19,008 comparisons after applying the integral operators. They exercise the recurrences, elementary divisors and finite actions. The infinite constructions also require the arguments in the paper. See [the code](../computations/check.py) and [the recorded output](../verification/computations.log).
