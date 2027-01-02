# Torsion in algebraic tensor products of completed group rings

**Chen Yanxi** · Research paper and companion software · Version 1.3.0 · 24 pages · 2 January 2027

[Read the paper](output/pdf/GroupRingTorsion.pdf) · [TeX source](paper/main.tex) · [Lean statements](lean/Challenge.lean) · [Proof index](docs/lean-index.md) · [Releases](https://github.com/yxchen-leo/completed-group-ring-torsion/releases) · [BibTeX](citation.bib)

Andrei Jaikin [asked](https://mathoverflow.net/questions/300445) whether the following algebraic tensor product is always torsion-free as an additive group. Here $p$ is prime, $G$ is a pro-$p$ group and $\Gamma$ is a finitely generated dense subgroup of $G$.

$$
 \mathbb Z_p[[G]]\otimes_{\mathbb Z_p[\Gamma]}\mathbb Z_p[[G]].
$$

**The answer is negative.** For every prime $p$ and every $e\ge1$, a dense subgroup isomorphic to $\mathbb Z^6$ in $\mathbb Z_p^2$ gives a direct sum of countably many cyclic groups of order $p^e$ inside this tensor product.

Theorem 3.1 determines **all** additive torsion for every finitely generated dense subgroup of the plane. The minimum rank for nonzero torsion in this plane is six. Across all ambient groups the minimum number of abstract generators is two. At each prime one fixed torsion-free virtually abelian pro-$p$ group works for every positive exponent, with a possibly different dense subgroup.

## The plane formula

Let $D=\mathbb Z_p$, $A=D[[x,y]]$, $I=(x,y)$ and $V=\ker(D\otimes_{\mathbb Z}\Gamma\to D^2)$. For each line $\ell$ through the origin in $\mathbb Q_p^2$, set $W_\ell=V\cap (D\otimes_{\mathbb Z}(\Gamma\cap\ell))$. Write $M$ for the tensor above. As modules for the **left** copy of $A$,

$$
 M_{\mathrm{tor}}\simeq H^2_I(A)\otimes_D
 \left(\bigwedge\nolimits_D^2 V\big/\sum_\ell
              \bigwedge\nolimits_D^2 W_\ell\right)_{\mathrm{tor}}.
$$

The finite group in parentheses determines the answer. Each negative monomial $x^{-j}y^{-k}$, $j,k\ge1$, contributes one copy of that group. For the explicit rank-six example it is cyclic of order $p^e$. The [grid isomorphism](lean/ExplicitGrid.lean#L61) identifies the monomials with the actual classes constructed in Section 2.

## What Lean proves

| Result in the paper | Entry points |
| --- | --- |
| Theorem 1.1 | [One choice of parameters for every exponent](lean/PrimeFamily.lean#L132) gives [an embedding that survives reduction](lean/PrimeFamily.lean#L146). |
| Lemma 3.2 | Homology with support over [the p-adic integers](lean/SupportedHomology.lean#L85) and [each prime-power quotient](lean/SupportedHomology.lean#L93), in every exterior degree. |
| Lemma 3.3 and Section 4 | [Descent on a formal curve](lean/FormalCurve.lean#L132), [the line contributions](lean/LocalizedBoundaryImage.lean#L100) and [lifting on the punctured plane](lean/LocalizedLifting.lean#L76). |
| Theorem 3.1 | [The left-module formula](lean/Solution.lean#L266) and [the finite invariant](lean/PlaneClassification.lean#L68) for arbitrary finitely generated dense subgroups, with the comparison maps constructed in Lean. |
| Section 5 | [Rank obstruction](lean/PlaneTheorem.lean#L122), [rank-six examples](lean/Solution.lean#L346), [mixed orders](lean/Solution.lean#L333), [the one-dimensional case](lean/Solution.lean#L299) and [open planes](lean/Solution.lean#L306). |
| Theorem 6.1 | [The exact two-generator minimum](lean/Solution.lean#L235) uses the direct prime-power example and finite-index transfer. |

The [Left to Solve question](https://github.com/lefttosolve2/open-math-agents/blob/712f7b324d705448e383d299ee7af41ca10daa93/statements/mo-300445.lean) asks whether the balancing submodule is saturated under multiplication by each positive integer. The [original problem](https://mathoverflow.net/questions/300445) asks about additive torsion in the algebraic tensor. The [equivalence](lean/Solution.lean#L84) holds for nonabelian groups as well. The [submitted negation](https://github.com/lefttosolve2/open-math-agents/pull/307328) was merged on 19 December 2026.

The [theorem map](docs/theorem-map.md) relates the manuscript to the formal statements. [Solution](lean/Solution.lean) and its imports contain the proofs. The 139 placeholders in [Challenge](lean/Challenge.lean) state the separate comparison obligations. The proof build has no placeholders.

[Proof outline](docs/proof-outline.md) · [Module guide](lean/README.md) · [Full index](docs/lean-index.md) · [Verification record](verification/README.md)

## Reproduce the checks

From a checkout with Python 3.10 or later, run

```sh
python -B scripts/verify_all.py --quick
```

The quick check verifies the file inventory, repeats the finite computations and recreates the ancillary ZIP. The [full instructions](docs/reproducibility.md) cover the paper build, a clean build of 343 Lean modules, 139 statement comparisons, 2,670 axiom reports and kernel replay. The [workflow](.github/workflows/verify.yml) runs separate paper and Lean jobs.

## Attribution and citation

Andrei Jaikin posed the problem. The statement was formalized by romechenko. Earlier reductions by isaiahadams7 and para1lel and a descending-field idea of Piotr Kowalski are credited separately.

This is an author release with extensive AI assistance. See [contributions and prior work](docs/contributions.md), [version history](HISTORY.md) and [Lean metadata](formalization.yaml). No independent peer review or priority determination is claimed.

Use [CITATION.cff](CITATION.cff) or the [BibTeX entries](citation.bib). The original software is distributed under [Apache-2.0](LICENSE). The manuscript, TeX sources and PDF are [all rights reserved](paper/RIGHTS.md). See [NOTICE](NOTICE) for attribution and exclusions.
