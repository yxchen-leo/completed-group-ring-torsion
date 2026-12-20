# Torsion in algebraic tensor products of completed group rings

**Chen Yanxi** · Research paper and companion software · Version 1.1.0 · 21 pages · 20 December 2026

[Read the paper](output/pdf/GroupRingTorsion.pdf) · [TeX source](paper/main.tex) · [Lean statements](lean/Challenge.lean) · [Proofs](lean/Solution.lean) · [Releases](https://github.com/yxchen-leo/completed-group-ring-torsion/releases) · [BibTeX](citation.bib)

Andrei Jaikin [asked](https://mathoverflow.net/questions/300445) whether the following algebraic tensor product is always torsion-free as an additive group. Here $p$ is prime, $G$ is a pro-$p$ group and $\Gamma$ is a finitely generated dense subgroup of $G$.

$$
 \mathbb Z_p[[G]]\otimes_{\mathbb Z_p[\Gamma]}\mathbb Z_p[[G]].
$$

**The answer is negative.** For every prime $p$ and every $e\ge1$, a dense subgroup isomorphic to $\mathbb Z^6$ in $\mathbb Z_p^2$ gives a direct sum of countably many cyclic groups of order $p^e$ inside this tensor product.

Theorem 3.1 computes all the torsion in the plane by an exterior-square quotient. In particular, rank six is minimal in the plane. If the ambient group may vary, two generators suffice. For each prime the construction in Theorem 6.1 uses one torsion-free virtually abelian ambient group for all orders, varying the dense subgroup.

## Which statement is formalized?

The [Left to Solve question](https://github.com/lefttosolve2/open-math-agents/blob/712f7b324d705448e383d299ee7af41ca10daa93/statements/mo-300445.lean) asks whether the balancing submodule is saturated under multiplication by each positive integer. The [original problem](https://mathoverflow.net/questions/300445) asks about additive torsion in the algebraic tensor. The [equivalence](lean/Solution.lean#L84) holds for nonabelian groups as well. The [submitted negation](https://github.com/lefttosolve2/open-math-agents/pull/307328) was merged on 19 December 2026.

The Lean 4.35.0 development gives a dense free abelian subgroup of rank six in the 2-adic plane. Its [countable direct sum](lean/Solution.lean#L75) of cyclic groups of order two still embeds after reduction modulo two. For general orders the [grid argument](lean/IntegralGrid.lean#L62) requires the shift, annihilation and corner hypotheses. The remaining prime powers, the classification and the two-generator construction are proved in the paper.

[Theorem map](docs/theorem-map.md) · [Proof outline](docs/proof-outline.md) · [Module guide](lean/README.md) · [Verification record](verification/README.md)

## Reproduce the checks

From a checkout with Python 3.10 or later, run

```sh
python -B scripts/verify_all.py --quick
```

The quick check verifies the file inventory, repeats the finite computations and recreates the ancillary ZIP. The [full instructions](docs/reproducibility.md) cover the paper build, 16 statement comparisons, 197 axiom reports and replay of the proof dependencies. The [workflow](.github/workflows/verify.yml) runs separate paper and Lean jobs.

## Attribution and citation

Andrei Jaikin posed the problem. The statement was formalized by romechenko. Earlier reductions by isaiahadams7 and para1lel and a descending-field idea of Piotr Kowalski are credited separately.

This is an author release with extensive AI assistance. See [contributions and prior work](docs/contributions.md), [version history](HISTORY.md) and [Lean metadata](formalization.yaml). No independent peer review or priority determination is claimed.

Use [CITATION.cff](CITATION.cff) or the [BibTeX entries](citation.bib). The original software is distributed under [Apache-2.0](LICENSE). The manuscript, TeX sources and PDF are [all rights reserved](paper/RIGHTS.md). See [NOTICE](NOTICE) for attribution and exclusions.
