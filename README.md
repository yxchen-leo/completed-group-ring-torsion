# Torsion in algebraic tensor products of completed group rings

**Chen Yanxi** · Research paper and companion software · Version 1.2.0 · 22 pages · 1 January 2027

[Read the paper](output/pdf/GroupRingTorsion.pdf) · [TeX source](paper/main.tex) · [Lean statements](lean/Challenge.lean) · [Proofs](lean/Solution.lean) · [Releases](https://github.com/yxchen-leo/completed-group-ring-torsion/releases) · [BibTeX](citation.bib)

Andrei Jaikin [asked](https://mathoverflow.net/questions/300445) whether the following algebraic tensor product is always torsion-free as an additive group. Here $p$ is prime, $G$ is a pro-$p$ group and $\Gamma$ is a finitely generated dense subgroup of $G$.

$$
 \mathbb Z_p[[G]]\otimes_{\mathbb Z_p[\Gamma]}\mathbb Z_p[[G]].
$$

**The answer is negative.** For every prime $p$ and every $e\ge1$, a dense subgroup isomorphic to $\mathbb Z^6$ in $\mathbb Z_p^2$ gives a direct sum of countably many cyclic groups of order $p^e$ inside this tensor product.

Theorem 3.1 computes all the torsion in the plane by an exterior-square quotient. In particular, rank six is minimal in the plane. If the ambient group may vary, two generators suffice. For each prime the construction in Theorem 6.1 uses one torsion-free virtually abelian ambient group for all orders, varying the dense subgroup.

## Which statement is formalized?

The [Left to Solve question](https://github.com/lefttosolve2/open-math-agents/blob/712f7b324d705448e383d299ee7af41ca10daa93/statements/mo-300445.lean) asks whether the balancing submodule is saturated under multiplication by each positive integer. The [original problem](https://mathoverflow.net/questions/300445) asks about additive torsion in the algebraic tensor. The [equivalence](lean/Solution.lean#L84) holds for nonabelian groups as well. The [submitted negation](https://github.com/lefttosolve2/open-math-agents/pull/307328) was merged on 19 December 2026.

Lean 4.35.0 verifies [Theorem 1.1](lean/PrimeFamily.lean#L146) for every prime $p$ and every $e\ge1$. The direct sum remains embedded after reduction modulo $p^e$. One [choice of four parameters](lean/PrimeFamily.lean#L132) works for all exponents at a fixed prime. Two horizontal generators are rescaled with $e$, so the dense subgroup can change. The [binary proof](lean/Solution.lean#L75) remains available separately.

Lean also verifies [both open-subgroup formulas](lean/Solution.lean#L150) and the [exact minimum of two generators](lean/MinimumGenerators.lean#L40). A dense cyclic subgroup gives a torsion-free tensor in every pro-$p$ group. For the upper bound, one torsion-free virtually abelian ambient group for each prime works for every positive exponent.

The [scope table](docs/theorem-map.md#arguments-in-the-paper-and-finite-checks) separates these results from the remaining written proofs. In particular, the additive plane formula takes explicit boundary and lifting data. The application to every dense subgroup, the full module structure, the unconditional plane rank lower bound and the general one-dimensional case still rely on the manuscript.

[Theorem map](docs/theorem-map.md) · [Proof outline](docs/proof-outline.md) · [Module guide](lean/README.md) · [Verification record](verification/README.md)

## Reproduce the checks

From a checkout with Python 3.10 or later, run

```sh
python -B scripts/verify_all.py --quick
```

The quick check verifies the file inventory, repeats the finite computations and recreates the ancillary ZIP. The [full instructions](docs/reproducibility.md) cover the paper build, 75 statement comparisons, 1,023 axiom reports and replay of the proof dependencies. The [workflow](.github/workflows/verify.yml) runs separate paper and Lean jobs.

## Attribution and citation

Andrei Jaikin posed the problem. The statement was formalized by romechenko. Earlier reductions by isaiahadams7 and para1lel and a descending-field idea of Piotr Kowalski are credited separately.

This is an author release with extensive AI assistance. See [contributions and prior work](docs/contributions.md), [version history](HISTORY.md) and [Lean metadata](formalization.yaml). No independent peer review or priority determination is claimed.

Use [CITATION.cff](CITATION.cff) or the [BibTeX entries](citation.bib). The original software is distributed under [Apache-2.0](LICENSE). The manuscript, TeX sources and PDF are [all rights reserved](paper/RIGHTS.md). See [NOTICE](NOTICE) for attribution and exclusions.
