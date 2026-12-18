# Torsion in algebraic tensor products of completed group rings

**Chen Yanxi** · Research paper and companion software · Repository v1.0.1 · 18 pages · 18 December 2026

[Read the paper](output/pdf/GroupRingTorsion.pdf) · [TeX source](paper/main.tex) · [Lean statements](lean/Challenge.lean) · [Proofs](lean/Solution.lean) · [Releases](https://github.com/yxchen-leo/completed-group-ring-torsion/releases) · [BibTeX](citation.bib)

Andrei Jaikin [asked](https://mathoverflow.net/questions/300445) whether the following algebraic tensor product is always torsion-free as an additive group. Here $p$ is prime, $G$ is a pro-p group and $\Gamma$ is a finitely generated dense subgroup of $G$.

$$
 \mathbb Z_p[[G]]\otimes_{\mathbb Z_p[\Gamma]}\mathbb Z_p[[G]].
$$

**The answer is negative.** For every prime $p$ and every $e\ge1$, a dense subgroup isomorphic to $\mathbb Z^6$ in $\mathbb Z_p^2$ gives a direct sum of countably many cyclic groups of order $p^e$ inside this tensor product.

Theorem 3.1 computes all the torsion in the plane by an exterior-square quotient. In particular, rank six is minimal in the plane. If the ambient group may vary, two generators suffice. For each prime the construction in Theorem 6.1 uses one torsion-free virtually abelian ambient group for all orders, varying the dense subgroup.

## What has been checked

**Lean 4.33.1** covers the negative answer in Section 1 for $p=2$ and the independent family at order two in Section 7.

The Lean result refutes the original universal claim and proves independence modulo two in one construction. It does not formalize the full all-prime theorem, the exterior-square classification, minimal rank or the two-generator theorem.

See the [theorem map](docs/theorem-map.md) for all 4 audited declarations, the [proof outline](docs/proof-outline.md) for the paper argument and the [verification record](verification/README.md) for the tests and their limits.

## Reproduce the checks

From a checkout with Python 3.10 or later, run

```sh
python -B scripts/verify_all.py --quick
```

This verifies the recorded digests, source inventory, finite computations and TeX archive. For the Lean rebuild, fresh kernel replay and PDF build, follow [the full instructions](docs/reproducibility.md). The automated GitHub workflow runs the quick checks only.

## Attribution and citation

Andrei Jaikin posed the problem. The statement was formalized by romechenko. Earlier reductions by isaiahadams7 and para1lel and a descending-field idea of Piotr Kowalski are credited separately.

This is an author release with extensive AI assistance. See [contributions and prior work](docs/contributions.md), [version history](HISTORY.md) and [Lean metadata](formalization.yaml). No independent peer review or priority determination is claimed.

Use [CITATION.cff](CITATION.cff) or the [BibTeX entries](citation.bib). The original software is distributed under [Apache-2.0](LICENSE). The manuscript, TeX sources and PDF are [all rights reserved](paper/RIGHTS.md). See [NOTICE](NOTICE) for attribution and exclusions.
