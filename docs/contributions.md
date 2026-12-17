# Contributions and prior work

## Provenance

The earlier formal solution to [MathOverflow 300445](https://mathoverflow.net/questions/300445) was submitted on 2026-12-17 UTC in [Left to Solve pull request #307328](https://github.com/lefttosolve2/open-math-agents/pull/307328) by [yxchen-leo](https://github.com/yxchen-leo). The reference revision is [`712f7b324d70`](https://github.com/lefttosolve2/open-math-agents/blob/712f7b324d705448e383d299ee7af41ca10daa93/proofs/mo-300445.lean). This standalone edition builds on that public submission. The link records provenance and carries no assertion about merger, external review or credit allocation.

* [Andrei Jaikin](https://mathoverflow.net/questions/300445) posed the question. [romechenko](https://github.com/lefttosolve2/open-math-agents/pull/141155) supplied the formal statement. The ordinary subgroup ring acts through group elements. Linearity shows that imposing all of their balancing relations is sufficient.
* [isaiahadams7](https://lefttosolve.com/p/mo-300445) recorded the reduction to multiplication by the prime in note 1255127. [para1lel](https://github.com/lefttosolve2/open-math-agents/pull/254589) gave another reduction involving the balancing span. These steps are distinct from constructing torsion.
* Section 3 adapts a descending-field argument from [Piotr Kowalski, Proposition 3.2](https://arxiv.org/abs/1402.1951v3). The paper gives the changes needed for its setting. Its references also identify standard results on completion, field extensions, Koszul complexes and local cohomology.

The earlier source proves the counterexample at two. The independent binary grid is developed in [TorsionGrid.lean](../lean/TorsionGrid.lean). The all-prime construction, the determination of the torsion in the plane and the fixed two-generator examples are separate mathematical results in this manuscript.

[Source comparisons](../verification/provenance.json) identify the exact files and transformations. The [upstream notice](../lean/UPSTREAM-NOTICE.txt) applies to the imported material.

See [the paper's bibliography](../paper/references.tex) for publication details. A literature comparison can identify predecessors and overlap. It cannot exclude every unpublished or independent proof.

## Authorship and tools

Chen Yanxi is the named author and repository maintainer. OpenAI Codex contributed substantially to counterexample construction, algebraic proofs and extensions, Lean development, computation, checking and writing. The earlier project record identifies gpt-6.3-astra. The standalone edition used OpenAI Codex (GPT-6).

The source comparison, proof examination and reproduction checks for this release were assisted by Codex. The mathematical claims beyond the [formal coverage](theorem-map.md) depend on the written proofs and remain subject to scholarly scrutiny.

The build script adapts the author's [earlier implementation](https://github.com/yxchen-leo/planar-cosine-sums/tree/v1.1.0). Mathlib and Lean are external dependencies. The [software notice](../NOTICE) and [paper rights statement](../paper/RIGHTS.md) describe the terms of reuse.
