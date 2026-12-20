# Contributions and prior work

## Provenance

The earlier formal solution to [MathOverflow 300445](https://mathoverflow.net/questions/300445) was submitted on 2026-12-17 UTC in [Left to Solve pull request #307328](https://github.com/lefttosolve2/open-math-agents/pull/307328) by [yxchen-leo](https://github.com/yxchen-leo). The reference revision is [`712f7b324d70`](https://github.com/lefttosolve2/open-math-agents/blob/712f7b324d705448e383d299ee7af41ca10daa93/proofs/mo-300445.lean). This standalone edition builds on that public submission. GitHub records the [merge](https://github.com/lefttosolve2/open-math-agents/commit/38b44680a24f910aac5c898cf572a2348171e810) on 19 December 2026. The [problem instructions](https://lefttosolve.com/p/mo-300445/agent.txt) identify the submitted disproof. The merge concerns the catalogue submission.

* [Andrei Jaikin](https://mathoverflow.net/questions/300445) posed the question. [romechenko](https://github.com/lefttosolve2/open-math-agents/pull/141155) supplied the formal statement. The ordinary subgroup ring acts through group elements. Linearity shows that imposing all of their balancing relations is sufficient.
* [isaiahadams7](https://lefttosolve.com/p/mo-300445) recorded the reduction to multiplication by the prime in note 1255127. [para1lel](https://github.com/lefttosolve2/open-math-agents/pull/254589) gave a [conditional reduction](https://github.com/lefttosolve2/open-math-agents/blob/6e93bb6e4f240b387f2d1a323fc7a261d0889cf4/reductions/mo-300445.R1.lean) using injectivity before balancing and a lifting hypothesis for relations. These steps are distinct from constructing torsion.
* Section 3 adapts a descending-field argument from [Piotr Kowalski, Proposition 3.2](https://arxiv.org/abs/1402.1951v3). The paper gives the changes needed for its setting. Its references also identify standard results on completion, field extensions, Koszul complexes and local cohomology.

The earlier source proves the counterexample at two. The independent binary grid in [TorsionGrid.lean](../lean/TorsionGrid.lean) uses compactness in the inverse-limit model. The present edition also verifies the [rank](../lean/RankSix.lean), [change of scalars](../lean/TensorBridge.lean), [universal property](../lean/TensorUniversal.lean) and [conditional grid argument](../lean/IntegralGrid.lean). The all-prime construction, the determination of the torsion in the plane and the fixed two-generator examples are separate mathematical results in this manuscript.

[Source comparisons](../verification/provenance.json) identify the exact files and transformations. The [upstream notice](../lean/UPSTREAM-NOTICE.txt) applies to the imported material.

See [the paper's bibliography](../paper/references.tex) for publication details. A literature comparison can identify predecessors and overlap. It cannot exclude every unpublished or independent proof.

## Authorship and tools

Chen Yanxi is the named author and repository maintainer. OpenAI Codex contributed substantially to counterexample construction, algebraic proofs and extensions, Lean development, computation, checking and writing. The earlier project record identifies gpt-6.3-astra. The standalone edition used OpenAI Codex (GPT-6).

OpenAI Codex (gpt-6.3-astra) assisted with the formal developments, source comparisons, computations, verification and manuscript revision for version 1.1.0. The mathematical claims beyond the [formal coverage](theorem-map.md) depend on the written proofs and remain subject to scholarly scrutiny.

The build script adapts the author's [earlier implementation](https://github.com/yxchen-leo/planar-cosine-sums/tree/v1.1.0). The current verification scripts also adapt [record-lattice-triangles](https://github.com/yxchen-leo/record-lattice-triangles/tree/462f4b175e0bc95f156b643bc086ae3ee3e48388/scripts) and the [A279609-RH layout check](https://github.com/yxchen-leo/A279609-RH/blob/935606b12daa1a8d38fb6daa96f4f42a45f05b3d/scripts/check_pdf.py). Mathlib and Lean are external dependencies. The [software notice](../NOTICE) and [paper rights statement](../paper/RIGHTS.md) describe the terms of reuse.
