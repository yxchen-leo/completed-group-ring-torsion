# Torsion in algebraic tensor products of completed group rings

**Chen Yanxi** · Lean 4.35.0 · [Release v1.3.0](https://github.com/yxchen-leo/completed-group-ring-torsion/releases/tag/v1.3.0) · [Article](https://github.com/yxchen-leo/completed-group-ring-torsion/blob/0d310924d50f7fb525c5aa76ee4b0e25dfd87400/output/pdf/GroupRingTorsion.pdf) · [Complete development](https://github.com/yxchen-leo/completed-group-ring-torsion/tree/0d310924d50f7fb525c5aa76ee4b0e25dfd87400)

[Challenge](lean/Challenge.lean) · [Solution](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](formalization.yaml) · [Annotated list of all 139 statements](https://github.com/yxchen-leo/completed-group-ring-torsion/blob/0d310924d50f7fb525c5aa76ee4b0e25dfd87400/docs/theorem-map.md)

This is a revision for PALOMAR-2026-12-22-000146. All 343 Lean files, comparison settings and pinned dependencies are identical to the linked source revision. The article, independent numerical checks and verification records are in the source release.

## Question and answer

Let $p$ be prime, $D=\mathbb Z_p$, $G$ a pro-$p$ group and $\Gamma$ a finitely generated dense subgroup. Finite generation refers to the abstract group. Andrei Jaikin [asked](https://mathoverflow.net/questions/300445) whether

$$
 M(G,\Gamma)=D[[G]]\otimes_{D[\Gamma]} D[[G]]
$$

is torsion-free as an additive group. The tensor product is algebraic over the ordinary subgroup ring. The first factor carries the right action, the second the left action. The [catalogue statement](https://github.com/lefttosolve2/open-math-agents/pull/141155) asks for saturation of the balancing relations under multiplication by positive integers. These two universal statements are equivalent even for nonabelian groups. Both are false.

For every $p$ and $e\ge1$, a dense free abelian subgroup of rank six in the p-adic plane gives a countably infinite direct sum of cyclic groups of order $p^e$ in $M$. The embedding survives reduction to $M/p^e M$. The direct proof can choose its four parameters before $e$. The subgroup varies by the scaling of two generators. The original [catalogue disproof](https://github.com/lefttosolve2/open-math-agents/pull/307328) supplies the binary counterexample.

## Full torsion in the plane

For **any** finitely generated dense $\Gamma\subset D^2$, put $A=D[[x,y]]$, $V=\ker(D\otimes_{\mathbb Z}\Gamma\longrightarrow D^2)$ and $W_\ell=V\cap(D\otimes_{\mathbb Z}(\Gamma\cap\ell))$ for each line $\ell$ through the origin of $\mathbb Q_p^2$. Write $B$ for the sum in $\bigwedge^2 V$ of the images of $\bigwedge^2 W_\ell$. The principal parts $H=A_{xy}/(A_x+A_y)$ have basis $x^{-j}y^{-k}$ over $D$ for $j,k\ge1$.

Theorem 3.1 gives the following isomorphism for the left $A$ action.

$$
 M_{\mathrm{tor}} \simeq H\otimes_D
    \left(\bigwedge\nolimits_D^2 V/B\right)_{\mathrm{tor}} .
$$

The subscript denotes additive torsion on both sides. [The comparison statement](lean/Challenge.lean#L879) supplies an axis change, the completed group algebra coordinates on the two axes and the action through the left tensor factor. It gives a support map from $H\otimes_D\bigwedge^2 V$ with kernel the image of $H\otimes_D B$ and image saturated under positive integers. Its only subgroup hypotheses are finite generation and density. The additive formula is a direct sum over pairs of natural numbers of copies of a single finite p-group. For each $\Gamma$ the torsion has bounded exponent.

The proof calculates [supported homology](lean/SupportedHomology.lean), the [connecting images](lean/LocalizedBoundaryImage.lean) and [lifting from the punctured plane](lean/LocalizedLifting.lean). The curve estimate uses a finitely generated p-adic module of rank at most two embedded in the multiplicative group of a Laurent series field over a finite field. The values of $n$ integrally independent elements generate a field of transcendence degree at least $n-1$ over the prime field. The proof adapts a descending-field argument of [Piotr Kowalski](https://arxiv.org/abs/1402.1951v3), Proposition 3.2.

## Consequences

* Five generators never suffice for nonzero torsion in the plane. One algebraic parameter per prime gives rank-six examples whose entire torsion is a countable direct sum of order-$p^e$ groups for each $e\ge1$. These subgroups can vary with $e$.
* For $n$ tail pairs with nonnegative exponents $a_i$, use the two axes and $(p^{a_i}t^i,0),(t^i,t^{(n+1)i})$ for $1\le i\le n$. Assume $1,t,\ldots,t^{(n+1)^2-1}$ are independent over the integers. The subgroup has rank $2+2n$. Each pair $i<j$ contributes $H/p^{\min(a_i,a_j)}H$ as a left module. A zero minimum gives zero. The required parameter exists for every prime and size, including a 2-adic ninth root of three for $n=2$.
* Finite groups and groups with an open p-adic line give torsion-free tensors. For an open plane, intersect the subgroup with that plane and use one copy of its additive classification per coset.
* Across all ambient groups the minimum number of abstract generators is two. For each prime a single torsion-free virtually abelian pro-$p$ group works for all positive exponents, with a two-generated dense subgroup for each exponent. One generator is excluded independently by a retraction.

## Verification scope

| Comparison entries | Content |
| --- | --- |
| 1–75 | The prior statements on balancing, the counterexamples, conditional algebraic implications, cosets, transfer and the generator minimum |
| 76–86 | Splitting and the rank obstruction for integral line lattices |
| 87–107 | Axis wedges, saturation and elementary factors |
| 108–125 | Descending fields, Frobenius and logarithmic forms |
| 126–139 | The general plane theorem, bounded exponent, both rank bounds, open groups, uniform avoidance, the curve estimate, algebraic parameters and mixed and explicit torsion |

Entries 76–125 are the 50 supplemental results. Some intermediate implications in the list explicitly take boundary and lifting data. Entry 126 proves the result for the actual subgroup without such assumptions. The source release also audits and replays 2,531 other named theorems and lemmas, including the intermediate all-degree support comparison and the map on individual negative monomials. Exactly the 139 entries in [comparator.json](lean/comparator.json) are independent comparison targets.

Challenge imports Mathlib alone. Its 139 placeholders specify the questions. The proofs have none. The only permitted axioms are `Classical.choice`, `Quot.sound` and `propext`. Use Git and elan from the repository root. The final command requires Linux with bubblewrap and user namespaces available.

```sh
cd lean
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The [workflow](.github/workflows/palomar.yml) calls the full Palomar mechanical preflight. See the [pinned instructions](https://github.com/yxchen-leo/completed-group-ring-torsion/blob/0d310924d50f7fb525c5aa76ee4b0e25dfd87400/docs/reproducibility.md) for additional axiom reports and kernel replay.

## Authorship and use

Chen Yanxi is the author and maintainer. OpenAI Codex, including gpt-6.3-astra for version 1.3.0, assisted extensively with the research, proofs, writing and verification. [Contributions](https://github.com/yxchen-leo/completed-group-ring-torsion/blob/0d310924d50f7fb525c5aa76ee4b0e25dfd87400/docs/contributions.md) and the [metadata](formalization.yaml) record the earlier work and the use of automated tools. No independent peer review or priority determination is claimed.

The files in this revision are distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The separately linked manuscript retains its own copyright.
