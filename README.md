# Weighted slow coloring and three forbidden induced subgraphs

[Paper](paper/Weighted.pdf) · [LaTeX source](paper/Weighted.tex) · [Formal statements](Challenge.lean) · [Research record](formalization.yaml)

In each round Lister marks a nonempty set of remaining vertices of a finite simple graph and scores their total weight. Painter removes a nonempty independent subset of the mark. All weights are positive real numbers. Lister maximizes the final total and Painter minimizes it.

If Lister marks every remaining vertex every round, the value is the **weighted chromatic sum**. This is the least total weighted completion time for unit jobs with the prescribed conflicts. Call weights admissible if this all-mark strategy is optimal on every induced subgraph, with the weights restricted to its vertices.

## Two questions

**Given weights, when are they admissible?** At each vertex $v$, take any independent subset of its neighbors and remove one arbitrary member. The total weight left must be at most $w(v)$. This necessary condition on induced stars is sufficient.

**Given a graph, are any positive weights admissible?** Yes exactly when the graph has no induced fork (chair), banner or $K_{2,3}$. These are the three ways to add a fifth vertex to a claw, missing the center and seeing one, two or three leaves.

There is a pointwise least admissible choice among all weights at least one. Compute the largest number of pairwise nonadjacent neighbors at each vertex, subtract one, and take at least one. These integers are at most $n-2$ when $n\ge3$. Stars attain the bound. For example, on a claw the center needs weight 2 while the three leaves can have weight 1.

The question extends [Ireland's Theorem 1.5](https://hexagonmath.org/2612.07336) for the unweighted game of [Mahoney, Puleo and West](https://arxiv.org/abs/1507.06513v2). See [the version of Ireland's paper consulted](https://github.com/dylanireland/slow-coloring-k-trees/blob/c88435031cfe20d1ff9ea1686033e8ff8d42e32e/paper.tex). These weighted questions were formulated in this project. There is no claim of settling a previously published weighted conjecture.

## Proof strategy

The key inequality assigns a budget $d(v)\ge w(v)$ large enough to cover every independent neighborhood after omitting one member. The game excess, after subtracting the weight of every vertex once, is at most the sum of $d(v)c(v)$ for any proper coloring by nonnegative integers. [Exchange.lean](Weighted/Exchange.lean) moves marked vertices across one boundary between color classes. [Levels.lean](Weighted/Levels.lean) assembles those exchanges into a reply to a whole mark. Taking $d=w$ proves sufficiency of the test. A violating induced star witnesses necessity.

In the absence of the three obstructions each claw center dominates every leaf. This lets us replace independent leaves simultaneously by disjoint independent sets with no edges between them. That proves the claimed weights work. Each weight is forced by a maximum independent neighborhood and the normalization.

### Statement guide

All declarations are in the namespace `Weighted`. The value and coloring sum are expressed in excess units. Thus color zero corresponds to the first round. The predicate `Clean` means exactly that no leaf of a claw has a neighbor outside the center's closed neighborhood. The predicate `Fan` records an independent set of neighbors and a spare neighbor that can be added to it.

| Declaration | Meaning |
| --- | --- |
| [has_value](Weighted/Value.lean) | The max-min recurrence has a value. |
| [unique_value](Weighted/Value.lean) | No two different values satisfy the recurrence. |
| [all_mark](Weighted/Bounds.lean) | Some proper coloring costs at most the optimal game excess. |
| [weighted_bound](Weighted/Bounds.lean) | With the stated local budgets, any proper coloring gives an upper bound. |
| [star_test](Weighted/Test.lean) | The induced-star test is necessary and sufficient. |
| [characterization](Weighted/Weights.lean) | The three forbidden five-vertex configurations characterize feasibility. |
| [canonical_works](Weighted/Weights.lean) | The canonical integer weights give hereditary equality on every feasible graph. |
| [linear_bound](Weighted/Degree.lean) | The canonical weights are at most max(1,n-2). |
| [formula](Weighted/Weights.lean) | The canonical weight is one less than the neighborhood independence number, floored at one. |
| [pointwise_minimal](Weighted/Degree.lean) | They are pointwise least among all admissible real weights at least one. |
| [unit_weights](Weighted/Weights.lean) | For unit weights, hereditary equality is equivalent to being claw-free. |
| [independent_queries](Weighted/Queries.lean) | For fixed weights the condition reduces to one weighted independent-set test per oriented edge. |

## Reproduction

With Git and [elan](https://lean-lang.org/install/) installed, run these commands at the top level.

```sh
lake exe cache get
lake build Weighted
lake env leanchecker --verbose Weighted
```

Lean 4.35.0 and Mathlib are pinned. Set `LEAN_NUM_THREADS=1` if memory is limited. The root module prints the dependencies on axioms. They are confined to `propext`, `Classical.choice`, and `Quot.sound`. There are no proof holes or native oracles in the solution. The stand-alone `Challenge.lean` contains twelve intentional statement holes for Comparator. A default `lake build` builds this separate target too and reports those warnings. No solution module imports it.

For optional, independent numerical tests, run `python verify.py` (Python 3.10+). It checks every labeled graph through five vertices with binary weights, the canonical choice and the label-order vector. The run includes 34,968 distinct graph-weight pairs. Add `--atlas` with the Python package `igraph==1.0.0` installed to run 3,326 more checks on the 1,253 graphs of the Read–Wilson atlas through seven vertices. The solver computes the game and fixed-coloring optima by separate recurrences on all induced positions.

The reduction to independent-set queries is proved in Lean. The polynomial running-time observation in Section 4 also invokes [Lozin and Milanič](https://doi.org/10.1016/j.jda.2008.04.001). Their algorithm is outside the formalization.

## Contributions and terms

Manas Agarwal directed the project. OpenAI Codex (GPT-6) formulated the weighted questions, developed the proofs, wrote the programs and Lean formalization, and drafted the paper. This is a research preprint. The formal checks establish the propositions encoded in Lean. They do not certify priority or constitute peer review.

The repository is distributed under [Apache 2.0](LICENSE). The manuscript in `paper/` is also available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The cited works retain their own terms.
