# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact weak limited augmented Zarankiewicz numbers in three small cases

## Original statement

    Determine the three exact values
    $$z_{wL}(5,3),\qquad z_{wL}(6,3),\qquad z_{wL}(15,6).$$
    Here $z_{wL}(m,n)$ is the largest total number $|E_1|+|E_2|$ of edges of a weakly admissible limited augmented bipartite graph with $m$ row vertices and $n$ column vertices.
    
    For each of the three dimensions, give a numerical value, exhibit a weakly admissible limited graph attaining it, and prove that every weakly admissible limited graph of that dimension has at most that many edges. The paper establishes the lower bounds $10$, $12$, and $44$, respectively.
    
    The Lean target expresses these three exact-value specifications with natural number witnesses. For each witness it requires attainment and a universal upper bound over the entire admissible class. An answer must identify the three numbers explicitly.

## Source or original work

    Liqun Qi, Chunfeng Cui, and Yi Xu. A Weak Condition for Limited Augmented Zarankiewicz Numbers. Preprint version four, 2026. Section Nine, Open Problem Four, page thirty-three, for the three explicitly named dimensions.

## Definitions and assumptions

    Take row and column vertex sets $S=[m]$ and $T=[n]$, with $m\ge n\ge 2$. A cell is an element of $S\times T$. A one-edge is a cell in $E_1$. A two-edge in $E_2$ has two distinct half-cells $(i,j)$ and $(k,l)$, and is nondegenerate when $i\ne k$ and $j\ne l$. Two-edges sharing a row or sharing a column internally are allowed. A cell is occupied if it is a one-edge or a half of some two-edge.
    
    - **Simplicity.** The halves of two-edges are disjoint from $E_1$, and distinct two-edges have disjoint halves.
    - **Four-cycle freeness and limitedness.** There are no two distinct rows and two distinct columns whose four cells all lie in $E_1$. The set $E_1$ has maximum cardinality among all four-cycle-free one-edge sets on $S\times T$, so $|E_1|=z(m,n)$.
    - **Dependencies.** The opposite cells of a nondegenerate two-edge $e$ with halves $(i,j)$ and $(k,l)$ are $(i,l)$ and $(k,j)$. There is an arc $e\to f$ between distinct nondegenerate two-edges when both opposite cells of $e$ are occupied and at least one is a half of $f$. Every directed cycle must be of length two with complementary edges, whose halves are exactly each other's opposite cells.
    - **Opposite one-edges.** A nondegenerate two-edge cannot have both opposite cells in $E_1$.
    - **Vertex-disjoint pairs.** For an edge $e$, let $S(e)$ and $T(e)$ be its incident rows and columns. If $e$ and $f$ share neither a row nor a column and at least one is a two-edge, at least one cell in $(S(e)\times T(f))\cup(S(f)\times T(e))$ must be unoccupied.
