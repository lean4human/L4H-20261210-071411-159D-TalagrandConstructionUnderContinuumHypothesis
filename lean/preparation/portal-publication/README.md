# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Talagrand’s construction under the continuum hypothesis (Kania–Kąkol, Problem 8.2)

## Original statement

    Does the continuum hypothesis imply that there is a realization of Talagrand's construction as in Theorem A of Kania and Kąkol, with final compactum $T$ that has no pair of disjoint, closed, nonmetrizable, homeomorphic subspaces and fails the two-disjoint-copies property (2DCP)?
    
    The realization uses compact stages $K_\alpha\subseteq\{0,1\}^\alpha$ for $\omega\leq\alpha\leq\omega_1$, with $K_\omega=\{0,1\}^{\omega}$ and surjective coordinate restrictions. Each stage below $\omega_1$ is compact, Hausdorff, zero-dimensional and metrizable. For each $\omega\leq\alpha<\omega_1$, closed sets $Y_\alpha,Z_\alpha$ cover $K_\alpha$ and $K_{\alpha+1}=(Y_\alpha\times\{0\})\cup(Z_\alpha\times\{1\})$. At limit stages the carrier is the set of compatible threads, including at $T=K_{\omega_1}$.
    
    Use the exhaustive clopen and signed-measure enumerations and a cofinal schedule from §2. The enumerated signed measures have total variation one, are supported on their scheduled clopen sets, and have positive Jordan mass at least $1/2$. Retain the bookkeeping conditions (A)–(G) of §4. In (F), every sequence of regular norm-preserving signed lifts converges weak-star along $J(\theta,\delta,\alpha)$ at the eligible proper stages. In (G), every sequence of norm-one signed lifts of the scheduled measures has infinitely many evaluations at least $1/6$ and infinitely many equal to zero on the new-coordinate cylinder.
    
    Here 2DCP means that there is a sequence $(T_n)_{n\in\mathbb{N}}$ of nonempty compact subsets of $T$ such that each $T_n$ contains two disjoint copies of $T_{n+1}$. As in Theorem B, the same $T$ has no nontrivial convergent sequence and contains no copy of $\beta\mathbb{N}$. The real Banach space $C(T)$ is Grothendieck, and the entire weak-star unit ball of $C(T)^*$ contains no copy of $\beta\mathbb{N}$.

## Source or original work

    Tomasz Kania and Jerzy Kąkol, Talagrand compacta, 2DCP, and pointwise quotients, arXiv:2607.06808v2 (10 July 2026), DOI 10.48550/arXiv.2607.06808. §8, Problem 8.2, p. 19. Theorem A and Theorem B are on p. 2. The inverse system and conditions (A)–(G) are in §2, pp. 5–6, and §4, pp. 10–11.

## Definitions and assumptions

    Assume the continuum hypothesis $2^{\aleph_0}=\aleph_1$. Use real regular signed Borel measures and the inherited cube and subspace topologies.
