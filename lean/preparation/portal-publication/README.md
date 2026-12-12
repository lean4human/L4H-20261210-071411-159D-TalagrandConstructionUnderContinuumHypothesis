# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Talagrand’s construction under the continuum hypothesis (Kania–Kąkol, Problem 8.2)

## Original statement

    Does the continuum hypothesis imply that there is a realization of Talagrand's construction as in Theorem A of Kania and Kąkol, with final compactum $T$ that has no pair of disjoint, closed, nonmetrizable, homeomorphic subspaces and fails the two-disjoint-copies property (2DCP)?
    
    The realization uses compact stages $K_\alpha\subseteq\{0,1\}^\alpha$ for $\omega\leq\alpha\leq\omega_1$, with $K_\omega=\{0,1\}^{\omega}$ and surjective coordinate restrictions. Each stage below $\omega_1$ is compact, Hausdorff, zero-dimensional and metrizable. For each $\omega\leq\alpha<\omega_1$, closed sets $Y_\alpha,Z_\alpha$ cover $K_\alpha$ and $K_{\alpha+1}=(Y_\alpha\times\{0\})\cup(Z_\alpha\times\{1\})$. At limit stages the carrier is the set of compatible threads, including at $T=K_{\omega_1}$.
    
    Use the exhaustive clopen and signed-measure enumerations and a cofinal schedule from §2. The enumerated signed measures have total variation one, are supported on their scheduled clopen sets, and have positive Jordan mass at least $1/2$. Retain the bookkeeping conditions (A)–(G) of §4. In (F), every sequence of regular norm-preserving signed lifts converges weak-star along $J(\theta,\delta,\alpha)$ at the eligible proper stages. In (G), at the successor of stage $\alpha$, every sequence of norm-one signed lifts of the scheduled measures has infinitely many evaluations at least $1/6$ and infinitely many equal to zero on the cylinder $Z_\alpha\times\{1\}$, where the new coordinate equals one.
    
    Here 2DCP means that there is a sequence $(T_n)_{n\in\mathbb{N}}$ of nonempty compact subsets of $T$ such that each $T_n$ contains two disjoint copies of $T_{n+1}$. As in Theorem B, the same $T$ has no nontrivial convergent sequence and contains no copy of $\beta\mathbb{N}$. The real Banach space $C(T)$ is Grothendieck, and the entire weak-star unit ball of $C(T)^*$ contains no copy of $\beta\mathbb{N}$.

## Source or original work

    Tomasz Kania and Jerzy Kąkol, Talagrand compacta, 2DCP, and pointwise quotients, arXiv:2607.06808v2 (10 July 2026), DOI 10.48550/arXiv.2607.06808. §8, Problem 8.2, p. 19. Theorem A and Theorem B are on p. 2. The inverse system and conditions (A)–(G) are in §2, pp. 5–6, and §4, pp. 10–11.

## Definitions and assumptions

    Assume the continuum hypothesis $2^{\aleph_0}=\aleph_1$. Use real regular signed Borel measures and the inherited cube and subspace topologies.

## Source attribution

Authors: Tomasz Kania, Jerzy Kąkol

Location: §8, Problem 8.2, p. 19. Theorem A and Theorem B are on p. 2. The inverse system and conditions (A)–(G) are in §2, pp. 5–6, and §4, pp. 10–11.

Kania and Kąkol pose Problem 8.2 and prove Theorems A and B under Jensen’s diamond on a stationary co-stationary set. The cited TrureTuring theorem realizes the signed Talagrand scheme under CH and proves the joint topological and analytic conclusions on its limit.

Previous manuscript commit: `e260208981186361193039028e20952c7bef5d1d`

## 中文题面

连续统假设是否足以实现 Kania 与 Kąkol 定理 A 中的 Talagrand 构造，使最终紧空间 $T$ 的任意两个互不相交的不可度量化闭子空间都不同胚，并且 $T$ 不具有双不交副本性质（2DCP）？

该构造使用紧空间 $K_\alpha\subseteq\{0,1\}^\alpha$ 作为各阶段，其中 $\omega\leq\alpha\leq\omega_1$，$K_\omega=\{0,1\}^{\omega}$，连接映射为满的坐标限制映射。在 $\omega_1$ 之前，各阶段均为紧 Hausdorff、零维且可度量化的空间。对每个 $\omega\leq\alpha<\omega_1$，取覆盖 $K_\alpha$ 的两个闭集 $Y_\alpha,Z_\alpha$，使 $K_{\alpha+1}=(Y_\alpha\times\{0\})\cup(Z_\alpha\times\{1\})$。在极限阶段取所有相容线程组成的空间，最终空间为 $T=K_{\omega_1}$。

采用第 2 节的穷尽式开闭集枚举、有符号测度枚举和共尾调度。枚举中的有符号测度总变差为一，集中在调度指定的开闭支撑上，Jordan 分解的正部分质量至少为 $1/2$。保留第 4 节的条件 (A)–(G)。按 (F)，在适用的真阶段，每个保范数的正则有符号提升序列沿 $J(\theta,\delta,\alpha)$ 弱星收敛。按 (G)，在阶段 $\alpha$ 的后继阶段，被调度测度的每个范数为一的有符号提升序列在新坐标等于一的柱集 $Z_\alpha\times\{1\}$ 上，有无穷多项取值至少为 $1/6$，也有无穷多项取值等于零。

具有 2DCP 是指存在由 $T$ 的非空紧子集组成的序列 $(T_n)_{n\in\mathbb{N}}$，使每个 $T_n$ 包含两个互不相交且各自与 $T_{n+1}$ 同胚的子集。按定理 B，同一个 $T$ 没有非平凡收敛序列，也不包含 $\beta\mathbb{N}$ 的拓扑副本。实 Banach 空间 $C(T)$ 具有 Grothendieck 性质，且 $C(T)^*$ 的整个弱星单位球不包含 $\beta\mathbb{N}$ 的拓扑副本。

## 中文假设

假设连续统假设 $2^{\aleph_0}=\aleph_1$。所用测度为实值正则有符号 Borel 测度，各空间采用相应的立方体拓扑和子空间拓扑。
