# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Origin Multiplicity for Antisymmetric Spectral Invariants

## Original statement

    For each integer $q>3$, put $m=\lfloor q/2\rfloor$ and $R=\mathbb C[u_1,\ldots,u_m]$. Take the reflection-antisymmetric potential $U$ on the $q$-cycle to be
    $$
    U=\begin{cases}
    (u_1,\ldots,u_m,-u_m,\ldots,-u_1), & q=2m,\\
    (u_1,\ldots,u_m,0,-u_m,\ldots,-u_1), & q=2m+1.
    \end{cases}
    $$
    Let $L_U$ be the Floquet matrix at parameter one. Its diagonal is $U$, its entries between cyclically adjacent sites are one, and its remaining entries are zero. Let $L_0$ be the same matrix with zero potential, and let $\mathrm{Id}_q$ be the identity matrix of size $q$. Define
    $$
    \zeta_U(\lambda)=\det(L_U-\lambda\mathrm{Id}_q)-\det(L_0-\lambda\mathrm{Id}_q),\qquad
    p'_k=(-1)^{q+k}[\lambda^{q-2k}]\zeta_U(\lambda)\quad(1\le k\le m),
    $$
    where brackets extract the indicated coefficient. Let $I'=(p'_1,\ldots,p'_m)\subset R$, and let $\overline{\mathfrak m}$ be the image of $(u_1,\ldots,u_m)$ in $R/I'$. The origin multiplicity conjecture asserts that for every such $q$,
    $$
    \dim_{\mathbb C}\!\left((R/I')_{\overline{\mathfrak m}}\right)=2^{\lfloor q/2\rfloor}.
    $$

## Source or original work

    Matthew Faust, Leo Friedman, Gavin O’Malley, Rolando Ramos, and Aaryan Sharma. Algebraic Properties of the Ideal of Spectral Invariants for the Discrete Laplacian. arXiv preprint, February 2026. Section Five, last sentence of Conjecture Three, page eleven.

## Definitions and assumptions

    The period $q$ is a prescribed period and may be a multiple of the least period. The scheme is defined by the ideal $I'$ itself. Corollary Four dot Seven gives dimension zero, so the local algebra at the origin is finite-dimensional and its complex vector-space dimension is the scheme multiplicity.

## Source attribution

Authors: Matthew Faust, Leo Friedman, Gavin O’Malley, Rolando Ramos, Aaryan Sharma

Location: Section Five, last sentence of Conjecture Three, page eleven

Faust, Friedman, O’Malley, Ramos, and Sharma proposed the formula in the last sentence of Conjecture Three. Their Table Two reports symbolic computations of the origin multiplicity for the periods displayed.

Previous manuscript commit: `4770b8a89115654a29bff3d11296155159e6c43e`

## 中文题面

对每个整数 $q>3$，令 $m=\lfloor q/2\rfloor$，$R=\mathbb C[u_1,\ldots,u_m]$。在 $q$ 个顶点组成的环上，取关于反射反对称的势 $U$ 为
$$
U=\begin{cases}
(u_1,\ldots,u_m,-u_m,\ldots,-u_1), & q=2m,\\
(u_1,\ldots,u_m,0,-u_m,\ldots,-u_1), & q=2m+1.
\end{cases}
$$
令 $L_U$ 为 Floquet 参数取一时的矩阵，其对角线为 $U$，环上相邻顶点对应的矩阵元为一，其余矩阵元为零。令 $L_0$ 为零势对应的矩阵，$\mathrm{Id}_q$ 为 $q$ 阶单位矩阵。定义
$$
\zeta_U(\lambda)=\det(L_U-\lambda\mathrm{Id}_q)-\det(L_0-\lambda\mathrm{Id}_q),\qquad
p'_k=(-1)^{q+k}[\lambda^{q-2k}]\zeta_U(\lambda)\quad(1\le k\le m),
$$
其中方括号表示取相应幂次的系数。令 $I'=(p'_1,\ldots,p'_m)\subset R$，并令 $\overline{\mathfrak m}$ 为 $(u_1,\ldots,u_m)$ 在 $R/I'$ 中的像。原点重数猜想断言，对上述每个 $q$，均有
$$
\dim_{\mathbb C}\!\left((R/I')_{\overline{\mathfrak m}}\right)=2^{\lfloor q/2\rfloor}.
$$
