# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gamma positivity of graphical zonotope Ehrhart numerators

## Original statement

    For every finite simple graph $G$, is the Ehrhart numerator $h_G^*(z)$ of its graphical zonotope gamma-positive? With $s=\deg h_G^*$, this means that there are nonnegative integers $\gamma_0,\ldots,\gamma_{\lfloor s/2\rfloor}$ such that
    $$h_G^*(z)=\sum_{i=0}^{\lfloor s/2\rfloor}\gamma_i z^i(1+z)^{s-2i}.$$

## Source or original work

    Xinru Jiang and Yangbiao Zhou, Ehrhart numerators of graphical zonotopes, arXiv:2612.14165v1, 2026. Section 4, Problem 4, printed page 22, gamma-positivity subquestion.

## Definitions and assumptions

    For $G=(V,E)$, let $e_v$ be the standard coordinate vector at $v$ and take $Z_G=\sum_{\{u,v\}\in E}[e_u,e_v]$, with $Z_G=\{0\}$ when $E$ is empty. Write $c(G)$ for the number of connected components and $r=|V|-c(G)$ for the dimension of $Z_G$. The Ehrhart numerator is defined by
    $$\sum_{t\ge 0}|tZ_G\cap\mathbb{Z}^{V}|z^t=\frac{h_G^*(z)}{(1-z)^{r+1}}.$$
    Each basis polynomial in the displayed gamma expansion satisfies the palindromic identity with respect to $s$. The coefficients of this expansion are integers whenever an integral polynomial admits the expansion, as follows by comparing coefficients in increasing degree.
