# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite groups that embed in exponential multiple Riordan groups

## Original statement

    Prove that a finite group $H$ admits an injective group homomorphism into $\mathrm{EMR}_{\ell}$ if and only if $H$ is abelian and $\operatorname{rank}(H)\le \ell+1$. Here $\operatorname{rank}(H)$ is the minimum size of a generating set of $H$.

## Source or original work

    Tian-Xiao He. Exponential Double and Multiple Riordan Arrays as Fiber Products. arXiv:2611.17748v1, 2026. Page 27, Question 6.2, third subquestion.

## Definitions and assumptions

    Work over $\mathbb C$ and let $\ell\ge 2$ be an integer. An element of $\mathrm{EMR}_{\ell}$ has a block for each residue $0\le r<\ell$, with row and column indices $\ell n+r$ and $\ell k+r$ for $n,k\ge 0$. The weights in block $r$ are $w_{r,n}=(\ell n+r)!$. In the symbol coordinates of Theorem 4.2, block $r$ has symbols $(G_r,F)$ and its entry at these indices is
    $$
    \frac{w_{r,n}}{w_{r,k}}[x^n]\bigl(G_r(x)F(x)^k\bigr).
    $$
    Entries between distinct residue classes are zero. The formal series satisfy $G_r(0)\ne 0$ for every $r$, $F(0)=0$, and $[x]F(x)\ne 0$. All blocks share the substitution series $F$. Multiplication in each block is $(G,F)(B,J)=(G\,B(F),J(F))$.
