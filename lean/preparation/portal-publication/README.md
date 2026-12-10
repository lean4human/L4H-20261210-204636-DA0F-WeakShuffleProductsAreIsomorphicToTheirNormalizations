# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mammez’s weak shuffle normalization conjecture

## Original statement

    Apply the word recursion in the assumptions with the normalized coefficients $g_1,g_2$ to obtain the product $\star_{\mathrm n}$. For an ordered pair $(a,b)$ of distinct letters, if $f_1(a,b)\notin\{0,1\}$, set $g_1(a,b)=1$. Otherwise, if $f_1(b,a)\notin\{0,1\}$, set $g_1(a,b)=0$. In the remaining case, set $g_1(a,b)=f_1(a,b)$. For distinct letters, set $g_2(a,b)=g_1(b,a)$. On the diagonal, set $g_i(a,a)=f_i(a,a)$ for each $i\in\{1,2\}$.
    
    For every such field, countable alphabet and weak shuffle product, does there exist a $K$-linear bijection $\Phi\colon K\langle X\rangle\to K\langle X\rangle$ that fixes the unit, $\Phi(1)=1$, and satisfies the following identity?
    
    $$
    \Phi(x\star y)=\Phi(x)\star_{\mathrm n}\Phi(y)\qquad(x,y\in K\langle X\rangle)
    $$

## Source or original work

    Cécile Mammez, Weak stuffle algebras, arXiv:2003.09142v3 (4 May 2021), Definition 7 (p. 4), Definition 9 (p. 5), Proposition 13 (pp. 9–10), and Conjecture 14 (p. 10). Mammez writes, “Proposition 13 is still true for any countable alphabet.”

## Definitions and assumptions

    Let $K$ be a field of characteristic zero and $X$ a nonempty alphabet that is finite or countably infinite. Let $K\langle X\rangle$ be the vector space with the finite words in $X$ as a basis. Write $1$ for the empty word. Let $f_1,f_2\colon X\times X\to K$. The weak shuffle product $\star$ is the bilinear extension of the following word product. For every word $w$, set $1\star w=w\star 1=w$. For letters $a,b$ and words $u,v$, set
    $$
    (au)\star(bv)=f_1(a,b)\,a\bigl(u\star(bv)\bigr)+f_2(a,b)\,b\bigl((au)\star v\bigr)
    $$
    where prefixing extends linearly. Assume $\star$ is associative and commutative.
