# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ballot–Kimberling–Moses conjecture for the double-root polynomial tree (Table 5)

## Original statement

    The generation sizes of the polynomial-form tree $T((x-1)^2)$ eventually obey the recurrence in Table 5. More precisely, there exists a natural number $N\ge 3$ such that for every natural number $n\ge N$,
    
    $$G_n=3G_{n-1}-3G_{n-2}+G_{n-3}.$$
    
    The recurrence arithmetic is over $\mathbb Z$.

## Source or original work

    Christian Ballot, Clark Kimberling and Peter J. C. Moses, Linear Recurrences Originating From Polynomial Trees, The Fibonacci Quarterly 55(5), 15–27 (December 2017). DOI 10.1080/00150517.2017.12427731. §5, printed p. 23 (PDF p. 9), opening paragraph on eventual recurrences and the Table 5 row for $q(x)=x^2-2x+1$, with coefficients $(3,-3,1)$.

## Definitions and assumptions

    Fix $q(x)=x^2-2x+1$. Start at the zero polynomial in $\mathbb Z[x]$. At each step replace the current label $p$ by the remainder of either $p+1$ or $xp$ on division by the monic polynomial $q$.
    
    Let $S_n$ be the set of distinct labels reachable in at most $n$ steps. The zeroth generation is $g(0)=\{0\}$, and $g(n+1)=S_{n+1}\setminus S_n$ for each $n\in\mathbb N$. Write $G_n=|g(n)|$.
