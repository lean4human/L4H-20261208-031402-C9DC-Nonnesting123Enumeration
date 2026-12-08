# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde–Luo Problem 1 on enumerating 123-avoiding nonnesting permutations

## Original statement

    For each $n\ge 0$, let $c_n(123)$ count words on $\{1,\ldots,n\}$ in which each letter occurs exactly twice. Require the word to be nonnesting, meaning it contains neither $1221$ nor $2112$ as a classical pattern. Also require it to avoid $123$, meaning there are no indices $i<j<k$ with $w_i<w_j<w_k$.
    
    Find an expression for $c_n(123)$. The Lean target verifies Eric Cowan's formula for the ordinary generating function $C(z)=\sum_{n\ge0}c_n(123)z^n$:
    
    $$
    C(z)=1+\frac{z(1+U)}{2-z(1+U)(1+V)},\qquad
    U=1+3z+zU^2,\qquad V=1+zV^2.
    $$
    
    Here $U,V\in\mathbb{Q}[[z]]$ are the branches with $U(0)=V(0)=1$. The empty word gives $c_0(123)=1$. The question in §4 asks for the expression, and Cowan's Theorem 1.1 supplies the displayed formula.

## Source or original work

    Sergi Elizalde and Amya Luo, Pattern avoidance in nonnesting permutations, arXiv:2412.00336v6 (2026), §4, Problem 1, p. 36 in the journal layout. DOI 10.46298/dmtcs.14885.

## Definitions and assumptions

    Patterns use subsequences in relative order, with equality preserved and no adjacency requirement. Nonnesting forbids arcs $(i,l)$ and $(j,k)$ with $i<j<k<l$. The noncrossing condition instead forbids $(i,k)$ and $(j,l)$. Lean uses zero-based indices and letters. The formula is verified over $\mathbb{Q}[[z]]$ by clearing a denominator with constant term $2$.
