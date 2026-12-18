# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Altizio’s limit for the minimum normalized geometric sum on a disk

## Original statement

    Prove that the minimum of the modulus of the normalized sum converges to $2\pi$ as $n$ tends to infinity through the positive integers.
    
    $$
    \lim_{n\to\infty}\min_{z\in\mathcal{B}}\left|\frac{G_n(z)}{z}\right|=2\pi.
    $$

## Source or original work

    David Altizio, Zeros of Stern polynomials in the complex plane, arXiv:2511.03847v1 (2025). Section 4.3, Remark 4, printed and PDF page 20. The sentence reporting the numerical prediction for the minimum.

## Definitions and assumptions

    Let $n$ be a positive integer and let $\mathcal{B}=\{z\in\mathbb{C}:|z-2|\le 1\}$. Write $G_n(z)=\sum_{k=0}^{n-1}z^k=1+z+\cdots+z^{n-1}$, denoted $(z)_n$ in the paper, with $G_n(1)=n$. The disk is nonempty and compact, and $|z|\ge 1$ on the disk, so the modulus of the quotient is continuous there and attains its minimum.
