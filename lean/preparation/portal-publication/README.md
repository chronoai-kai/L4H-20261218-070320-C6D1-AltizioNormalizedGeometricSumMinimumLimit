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

## Source attribution

Authors: David Altizio

Location: Zeros of Stern polynomials in the complex plane, arXiv:2511.03847v1, Section 4.3, Remark 4, printed and PDF page 20. The sentence beginning “numerical evidence suggests”.

David Altizio stated the asymptotic prediction in 2025. Trureturing contributors formalized the unnormalized uniform lower bound recorded in 8E5C and the classification of lengths five, six, and seven recorded in 822D.

Previous manuscript commit: `bbbfb4d60b4d39fa1877e14ba114d1abb7bbb33e`

## 中文题名

Altizio 关于闭圆盘上归一化几何和模长的最小值极限

## 中文题面

证明当 $n$ 遍历正整数趋向无穷时，归一化几何和的模长在闭圆盘上的最小值趋于 $2\pi$。

$$
\lim_{n\to\infty}\min_{z\in\mathcal{B}}\left|\frac{G_n(z)}{z}\right|=2\pi.
$$

## 中文假设

设 $n$ 为正整数，且 $\mathcal{B}=\{z\in\mathbb{C}:|z-2|\le 1\}$。记 $G_n(z)=\sum_{k=0}^{n-1}z^k=1+z+\cdots+z^{n-1}$，原文记作 $(z)_n$，并有 $G_n(1)=n$。该闭圆盘非空且紧致，其中每个 $z$ 都满足 $|z|\ge 1$，因此商的模长在圆盘上连续，且最小值可以取到。

## 中文来源说明

David Altizio，《复平面上的 Stern 多项式零点》，arXiv:2511.03847v1（2025 年）。第 4.3 节评注 4，印刷页和 PDF 页均为第 20 页。所引句子根据数值证据预测最小值的极限。
