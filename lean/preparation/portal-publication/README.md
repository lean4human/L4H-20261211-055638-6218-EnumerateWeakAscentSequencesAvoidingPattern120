# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Enumerating weak ascent sequences that avoid pattern 120

## Original statement

    Let $w_{120}(n)$ be the number of weak ascent sequences of length $n$ that avoid the pattern $120$. Enumerate $w_{120}(n)$ for every nonnegative integer $n$.
    
    The registered formulation asks for a proof that $w_{120}(0)=1$ and that $w_{120}(n+1)=F(n,1,0,\{0\})$ for every $n\ge 0$, with $F$ given by the following recurrence. For nonnegative integers $r,h,\ell$ and a finite set $S\subseteq\mathbb{N}$, set $F(0,h,\ell,S)=1$. Use the formulas below, where $\mathbf{1}_{\ell\le a}$ is $1$ when $\ell\le a$ and $0$ otherwise.
    
    $$
    b(S,a)=\max\bigl(\{0\}\cup\{s\in S:s<a\}\bigr),\qquad
    S_a=\{s-b(S,a):s\in S\cup\{a\},\ s\ge b(S,a)\}.
    $$
    
    $$
    F(r+1,h,\ell,S)
    =\sum_{a=0}^{h}F\bigl(r,h-b(S,a)+\mathbf{1}_{\ell\le a},a-b(S,a),S_a\bigr).
    $$

## Source or original work

    Beáta Bényi, Toufik Mansour, and José L. Ramírez. Pattern Avoidance in Weak Ascent Sequences. Discrete Mathematics & Theoretical Computer Science, volume twenty-six, issue one, article two, 2024. Opening paragraph and the row for the pattern one two zero in Table Two, Section Three, page fifteen. The definitions are in Section One, pages one and two.

## Definitions and assumptions

    For $n\ge 1$, a weak ascent sequence is a word $x_1\cdots x_n$ over the nonnegative integers with $x_1=0$ and the following bound.
    
    $$
    x_i\le 1+\bigl|\{j:1\le j<i-1,\ x_j\le x_{j+1}\}\bigr|
    \qquad(2\le i\le n).
    $$
    
    The empty word is included at length zero. A word avoids $120$ if there are no indices $1\le i<j<k\le n$ with $x_k<x_i<x_j$.

## Source attribution

Authors: Beáta Bényi, Toufik Mansour, José L. Ramírez

Location: Opening paragraph and the row for the pattern one two zero in Table Two, Section Three, page fifteen. The definitions are in Section One, pages one and two.

Bényi, Mansour, and Ramírez posed the enumeration question and tabulated the first ten positive lengths. The recurrence in the registered formulation is derived for this submission.

Previous manuscript commit: `ef19a1d48a2dcf20bcbb02d15a0da4ca31f7edf0`

## 中文题面

设 $w_{120}(n)$ 为长度 $n$ 且规避模式 $120$ 的弱上升序列数。对每个非负整数 $n$，求 $w_{120}(n)$。

登记的命题要求证明 $w_{120}(0)=1$，并且对每个 $n\ge 0$ 都有 $w_{120}(n+1)=F(n,1,0,\{0\})$。递推函数 $F$ 的参数为非负整数 $r,h,\ell$ 和有限集合 $S\subseteq\mathbb{N}$，初值为 $F(0,h,\ell,S)=1$。下列公式中，$\ell\le a$ 时 $\mathbf{1}_{\ell\le a}$ 为 $1$，其余情形为 $0$。

$$
b(S,a)=\max\bigl(\{0\}\cup\{s\in S:s<a\}\bigr),\qquad
S_a=\{s-b(S,a):s\in S\cup\{a\},\ s\ge b(S,a)\}.
$$

$$
F(r+1,h,\ell,S)
=\sum_{a=0}^{h}F\bigl(r,h-b(S,a)+\mathbf{1}_{\ell\le a},a-b(S,a),S_a\bigr).
$$
