# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Frasser’s automorphism classification problem for expanded flag graphs

## Original statement

    Prove that each automorphism of $G_K(\mathcal D)$ has a unique description by a design automorphism $(s,t)$ and a family $(\sigma_p)_{p\in P}$ of permutations of $[K]$. The specified action sends a point copy $(p,i)$ to $(s(p),\sigma_p(i))$ and a flag $(p,B)$ to $(s(p),t(B))$. Every such choice gives a graph automorphism. Prove that composing $(s,t,(\sigma_p))$ after $(s',t',(\tau_p))$ gives the data
    $$\bigl(s\circ s',\,t\circ t',\,(\sigma_{s'(p)}\circ\tau_p)_{p\in P}\bigr).$$
    In particular, the identity coordinate permutations give a homomorphic lift of every design automorphism. The kernel of the projection onto the design automorphism group is $\prod_{p\in P}\operatorname{Sym}([K])$, which is trivial for $K=1$.

## Source or original work

    Carlos E. Frasser, From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs, arXiv:2612.17499v1 (2026), §6.5, Problem 3, printed page 21.

## Definitions and assumptions

    Let $\mathcal D=(P,\mathcal B,I)$ be a finite symmetric $2\!-\!(v,k,1)$ design with $3\le k<v$. There are $v$ points and $v$ blocks, each block contains $k$ points, each point lies in $k$ blocks, and each pair of distinct points lies in a unique common block. Fix any integer $K\ge 1$ and write $[K]=\{1,\ldots,K\}$. The graph $G_K(\mathcal D)$ has vertex set $(P\times[K])\sqcup\{(p,B)\in P\times\mathcal B:I(p,B)\}$. Two distinct point copies are adjacent exactly when their points agree. Two distinct flags are adjacent exactly when their blocks agree. A point copy and a flag are adjacent exactly when their points agree. A design automorphism is a pair $(s,t)$ of permutations of $P$ and $\mathcal B$ satisfying $I(s(p),t(B))\iff I(p,B)$.
