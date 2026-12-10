# Finite groups with compatible normal series are compatible

Zirun Nie · Qiuzhen College, Tsinghua University · 10 December 2026 · Version 1.0

[Read the paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/compatible-normal-series/) · [TeX source](paper.tex)

## Do compatible normal series imply that finite groups are quotients of one finite group by isomorphic normal subgroups?

The sufficient implication of Ding and Verret's Conjecture 1.1 holds for all finite groups. A whole finite list with the same ordered normal-series factors has one finite witness with mutually isomorphic kernels. No condition on the actions on the factors or the splitting of the extensions is required.

The extension-lifting theorem resolves Example 6.30 in Ding and Verret's Journal of Algebra paper. Together with their earlier necessity theorem it gives a complete classification for pairs with no abelian composition factors. In particular, the new sufficient theorem also gives one witness for all supersolvable groups of any prescribed order.

A modular homomorphism-count theorem detects the multiplicity of a cyclic order-p direct factor modulo the order of p in the units modulo a different prime r. For Kourovka Problem 20.21 this excludes every witness for C12 and A4 whose Sylow 2-subgroup has class at most two and exponent at most four. General necessity and the full Kourovka question remain open.

## 有限群有因子依次同构的正规列，就一定是同一个有限群模掉同构正规子群所得的商群吗？

Ding 和 Verret 猜想，两个有限群兼容恰好等价于存在因子逐层同构的正规列。本文证明整个充分性方向，并对任意有限多个群同时构造共同见证。原论文例 6.30 的两个群由此确定兼容。结合前人已证的必要性，还得到所有无阿贝尔合成因子的有限群的充要判准。对于 Kourovka 问题 20.21，另证明幂零类至多二、指数至多四的 Sylow 2 子群无法产生见证。该原题的一般情形仍开放。

## Earlier results and problem sources

Ding and Verret's Corollary 6.23 requires additional automorphism conditions and their Example 6.30 is outside those conditions. Their earlier Theorem 5.6 proves necessity when there are no abelian composition factors. Loo excludes central intersection in the cyclic-versus-alternating problem. The present lift applies to arbitrary extensions by isomorphic abstract kernels and gives sufficiency without those conditions. [Ding–Verret conjecture and Example 6.30](https://arxiv.org/abs/2509.17330) · [Journal of Algebra version](https://doi.org/10.1016/j.jalgebra.2026.02.016) · [Earlier necessary conditions](https://arxiv.org/abs/2501.08529) · [Kourovka Notebook, Problem 20.21](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf) · [Loo's central-intersection result](https://github.com/seekerPrice/verret-kourovka-2021-stage1).

## Verification

A standalone exact computation constructs the 4096-element witness for nonsplit extensions C8 and Q8, verifies the two quotient maps on all 8192 generator transitions and the kernel identification using all 5120 Schreier edges. A nonabelian test group distinguishes targets that agree on all cyclic probes modulo three. The general theorems have written proofs. Independent peer review and Lean certification are pending. [Verification code](verify.py) · [Recorded output](verification.txt).

PDF SHA-256 `d6fbbf51e88d207db5fb737f9bc47defbc0bb2bb9bde47d7e6b2c9fecd80fd20`.

## Citation

Zirun Nie. Finite groups with compatible normal series are compatible. Preprint, version 1.0, 10 December 2026. https://ghoulrabbit.github.io/compatible-normal-series/
