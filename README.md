# Finite groups with compatible normal series are compatible

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 12 December 2026 · [Original preprint, 10 December 2026](https://github.com/GhoulRabbit/compatible-normal-series/tree/1040ec9efcbebc232367c152b5d94f0dbd427670)

[Read the paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/compatible-normal-series/) · [TeX source](paper.tex)

## Version 2

For a family of finite groups with matching normal factors, one finite group surjects onto each member with mutually isomorphic kernels. The construction uses only finite paths, matches any prescribed isomorphism of the previous kernels and gives a profinite version for inverse sequences. The minimum order for the entire abelian family of order N is the product of p^(n(n+1)/2) over the exact prime powers p^n in N. For all groups of order p^3 the minimum is 64 at p = 2 and p^7 at odd primes. A fixed-group obstruction and 97,083 kernel tests show that every possible witness for C12 and A4 has order divisible by 24,576.

The new finite proof of Ding and Verret’s Conjecture 1.1 in the sufficient direction starts with a graph on the previous witness. A path records its endpoint and the products of its edge colours. Matching the colours lifts a prescribed kernel isomorphism. Section 2 also proves the conclusion for inverse sequences of finite groups.

第二版用有限路径直接构造共同见证，并保留事先指定的核同构。主定理的 Lean 证明从实际正规子群列出发。全文另求出同阶全部阿贝尔群的最小共同见证阶，以及全部 p³ 阶群的最小共同见证阶。对 Kourovka 20.21，若 C₁₂ 和 A₄ 有共同见证，则 24576 整除其阶。一般必要性和这对群的兼容性仍是开放问题。

## Compatible normal series and common finite group extensions

Do compatible normal series imply that finite groups are quotients of one finite group by isomorphic normal subgroups?

The sufficient implication of Ding and Verret's Conjecture 1.1 holds for all finite groups. A whole finite list with the same ordered normal-series factors has one finite witness with mutually isomorphic kernels. No condition on the actions on the factors or the splitting of the extensions is required.

The extension-lifting theorem resolves Example 6.30 in Ding and Verret's Journal of Algebra paper. Together with their earlier necessity theorem it gives a complete classification for pairs with no abelian composition factors. In particular, the new sufficient theorem also gives one witness for all supersolvable groups of any prescribed order.

A modular homomorphism-count theorem detects the multiplicity of a cyclic order-p direct factor modulo the order of p in the units modulo a different prime r. For Kourovka Problem 20.21 this excludes every witness for C12 and A4 whose Sylow 2-subgroup has class at most two and exponent at most four. General necessity and the full Kourovka question remain open.

## 相容正规列与有限群的共同扩张

有限群有因子依次同构的正规列，就一定是同一个有限群模掉同构正规子群所得的商群吗？

Ding 和 Verret 猜想，两个有限群兼容恰好等价于存在因子逐层同构的正规列。本文证明整个充分性方向，并对任意有限多个群同时构造共同见证。原论文例 6.30 的两个群由此确定兼容。结合前人已证的必要性，还得到所有无阿贝尔合成因子的有限群的充要判准。对于 Kourovka 问题 20.21，另证明幂零类至多二、指数至多四的 Sylow 2 子群无法产生见证。该原题的一般情形仍开放。

## Earlier results and problem sources

Ding and Verret's Corollary 6.23 requires additional automorphism conditions and their Example 6.30 is outside those conditions. Their earlier Theorem 5.6 proves necessity when there are no abelian composition factors. Loo excludes central intersection in the cyclic-versus-alternating problem. The present lift applies to arbitrary extensions by isomorphic abstract kernels and gives sufficiency without those conditions. [Ding–Verret conjecture and Example 6.30](https://arxiv.org/abs/2509.17330) · [Journal of Algebra version](https://doi.org/10.1016/j.jalgebra.2026.02.016) · [Earlier necessary conditions](https://arxiv.org/abs/2501.08529) · [Kourovka Notebook, Problem 20.21](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf) · [Loo's central-intersection result](https://github.com/seekerPrice/verret-kourovka-2021-stage1).

## Verification

Lean 4.19.0 verifies the finite path construction, the subdirect kernel, prescribed lifts and the full sufficient implication for arbitrary nonempty families. All 10 modules passed a clean rebuild with warnings as errors. The audit covers 32 declarations. The inverse-limit corollary, the free presentation, the minima and the modular obstruction are proved in the paper.

[Lean sources](lean/) · [Normal-series proof](lean/CoverSeries.lean) · [Lean audit](lean/verification.txt)

The companion checks the nonsplit 4096-element example, all five quotients for p = 2, 3, 5 and the modular probes. The catalogue test reads pinned SmallGrp data, checks the presentations and tests every cyclic index-four kernel of the groups of orders 16 through 256 that are powers of two. Both the unrestricted converse and Kourovka Problem 20.21 remain open.

Run `python verify.py` for the explicit examples. Run `python catalogue.py --download` once for the catalogue check. This fetches 26 data files at the pinned SmallGrp revision, validates their SHA-256 digests and stores them under `smallgrp-data/`. Later runs can use `python catalogue.py` offline. Both scripts use only the Python standard library. Leave assertions enabled.

[Examples](verify.py) · [Catalogue code](catalogue.py) · [Reproduction log](verification.txt)

PDF SHA-256 `86e894743f4ef6585479fa4f2dd4cc67eae13f42fcc05ad156be45ccc12deeb3`

## Acknowledgment

I asked for a solution to a published research problem. Astra, an AI assistant from OpenAI, located the compatibility conjecture, developed the constructions, lower bounds and finite path argument, and wrote and checked the manuscript, computations and Lean proofs. The model belonged to the GPT-6 family.

## Citation

Zirun Nie. Finite groups with compatible normal series are compatible. Preprint, version 2, 12 December 2026. https://ghoulrabbit.github.io/compatible-normal-series/
