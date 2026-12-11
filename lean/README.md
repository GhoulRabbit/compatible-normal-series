# A finite path cover and compatible normal series

The main declaration is [FiniteCover.compatible_normal_series](CoverSeries.lean). Its input is an arbitrary nonempty family of finite groups with actual normal subgroups, indexed from the whole group at 0 to the identity at n. It accepts repeated terms. For each consecutive pair the input gives an isomorphism of the corresponding quotient factors across indices. Its output is a finite group with epimorphisms onto the original groups and pairwise isomorphisms of the kernels.

| Result | Declaration | File |
|---|---|---|
| Multiplication of path records, cancellation and inverses | Cover.exists_left_inv | [CoverPath](CoverPath.lean) |
| Multiplicativity under an equivariant change of coordinates | Relabel.act_mul | [CoverRelabel](CoverRelabel.lean) |
| Extension homomorphism, fibre-product surjectivity and kernel test | Frame.gauge, Frame.pair_lift, Frame.kernel_test | [CoverDecode](CoverDecode.lean) |
| Matching two left kernel actions | Bridge.choose | [CoverVertex](CoverVertex.lean) |
| Isomorphism of the new kernels | Frame.kernelEquiv | [CoverKernel](CoverKernel.lean) |
| The kernel of the endpoint map is subdirect | Cover.subdirect | [CoverSubdirect](CoverSubdirect.lean) |
| The cover can be fixed before specifying the extensions | universal | [CoverLift](CoverLift.lean) |
| Any prescribed isomorphism lifts | Frame.marked | [CoverMarked](CoverMarked.lean) |
| The kernel of G/B → G/C is C/B | quotientFactor | [CoverFactor](CoverFactor.lean) |
| Sufficiency for the original normal series | compatible_normal_series | [CoverSeries](CoverSeries.lean) |

The scope is the finite path proof of Theorems 1.1, 1.2 and 2.1. The profinite corollary and the other sections use separate arguments in the paper. The finite tests and their scope appear in the [root README](../README.md).

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 32 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

