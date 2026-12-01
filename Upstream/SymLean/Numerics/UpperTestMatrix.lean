/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.MatrixPositivity

/-!
# The integer matrices of the upper-matrix test

## Motivation

The upper-matrix certificate of a Gram spectral bound tests `t U - Uᵀ V U ⪰ 0` for dyadic
matrices `U = M_U / 2^s` and `V = M_V / 2^s`. Which integer matrix does the kernel factor, and
how many products does one entry cost?

## The idea

The matrix is `N = t_n 2^{2s} M_U - t_d M_Uᵀ M_V M_U`, which is `t_d 2^{3s} (t U - Uᵀ V U)` for
`t = t_n / t_d`. One entry costs `n²` products. For the block `K = ½ [[0, 1], [1, 0]]` on
`Fin (m + m)` the product `K U` is `U` with its two blocks of rows exchanged and halved, so an
entry of `Uᵀ K U` is a sum of `n` products of entries of `U`. `swapTestMatrix` is `N` for
`V = ε K` in this form: `n` products for each entry in place of `n²`.

## Main results

Definitions for every size and all integer matrices (scope: all).

* `upperTestMatrix M_U M_V s t_n t_d`: the integer matrix `N`.
* `swapMatrix m s`: the integer matrix of `2^s K`, for `s ≥ 1`.
* `swapIndex m`: the exchange of the two blocks of `Fin (m + m)`.
* `swapTestMatrix M_U s t_n t_d ε`: the matrix `N` for `V = ε K`, with `n` products for each
  entry.

## Relations

`UpperLDL.lean` proves what a passing `ldltCheck` of these matrices gives
(`upperCertificate_of_ldltCheck`, `abs_dotProduct_swap_mulVec_le_of_ldltCheck`), and that
`swapTestMatrix` is `upperTestMatrix` at `ε` times `swapMatrix` (`swapTestMatrix_eq`). This
module has the definitions only: a module with a long kernel check imports it and no proof
that may change.

## What stays open

Nothing is proved here.
-/

@[expose] public section

open Finset

namespace CAS.Numerics

variable {n : ℕ}

/-- The integer matrix `N = t_n 2^{2s} M_U - t_d M_Uᵀ M_V M_U` of the upper-matrix test: for
`U = M_U / 2^s`, `V = M_V / 2^s` and `t = t_n / t_d` it is `t_d 2^{3s} (t U - Uᵀ V U)`. -/
def upperTestMatrix (MU MV : Fin n → Fin n → ℤ) (s tn td : ℕ) (i j : Fin n) : ℤ :=
  tn * 2 ^ (2 * s) * MU i j - td * ∑ k, MU k i * ∑ l, MV k l * MU l j

/-- The integer matrix of `2^s K` on `Fin (m + m)`, for `K = ½ [[0, 1], [1, 0]]` in blocks of
size `m` and `s ≥ 1`: the entry is `2^(s-1)` when the two indices differ by `m`, and `0`
otherwise. At `s = 0` the entry is `1`, since the subtraction of natural numbers stops at `0`. -/
def swapMatrix (m s : ℕ) (i j : Fin (m + m)) : ℤ :=
  if i.val + m = j.val ∨ j.val + m = i.val then 2 ^ (s - 1) else 0

/-- The exchange of the two blocks of `Fin (m + m)`: `k ↦ k + m` on the first block and
`k ↦ k - m` on the second. It is Mathlib's `finAddFlip` at equal sizes
(`swapIndex_eq_finAddFlip`), written with one `if` so that the kernel evaluates it in a few
steps. -/
def swapIndex (m : ℕ) (k : Fin (m + m)) : Fin (m + m) :=
  if h : k.val < m then ⟨k.val + m, by omega⟩ else ⟨k.val - m, by omega⟩

/-- The integer matrix of the upper-matrix test for `V = ε K` with `K = ½ [[0, 1], [1, 0]]`
and `s ≥ 1`:
`t_n 2^{2s} M_U - ε t_d 2^{s-1} ∑ₖ M_U(k, i) M_U(k', j)`, where `k'` is `k` in the other block.
It is `upperTestMatrix` at `ε` times `swapMatrix` (`swapTestMatrix_eq`), with `n` products for
each entry. -/
def swapTestMatrix {m : ℕ} (MU : Fin (m + m) → Fin (m + m) → ℤ) (s tn td : ℕ) (ε : ℤ)
    (i j : Fin (m + m)) : ℤ :=
  tn * 2 ^ (2 * s) * MU i j - ε * (td * 2 ^ (s - 1) * ∑ k, MU k i * MU (swapIndex m k) j)

end CAS.Numerics
