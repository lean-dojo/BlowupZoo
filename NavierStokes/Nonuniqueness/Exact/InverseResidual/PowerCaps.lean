/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cap that is a power of two, over a grid that is a power of two

## Motivation

The kernel checks of stored rows bound a sum of absolute values of integers by a cap `2^e`,
and the lemmas on rows over a grid `2^-b` ask for a bound `A * 2^b`. Which integer `A` does a
cap `2^e` give, for every `e` and `b`?

## The idea

`A = 2^(e - b)` with the subtraction of natural numbers: `e ≤ (e - b) + b`, so
`2^e ≤ 2^(e - b) * 2^b`, with equality for `b ≤ e` and `A = 1` otherwise. No power is computed.

## Main results

* `le_two_pow_sub_mul_two_pow` (all integers `x`, all natural numbers `e`, `b`): from
  `x ≤ 2^e`, as the cast of `Nat.pow 2 e`, to `x ≤ 2^(e - b) * 2^b`.

## Relations

The caps `Nat.pow 2 e` are those of `storedSizeCheck` (`Exact/InverseResidual/StoredRowSizes.lean`)
as they are used for the angular rows (`ExactCert/OperatorRows/LamSizes.lean`); the form
`A * 2^b` is the field `rows` of `SeriesNear` (`Exact/InverseResidual/OperatorLeafNear.lean`).
Used by `ExactCert/OperatorRows/AngularNear.lean`.

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **A cap `2^e` over the grid `2^b`.** An integer that is at most `2^e`, written as the cast
of `Nat.pow 2 e`, is at most `2^(e - b) * 2^b`, for every `b`, with the subtraction of natural
numbers. -/
theorem le_two_pow_sub_mul_two_pow {x : ℤ} {e : ℕ} (b : ℕ)
    (h : x ≤ ((Nat.pow 2 e : ℕ) : ℤ)) : x ≤ 2 ^ (e - b) * 2 ^ b := by
  refine h.trans ?_
  rw [Nat.pow_eq, ← pow_add]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
