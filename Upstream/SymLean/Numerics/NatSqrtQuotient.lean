/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The integer square root of a quotient of natural numbers

## Motivation

A kernel program gets a number such as `⌊2^64 cos β⌋` as the integer square root of the floor
of a quotient `a / d` of two natural numbers, because `cos² β` is rational and `cos β` is not.
How far is this integer from the real square root of the quotient?

## The idea

Let `X = ⌊a / d⌋`. Then `X ≤ a / d < X + 1`, and for natural numbers `X + 1 ≤ (Nat.sqrt X + 1)²`.
So `Nat.sqrt X ≤ √(a / d) < Nat.sqrt X + 1`: the floor under the root costs nothing beyond the
one unit of the integer square root itself.

## Main results

* `natSqrt_div_le_sqrt`, `sqrt_lt_natSqrt_div_add_one` (scope: all natural numbers `a`, `d`,
  also `d = 0`): `Nat.sqrt (a / d) ≤ √(a / d) < Nat.sqrt (a / d) + 1` in the real numbers.
* `abs_natSqrt_div_sub_le` (the same scope): the distance of `Nat.sqrt (a / d)` from `√(a / d)`
  is at most `1`.

## Relations

Mathlib has the case `d = 1` (`Real.nat_sqrt_le_real_sqrt`, `Real.real_sqrt_lt_nat_sqrt_succ`,
`Mathlib/Analysis/Real/Sqrt.lean`) and no statement for a quotient. The steps are Mathlib's
`Nat.cast_div_le`, `Nat.lt_floor_add_one`, `Nat.floor_div_eq_div`, `Nat.lt_succ_sqrt'`,
`Real.sqrt_le_sqrt` and `Real.sqrt_lt'`. SymLean's `natCast_div_mem`
(`CAS/Numerics/TrigFixedPoint.lean`) states `a / d - 1 < ⌊a / d⌋ ≤ a / d`; this module does not
import it and takes the two inequalities from Mathlib. Used by `abs_ballCosWeight_sub_le`
(`NavierStokes/Nonuniqueness/Exact/OddFields/BallStageCoefs.lean` in BlowupZoo) for the weight
`⌊2^64 cos β⌋` of a node of the ball rule. BlowupZoo's `FiniteRank.abs_ballWeight_sub_le`
(`NavierStokes/Nonuniqueness/Profile/FiniteRank/IntermediateBallSound.lean`) proves the bound
`2` for the weight `⌊2^79 cos² β / sin β⌋` with these steps inline; it is the case
`a = (121 v²)² 2^158`, `d = 256 u² (121 v² + 256 u²)` of the statement here, with the bound `1`.
That link is not proved in Lean.

## What stays open

The statements are for the real square root only, and for the floor of the quotient; a rounded
quotient or a root of higher order is not treated.
-/

@[expose] public section

namespace CAS.Numerics

/-- **The integer square root of a floor quotient is at most the real square root of the
quotient**, for all natural numbers `a`, `d`. By Mathlib's `Real.nat_sqrt_le_real_sqrt` and
`⌊a / d⌋ ≤ a / d`. -/
theorem natSqrt_div_le_sqrt (a d : ℕ) :
    (Nat.sqrt (a / d) : ℝ) ≤ Real.sqrt ((a : ℝ) / d) := by
  have h1 : (Nat.sqrt (a / d) : ℝ) ≤ Real.sqrt ((a / d : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
  have h2 : Real.sqrt ((a / d : ℕ) : ℝ) ≤ Real.sqrt ((a : ℝ) / d) :=
    Real.sqrt_le_sqrt Nat.cast_div_le
  exact h1.trans h2

/-- **The real square root of a quotient is below the integer square root of its floor plus
one**, for all natural numbers `a`, `d`. With `X = ⌊a / d⌋`: `a / d < X + 1` and
`X + 1 ≤ (Nat.sqrt X + 1)²` (Mathlib's `Nat.lt_succ_sqrt'`). -/
theorem sqrt_lt_natSqrt_div_add_one (a d : ℕ) :
    Real.sqrt ((a : ℝ) / d) < (Nat.sqrt (a / d) : ℝ) + 1 := by
  have hq : (a : ℝ) / d < ((a / d : ℕ) : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((a : ℝ) / d)
    rwa [Nat.floor_div_eq_div] at h
  have hn : a / d < (Nat.sqrt (a / d) + 1) ^ 2 := Nat.lt_succ_sqrt' (a / d)
  have hn' : a / d + 1 ≤ (Nat.sqrt (a / d) + 1) ^ 2 := hn
  have hs : ((a / d : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt (a / d) : ℝ) + 1) ^ 2 := by exact_mod_cast hn'
  rw [Real.sqrt_lt' (by positivity)]
  exact hq.trans_le hs

/-- **The integer square root of a floor quotient is within one unit of the real square root
of the quotient**, for all natural numbers `a`, `d`. By the two statements above. -/
theorem abs_natSqrt_div_sub_le (a d : ℕ) :
    |(Nat.sqrt (a / d) : ℝ) - Real.sqrt ((a : ℝ) / d)| ≤ 1 := by
  have h1 := natSqrt_div_le_sqrt a d
  have h2 := sqrt_lt_natSqrt_div_add_one a d
  rw [abs_le]
  constructor <;> linarith

end CAS.Numerics
