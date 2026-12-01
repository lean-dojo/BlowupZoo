/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Algebra.Order.Field.Basic

/-!
# Dividing by a number that is at least one

## Motivation

Does a bound for a number survive when the number is divided by a normalizing factor that is at
least one? Two blowup proofs need this for the coefficients of their moving frames: the torus
Euler proof of level 6 (question `euler-blowup`) and the forced Navier–Stokes proof of level 7
(question `force`). Each proved it privately, for real numbers. This module states it once.

## The idea

The absolute value of a quotient is the quotient of the absolute values. Since `b ≥ 1`, the
denominator `|b|` is `b`, and dividing the nonnegative number `|a|` by a number that is at least
one does not increase it.

## Main results

* **lemma** `Core.abs_div_le_abs_of_one_le`: `|a / b| ≤ |a|` for all `a` and all `b ≥ 1` of a
  linearly ordered field.

## Relations

The proof is one line from Mathlib's `abs_div`, `abs_of_pos` and `div_le_self`. Neither Mathlib
nor PDEAtlas has the statement as one lemma. It is used in
`Euler.Torus.Amplification.MovingCoordinateWaveVector`, for the residuals of the system of the
scaled wave vector, where the divisor is the scale `S ≥ 1`, and in
`NavierStokes.Waves.Phase.MovingFrame`, for the coefficients of the amplitude equation, where the
divisors are `1 + ρ²` and `(1 + ρ²) (1 + s²)`.

## What stays open

Nothing about the statement. The lemma is general algebra and belongs in a library below this
repository.
-/

public section

namespace Core

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Dividing by a number that is at least one does not increase the absolute value:
`|a / b| ≤ |a|` when `1 ≤ b`, in every linearly ordered field. The moving-frame estimates of the
torus Euler proof and of the forced Navier–Stokes proof use it to drop a normalizing denominator.
The proof: `|a / b| = |a| / b` because `b` is positive, and Mathlib's `div_le_self` removes the
divisor. -/
theorem abs_div_le_abs_of_one_le {a b : α} (hb : 1 ≤ b) : |a / b| ≤ |a| := by
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hb)]
  exact div_le_self (abs_nonneg a) hb

end Core
