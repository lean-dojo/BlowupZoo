/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Positive intervals

A `Core.PositiveInterval` is a closed interval `[left, right]` with `0 < left < right`.
Reserved radial patches and the windows used to bound their histories share these
endpoints. Halving preserves strict positivity, and `clamp` projects every real number
into the closed interval.

## Main definitions

* `Core.PositiveInterval`: an interval with `0 < left < right`.
* `Core.PositiveInterval.leftHalf`, `Core.PositiveInterval.rightHalf`: the two halves.
* `Core.PositiveInterval.clamp`: projection onto `[left, right]`.
-/

public section

namespace Core

/-- A nondegenerate interval `[left, right]` with `0 < left < right`. -/
structure PositiveInterval where
  /-- The left endpoint. -/
  left : ℝ
  /-- The right endpoint. -/
  right : ℝ
  /-- The left endpoint is positive. -/
  left_pos : 0 < left
  /-- The interval is nondegenerate. -/
  ordered : left < right

namespace PositiveInterval

/-- The midpoint `(left + right) / 2`. -/
@[expose] noncomputable def mid (P : PositiveInterval) : ℝ := (P.left + P.right) / 2

/-- The left half `[left, mid]`. -/
@[expose] noncomputable def leftHalf (P : PositiveInterval) : PositiveInterval :=
  ⟨P.left, P.mid, P.left_pos, by dsimp [mid]; linarith [P.ordered]⟩

/-- The right half `[mid, right]`. -/
@[expose] noncomputable def rightHalf (P : PositiveInterval) : PositiveInterval :=
  ⟨P.mid, P.right, by dsimp [mid]; linarith [P.left_pos, P.ordered],
    by dsimp [mid]; linarith [P.ordered]⟩

/-- Projection of a real number onto `[left, right]`. -/
@[expose] noncomputable def clamp (P : PositiveInterval) (x : ℝ) : ℝ :=
  Set.projIcc P.left P.right P.ordered.le x

/-- The projection lands in the closed interval. -/
theorem clamp_mem (P : PositiveInterval) (x : ℝ) :
    P.clamp x ∈ Set.Icc P.left P.right :=
  (Set.projIcc P.left P.right P.ordered.le x).property

end PositiveInterval
end Core
