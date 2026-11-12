/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Truncations of the axis comparison series

The coefficient algebra of the scalar comparison function `f₀(z) = ∑ (-z/2)ⁿ / (n! (n+1)!)` of
Section B.3 and its two polynomial truncations. The cubic truncation
`1 - t/2 + t²/12 - t³/144` is the lower bound in (B.11), and the quartic truncation bounds
`f₀ + s f₀'` from above. Both bounds are checked by rational certificates.

## Main definitions

* `cubicLower`, `quarticUpper`: the two truncations.

## Main results

* `cubicLower_gt_quarter`: the cubic truncation exceeds `1/4` for `t ≤ 2.05`.
* `quarticUpper_lt_neg_eighteen_hundredths`: the numerical bound on the quartic truncation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.3: the cubic lower bound in (B.11); the proof of Proposition B.3: the quartic upper
  bound `< −.18` for `f₀ + z f₀′`.
-/

public section

namespace NavierStokes.AxisProfile

noncomputable section

/-- The cubic lower truncation in the paper, with `t = Yχ/2`. -/
@[expose] def cubicLower (t : ℝ) : ℝ := 1 - t / 2 + t ^ 2 / 12 - t ^ 3 / 144

/-- The quartic upper truncation for `f₀ + s f₀'`, in the variable `t=s/2`. -/
@[expose] def quarticUpper (t : ℝ) : ℝ :=
  1 - t + t ^ 2 / 4 - t ^ 3 / 36 + t ^ 4 / 576

/-- A rational positivity certificate for the lower truncation on
`t ≤ 2.05`; the natural application also has `t ≥ 0`. -/
theorem cubicLower_gt_quarter (t : ℝ) (ht : t ≤ 41 / 20) :
    1 / 4 < cubicLower t := by cas

/-- A direct rational verification of the numerical strict inequality
used for the initial cone margin. -/
theorem quarticUpper_lt_neg_eighteen_hundredths
    (t : ℝ) (hlo : 99 / 50 ≤ t) (hhi : t ≤ 2) :
    quarticUpper t < -(18 / 100) := by
  have ht : 0 ≤ t := by linarith
  have hsmall : 0 ≤ 1 - t / 2 := by linarith
  have hsmall_le : 1 - t / 2 ≤ 1 / 100 := by linarith
  have hsquare := pow_le_pow_left₀ hsmall hsmall_le 2
  have hcube := pow_le_pow_left₀ (show (0 : ℝ) ≤ 99 / 50 by norm_num) hlo 3
  have hfour := pow_le_pow_left₀ ht hhi 4
  norm_num at hsquare hcube hfour
  unfold quarticUpper
  nlinarith

end

end NavierStokes.AxisProfile
