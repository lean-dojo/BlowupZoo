/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Reference pulse growth

Step 1 of the proof of Proposition 7.2 compares the growth of the carrier amplitude with its viscous
damping through the scalar rate `anet(y) = λ₀ / sqrt (1 + y²) - λ₀ (1 + y²) / (1 + u∗²)^(3/2)`,
evaluated at `y = |s(v)|` with the slot schedule `s(v) = σ (u∗/2 + u∗ v / Ls)` of (7.2).

## Main definitions

* `netGrowth`: the rate `anet`, with `(1 + u²)^(3/2)` written as `(1 + u²) * sqrt (1 + u²)`.
* `slotMagnitude`: the magnitude `|s(v)|` of the slot schedule.

## Main results

* `netGrowth_at_threshold`: the rate vanishes at `y = u∗`.
* `netGrowth_slot_midpoint`: that zero sits at the slot midpoint `v = Ls / 2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.2, Step 1: the rate `a_net` along the slot schedule `s(v)` of (7.2).
-/

public section

namespace NavierStokes.PulseGrowth

/-- Scalar growth of the positive reference mode after the chosen viscous damping. -/
@[expose] noncomputable def netGrowth (lam u s : ℝ) : ℝ :=
  lam / Real.sqrt (1 + s ^ 2) -
    lam * (1 + s ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/-- The radius `sqrt (1 + s²)` of the slot frame is positive. -/
theorem radius_pos (s : ℝ) : 0 < Real.sqrt (1 + s ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The damping denominator `(1 + u²)^(3/2)`, written as a product, is positive. -/
theorem dampingDenominator_pos (u : ℝ) :
    0 < (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) :=
  mul_pos (by positivity) (radius_pos u)

/-- The prescribed damping exactly cancels growth at the threshold. -/
theorem netGrowth_at_threshold (lam u : ℝ) : netGrowth lam u u = 0 := by cas

/-- Magnitude of either signed schedule, in the slot-time variable. -/
@[expose] noncomputable def slotMagnitude (u ell v : ℝ) : ℝ := u / 2 + u * v / ell

/-- The schedule magnitude is nonnegative for nonnegative slot time. -/
theorem slotMagnitude_nonneg {u ell v : ℝ} (hu : 0 ≤ u) (hell : 0 < ell)
    (hv : 0 ≤ v) : 0 ≤ slotMagnitude u ell v := by
  unfold slotMagnitude
  positivity

/-- Zero reference growth at the slot midpoint. -/
theorem netGrowth_slot_midpoint (lam u ell : ℝ) (hell : ell ≠ 0) :
    netGrowth lam u (slotMagnitude u ell (ell / 2)) = 0 := by cas

end NavierStokes.PulseGrowth
