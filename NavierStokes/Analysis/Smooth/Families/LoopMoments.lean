/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Moment algebra for the true-cone loop

These are the algebraic identities behind the averaging and rephasing step
(4.37) in the proof of Lemma 4.11: the loop shear `(loopA v t, loopC v t)`
has speed `v` and slope `t`, and the rephasing density `phaseDensity a v t`
turns its components back into `a` and `a t`.

## Main definitions

* `loopA`, `loopC`: the components of the loop shear.
* `phaseDensity`: the rephasing density.

## Main results

* `loop_speed`, `loop_slope`: the speed and slope of the loop shear.
* `density_times_loopA`, `density_times_loopC`: the rephased components.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 4.11: the loop shear and the change of parameter (4.37).
-/
public section

namespace NavierStokes.LoopMoments

noncomputable section

/-- The rephasing density relative to the old averaging parameter. -/
@[expose] def phaseDensity (a v t : ℝ) : ℝ := a * (1 + t ^ 2) / v

/-- The positive first component of the loop shear. -/
@[expose] def loopA (v t : ℝ) : ℝ := v / (1 + t ^ 2)

/-- The signed second component; this corresponds to `-b_L`. -/
@[expose] def loopC (v t : ℝ) : ℝ := v * t / (1 + t ^ 2)

/-- The loop denominator `1 + t²` is positive. -/
theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- The first loop shear component is positive when `v` is. -/
theorem loopA_pos (v t : ℝ) (hv : 0 < v) : 0 < loopA v t :=
  div_pos hv (one_add_sq_pos t)

/-- The rephasing density is positive for positive `a` and `v`. -/
theorem phaseDensity_pos (a v t : ℝ) (ha : 0 < a) (hv : 0 < v) :
    0 < phaseDensity a v t :=
  div_pos (mul_pos ha (one_add_sq_pos t)) hv

/-- The loop shear component `A` times `1 + t²` recovers the speed `v`. -/
theorem loop_speed (v t : ℝ) : loopA v t * (1 + t ^ 2) = v :=
  div_mul_cancel₀ v (one_add_sq_pos t).ne'

/-- The loop shear has slope `C / A = t`. -/
theorem loop_slope (v t : ℝ) (hv : v ≠ 0) : loopC v t / loopA v t = t := by cas

/-- The rephasing density times `A` is the old parameter `a`. -/
theorem density_times_loopA (a v t : ℝ) (hv : v ≠ 0) :
    phaseDensity a v t * loopA v t = a := by cas

/-- The rephasing density times `C` is `a t`. -/
theorem density_times_loopC (a v t : ℝ) (hv : v ≠ 0) :
    phaseDensity a v t * loopC v t = a * t := by cas

end

end NavierStokes.LoopMoments
