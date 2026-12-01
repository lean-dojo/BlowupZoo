/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Cylinder.Angle.MeanZeroPrimitive
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

/-!
# Joint smoothness of the angular primitive

Rescaling the integral to a fixed interval shows that the primitive of a jointly smooth family
`F (x, θ)` is jointly smooth in the label `x` and the angle `θ`.

## Main results

* `rawPrimitive_fixed_interval`: the raw primitive as an integral over the fixed interval `[0, 1]`
* `rawPrimitive_joint_contDiff`: the raw primitive of a jointly smooth family is jointly smooth
* `primitive_joint_contDiff`: the mean-zero primitive of a jointly smooth family is jointly smooth

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

universe u

namespace Euler.AngleMeanZeroPrimitive

open Set MeasureTheory
open scoped ContDiff

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The raw primitive as an integral over the fixed interval `[0, 1]`. -/
private theorem rawPrimitive_fixed_interval (f : ℝ → E) (θ : ℝ) :
    rawPrimitive f θ = θ • (∫ s in (0 : ℝ)..1, f (θ*s)) := by
  simpa only [rawPrimitive, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f θ).symm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The raw primitive of a jointly smooth family is jointly smooth. -/
private theorem rawPrimitive_joint_contDiff (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : X × ℝ ↦ rawPrimitive (fun θ ↦ F (p.1,θ)) p.2) := by
  have hG : ContDiff ℝ ∞ (fun z : (X × ℝ) × ℝ ↦ F (z.1.1,z.1.2*z.2)) :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi := PDE.Analysis.contDiff_intervalIntegral hG 0 1
  simpa only [rawPrimitive_fixed_interval, Pi.smul_def'] using contDiff_snd.smul hi

/-- The mean-zero primitive of a jointly smooth family is jointly smooth. -/
theorem primitive_joint_contDiff (P : ℝ) (F : X × ℝ → E)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : X × ℝ ↦ primitive P (fun θ ↦ F (p.1,θ)) p.2) := by
  have hr := rawPrimitive_joint_contDiff F hF
  have hm := PDE.Analysis.contDiff_intervalIntegral hr 0 P
  exact hr.sub (contDiff_const.smul (hm.comp contDiff_fst))

end Euler.AngleMeanZeroPrimitive
