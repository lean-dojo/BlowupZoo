/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Calculus.Linear
public import Euler.Scaling.EulerTimeRescaling
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Amplitude and time scaling of coefficient paths

A smooth time field on `[0, 1]` rescales to `ε⁻¹ A(t/ε)` on `[0, ε]`. The time derivative rescales
to `ε⁻² A₁(t/ε)`, so the Euler amplitude normalization shortens the time interval by the same
factor.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeRescaling

open Set ContinuousLinearMap Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rescaled field `ε⁻¹ A(t/ε)` on `[0, ε]`. -/
@[expose] def coefficient (ε : ℝ) (hε : 0 < ε) (A : SmoothTimeField (Icc (0 : ℝ) 1) E V) :
    SmoothTimeField (Icc (0 : ℝ) ε) E V :=
  (A.compTime (timeMap ε hε)).map (ε⁻¹ • ContinuousLinearMap.id ℝ V)

/-- The rescaled time derivative `ε⁻² A₁(t/ε)` on `[0, ε]`. -/
@[expose] def derivativeCoefficient (ε : ℝ) (hε : 0 < ε) (A : SmoothTimeField (Icc (0 : ℝ) 1) E V) :
    SmoothTimeField (Icc (0 : ℝ) ε) E V :=
  (A.compTime (timeMap ε hε)).map ((ε⁻¹) ^ 2 • ContinuousLinearMap.id ℝ V)

/-- The rescaled time derivative is the time derivative of the rescaled field. -/
theorem coefficient_time (ε : ℝ) (hε : 0 < ε)
    (A A₁ : SmoothTimeField (Icc (0 : ℝ) 1) E V)
    (h : SmoothTimeField.TimeDerivative 1 zero_le_one A A₁) :
    SmoothTimeField.TimeDerivative ε hε.le (coefficient ε hε A)
      (derivativeCoefficient ε hε A₁) := by
  intro t x
  have hmap : MapsTo (fun s : ℝ ↦ s / ε) (Icc (0 : ℝ) ε) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact ⟨div_nonneg hs.1 hε.le, (div_le_one hε).mpr hs.2⟩
  have ho : HasDerivWithinAt (fun r ↦ A.realField 1 zero_le_one r x)
      (A₁.field (timeMap ε hε t) x) (Icc (0 : ℝ) 1) ((t : ℝ) / ε) :=
    h (timeMap ε hε t) x
  have hi : HasDerivWithinAt (fun r : ℝ ↦ r / ε) (1 / ε) (Icc (0 : ℝ) ε) t := by cas
  have hd := (ho.scomp (t : ℝ) hi hmap).const_smul ε⁻¹
  change HasDerivWithinAt
    (fun r ↦ ε⁻¹ • A.realField 1 zero_le_one (r / ε) x)
    (ε⁻¹ • ((1 / ε) • A₁.field (timeMap ε hε t) x)) (Icc (0 : ℝ) ε) t at hd
  simp only [one_div, smul_smul, ← pow_two] at hd
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) ε) :
      (coefficient ε hε A).realField ε hε.le r x =
        ε⁻¹ • A.realField 1 zero_le_one (r / ε) x := by
    simp only [coefficient, SmoothTimeField.realField, extendPath, projIcc_of_mem hε.le hr,
      SmoothTimeField.map_apply, smul_apply, id_apply, SmoothTimeField.compTime_apply,
      projIcc_of_mem zero_le_one (hmap hr)]
    rfl
  exact hd.congr_of_mem he t.property

end Euler.TimeRescaling
