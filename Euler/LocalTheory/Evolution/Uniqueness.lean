/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Stability.Gradient
import Euler.LocalTheory.Sobolev.HelmholtzField
public import Euler.LocalTheory.Evolution.Restriction

/-!
# Uniqueness of Euler evolutions

Two smooth Euler evolutions with the same initial velocity agree at every time, and so do
their pressure forces. The proof uses the `L²` stability estimate for the projected
equation, with zero defect. The pressure force of an evolution is the canonical pressure
of its velocity. This is the uniqueness of the local theory in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field

/-- Smooth `L²` fields with the same `L²` class are equal. -/
theorem smoothField_eq_of_toLp_eq (A B : SmoothL2Field ℝ^3) (h : A.toLp = B.toLp) : A = B := by
  apply field_ext
  have he : A.field=ᵐ[volume] B.field := A.toLp_ae.symm.trans (h ▸ B.toLp_ae)
  exact Measure.eq_of_ae_eq he A.smooth.continuous B.smooth.continuous

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

/-- Two evolutions with the same initial velocity have the same velocity at every time. -/
theorem velocity_eq_of_initial (U V : Evolution T hT)
    (hinit : (V.velocity ⟨0, le_rfl, hT⟩).toLp = (U.velocity ⟨0, le_rfl, hT⟩).toLp)
    (t : Icc (0 : ℝ) T) : V.velocity t = U.velocity t := by
  have h := U.l2_stability_gradientIntegral V t
  simp only [difference, toLp_fieldSub, hinit, sub_self, norm_zero, zero_mul] at h
  apply smoothField_eq_of_toLp_eq
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- The pressure force of an evolution is the canonical pressure of its velocity. -/
private theorem pressure_eq_projected (U : Evolution T hT) (hpos : 0 < T) (t : Icc (0 : ℝ) T) :
    U.pressureForce t = pressureField (U.velocity t) := by
  apply smoothField_eq_of_toLp_eq
  have he := U.derivative_toLp_projected hpos t
  rw [derivative_eq_eulerRhs, eulerRhs, toLp_fieldNeg, toLp_addField, projectedRhs_toLp] at he
  rw [pressureField_toLp]
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using neg_injective he)

/-- Two evolutions with the same initial velocity have the same pressure force. -/
theorem pressure_eq_of_initial (U V : Evolution T hT) (hpos : 0 < T)
    (hinit : (V.velocity ⟨0, le_rfl, hT⟩).toLp = (U.velocity ⟨0, le_rfl, hT⟩).toLp)
    (t : Icc (0 : ℝ) T) : V.pressureForce t = U.pressureForce t := by
  rw [V.pressure_eq_projected hpos t, U.pressure_eq_projected hpos t,
    U.velocity_eq_of_initial V hinit t]

end Evolution
end EulerOrdinarySobolev
