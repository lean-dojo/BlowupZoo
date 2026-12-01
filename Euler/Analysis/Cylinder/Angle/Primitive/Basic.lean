/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Mollification.Cylinder.Basic

public import Euler.Analysis.Cylinder.Sobolev.Operators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The angular primitive on cylinder L²

The operator `primitive P u = P⁻¹ ∫₀ᴾ s τ_(0,s) u ds` is bounded on `LiftL2 P` with norm at most
`P`, and commutes with all spatial and angular translations. For fields with zero angular mean it is
the mean-zero angular primitive (`Euler.Analysis.Cylinder.Angle.Representative`); on other fields it
is only a bounded operator, with no primitive property.

## Main definitions

* `angleShift`: the angular shift `(0, s)` of the cylinder
* `kernelCurve`: the weighted translation curve `s ↦ s τ_(0,s) u`
* `kernelIntegral`: the normalized kernel integral `P⁻¹ ∫₀ᴾ s τ_(0,s) u ds`
* `primitiveLinear`: the angular primitive as a linear map
* `primitive`: the angular primitive `P⁻¹ ∫₀ᴾ s τ_(0,s) u ds` on cylinder L²
* `sobolevPrimitive`: the angular primitive acting on each Sobolev derivative coordinate

## Main results

* `angleShift_continuous`: the angular shift is continuous
* `kernelCurve_continuous`: the weighted translation curve is continuous
* `kernelIntegral_add`: the kernel integral is additive
* `kernelIntegral_smul`: the kernel integral is homogeneous
* `kernelIntegral_norm`: the kernel integral is bounded by `P ‖u‖`
* `primitive_norm`: the primitive has operator norm at most `P`
* `primitive_translation`: the angular primitive commutes with all spatial and angular translations

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAnglePrimitive

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderMollifier

variable (P : ℝ) [Fact (0 < P)]

/-- The angular shift `(0, s)` of the cylinder. -/
@[expose] def angleShift (s : ℝ) : LiftDomain P := (0,(s : AddCircle P))

omit [Fact (0 < P)] in
/-- The angular shift is continuous. -/
theorem angleShift_continuous : Continuous (angleShift P) :=
  continuous_const.prodMk (AddCircle.continuous_mk' P)

/-- The weighted translation curve `s ↦ s τ_(0,s) u`. -/
@[expose] def kernelCurve (u : LiftL2 P) (s : ℝ) : LiftL2 P :=
  s • translation P (angleShift P s) u

/-- The weighted translation curve is continuous. -/
theorem kernelCurve_continuous (u : LiftL2 P) : Continuous (kernelCurve P u) :=
  continuous_id.smul ((translation_continuous P u).comp (angleShift_continuous P))

/-- The normalized kernel integral `P⁻¹ ∫₀ᴾ s τ_(0,s) u ds`. -/
@[expose]
def kernelIntegral (u : LiftL2 P) : LiftL2 P := P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P u s)

/-- The kernel integral is additive. -/
theorem kernelIntegral_add (u v : LiftL2 P) :
    kernelIntegral P (u+v) = kernelIntegral P u+kernelIntegral P v := by
  have he : kernelCurve P (u+v) = kernelCurve P u+kernelCurve P v := by
    funext s
    simp only [kernelCurve, map_add, smul_add, Pi.add_apply]
  rw [kernelIntegral, he]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add
    ((kernelCurve_continuous P u).intervalIntegrable 0 P)
    ((kernelCurve_continuous P v).intervalIntegrable 0 P), smul_add]
  rfl

/-- The kernel integral is homogeneous. -/
theorem kernelIntegral_smul (r : ℝ) (u : LiftL2 P) :
    kernelIntegral P (r • u) = r • kernelIntegral P u := by
  have he : kernelCurve P (r • u) = r • kernelCurve P u := by
    funext s
    change s • translation P (angleShift P s) (r • u) = r • (s • translation P (angleShift P s) u)
    rw [map_smul, smul_comm s r]
  rw [kernelIntegral, he]
  simp only [Pi.smul_apply]
  rw [intervalIntegral.integral_smul, smul_comm P⁻¹ r]
  rfl

/-- The kernel integral is bounded by `P ‖u‖`. -/
theorem kernelIntegral_norm (u : LiftL2 P) : ‖kernelIntegral P u‖ ≤ P*‖u‖ := by
  have hP : 0 < P := Fact.out
  have hb : ‖∫ s in (0 : ℝ)..P, kernelCurve P u s‖ ≤ (P*‖u‖)*P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := P) (f := kernelCurve P u) (C := P*‖u‖) (fun s hs ↦ by
        rw [uIoc_of_le hP.le] at hs
        simp only [kernelCurve, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1,
          (translation P (angleShift P s)).norm_map]
        exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg u))
    simpa only [sub_zero, abs_of_pos hP] using h
  change ‖P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P u s)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP)]
  calc
    _ ≤ P⁻¹*((P*‖u‖)*P) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hP.le)
    _ = P*‖u‖ := by field_simp

/-- The angular primitive as a linear map. -/
@[expose] def primitiveLinear : LiftL2 P →ₗ[ℝ] LiftL2 P where
  toFun := kernelIntegral P
  map_add' := kernelIntegral_add P
  map_smul' := kernelIntegral_smul P

/-- The angular primitive `P⁻¹ ∫₀ᴾ s τ_(0,s) u ds` on cylinder L². It is the mean-zero primitive
only on fields with zero angular mean. -/
@[expose] def primitive : LiftL2 P →L[ℝ] LiftL2 P :=
  (primitiveLinear P).mkContinuous P (kernelIntegral_norm P)

/-- The primitive is the kernel integral. -/
@[simp] theorem primitive_apply (u : LiftL2 P) : primitive P u = kernelIntegral P u := by rfl

/-- The primitive has operator norm at most `P`. -/
theorem primitive_norm : ‖primitive P‖ ≤ P :=
  ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (Fact.out : 0 < P)) (kernelIntegral_norm P)

/-- The angular primitive commutes with all spatial and angular translations. -/
theorem primitive_translation (a : LiftDomain P) (u : LiftL2 P) :
    primitive P (translation P a u) = translation P a (primitive P u) := by
  change P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P (translation P a u) s) =
    translation P a (P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P u s))
  rw [map_smul]
  change P⁻¹ • _ = P⁻¹ • (translation P a).toContinuousLinearMap _
  rw [← (translation P a).toContinuousLinearMap.intervalIntegral_comp_comm
    ((kernelCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change s • translation P (angleShift P s) (translation P a u) =
    translation P a (s • translation P (angleShift P s) u)
  rw [map_smul, translations_commute P (angleShift P s) a u]

/-- The angular primitive acting on each Sobolev derivative coordinate. -/
@[expose] def sobolevPrimitive (q : ℕ) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  liftOperator P q (primitive P) (primitive_translation P)

end Euler.CylinderAnglePrimitive
