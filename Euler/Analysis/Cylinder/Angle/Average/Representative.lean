/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Average.Basic
public import Euler.Analysis.Cylinder.Angle.Representative

/-!
# Angular average of continuous representatives

The L² angular average of an H³ field, evaluated at a point, equals the angular mean of its
continuous representative over the circle through that point. The proof lifts the average to the
Sobolev space and passes point evaluation through the Bochner integral.

## Main definitions

* `sobolevAverage`: the angular average on the Sobolev space `H^q`

## Main results

* `average_full_translation`: the average commutes with full spatial and angular translations
* `sobolevAngleCurve_continuous`: the angular translation curve in `H^q` is continuous
* `sobolevAverage_eq_integral`: the Sobolev average is the normalized angular Bochner integral in
  `H^q`
* `pointEvaluation_average_kernel`: point evaluation of the average is the angular integral of the
  representative
* `pointEvaluation_average_mean`: pointwise identification with the normalized angular integral, at
  every angle
* `average_eq_zero_iff`: the operator's zero kernel is precisely the classical zero-mean condition

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAngleAverage

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.SobolevPointEvaluation

variable (P : ℝ) [Fact (0 < P)]

/-- The average commutes with full spatial and angular translations. -/
theorem average_full_translation (a : LiftDomain P) (u : LiftL2 P) :
    average P (translation P a u) = translation P a (average P u) := by
  apply average_intertwines P (translation P a).toContinuousLinearMap
  intro s v
  exact translations_commute P a (coveringMap P (0,s)) v

/-- The angular average on the Sobolev space `H^q`. -/
@[expose] def sobolevAverage (q : ℕ) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  liftOperator P q (average P) (average_full_translation P)

/-- The angular translation curve in `H^q` is continuous. -/
private theorem sobolevAngleCurve_continuous {q : ℕ} (u : SobolevSpace P q) :
    Continuous
    (fun s : ℝ ↦ sobolevTranslation P q (Euler.CylinderAnglePrimitive.angleShift P s) u) :=
  (sobolevTranslation_continuous P u).comp (Euler.CylinderAnglePrimitive.angleShift_continuous P)

/-- The Sobolev average is the normalized angular Bochner integral in `H^q`. -/
private theorem sobolevAverage_eq_integral {q : ℕ} (u : SobolevSpace P q) :
    sobolevAverage P q u = P⁻¹ • (∫ s in (0 : ℝ)..P,
      sobolevTranslation P q (Euler.CylinderAnglePrimitive.angleShift P s) u) := by
  apply value_injective P
  change average P (value P u) = (valueOperator P q)
    (P⁻¹ • (∫ s in (0 : ℝ)..P,
      sobolevTranslation P q (Euler.CylinderAnglePrimitive.angleShift P s) u))
  rw [map_smul, ← (valueOperator P q).intervalIntegral_comp_comm
    ((sobolevAngleCurve_continuous P u).intervalIntegrable 0 P)]
  rfl

/-- Point evaluation of the average is the angular integral of the representative. -/
private theorem pointEvaluation_average_kernel (u : SobolevSpace P 3) (x : LiftDomain P) :
    pointEvaluation P x (sobolevAverage P 3 u) = P⁻¹ • (∫ s in (0 : ℝ)..P,
      representative P u (x+Euler.CylinderAnglePrimitive.angleShift P s)) := by
  rw [sobolevAverage_eq_integral, map_smul,
    ← (pointEvaluation P x).intervalIntegral_comp_comm
      ((sobolevAngleCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact Euler.CylinderAnglePrimitive.pointEvaluation_translation P u _ x

/-- Pointwise identification with the normalized angular integral, at every angle. -/
theorem pointEvaluation_average_mean (u : SobolevSpace P 3)
    (f : LiftDomain P → ℝ^3) (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f)
    (y : ℝ^3) (θ : ℝ) :
    pointEvaluation P (y,(θ : AddCircle P)) (sobolevAverage P 3 u) =
      P⁻¹ • (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) := by
  rw [pointEvaluation_average_kernel, representative_eq P u f hf hrep]
  congr 1
  simp only [Euler.CylinderAnglePrimitive.angleShift, Prod.mk_add_mk, add_zero, ← AddCircle.coe_add]
  rw [intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ f (y,(s : AddCircle P))) θ]
  have hp : Function.Periodic (fun s : ℝ ↦ f (y,(s : AddCircle P))) P := by norm_num
  simpa only [add_zero, zero_add] using hp.intervalIntegral_add_eq θ 0

/-- The operator's zero kernel is precisely the classical zero-mean condition. -/
theorem average_eq_zero_iff (u : SobolevSpace P 3)
    (f : LiftDomain P → ℝ^3) (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f) :
    average P (value P u) = 0 ↔ ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0 := by
  constructor
  · intro h y
    have hz : sobolevAverage P 3 u = 0 := by
      apply value_injective P
      change average P (value P u) = (valueOperator P 3) 0
      simpa only [map_zero] using h
    have he := pointEvaluation_average_mean P u f hf hrep y 0
    rw [hz, map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (ne_of_gt (Fact.out : 0 < P)))
  · intro h
    have he (x : LiftDomain P) : representative P (sobolevAverage P 3 u) x = 0 := by
      obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
      have hx : x=(x.1,(θ : AddCircle P)) := by grind
      rw [hx]
      change pointEvaluation P (x.1,(θ : AddCircle P)) (sobolevAverage P 3 u) = 0
      rw [pointEvaluation_average_mean P u f hf hrep, h, smul_zero]
    apply Lp.ext
    filter_upwards [representative_ae P (sobolevAverage P 3 u),
      Lp.coeFn_zero (ℝ^3) 2 (liftMeasure P)] with x hx hzero
    exact hx.trans ((he x).trans hzero.symm)

end Euler.CylinderAngleAverage
