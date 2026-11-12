/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Lifted.GradientSpace
import Euler.Analysis.Cylinder.Lifted.WeakDerivative
import Euler.Analysis.Cylinder.Sobolev.Basic
import Euler.Analysis.Pressure.Representatives.Lifted
import Euler.Analysis.Pressure.Regularity.SpatialRegularity
import Euler.Analysis.Sobolev.Pressure.SpatialInverse
public import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet
import Euler.Analysis.Transport.Commutator.Derivatives
import Euler.Analysis.Transport.L2.Metric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import CAS.Analysis.Scalar.QuadraticDiscriminant

/-!
# Heat dissipation in a variable metric

The cylinder Laplacian dissipates the metric energy `⟪K f, f⟫` of a second-order jet when `K`
is a smooth positive coefficient. Integration by parts moves one derivative onto the
coefficient, and a Young inequality absorbs the resulting cross term into half of the
dissipation. The Young step is SymLean's `CAS.Analysis.Scalar.mixed_energy_le_of_discriminant`.

## Main definitions

* `directionalCoefficientOperator`: multiplication by a directional derivative of `K`.
* `jetLaplacian`: the Laplacian of a second-order jet.

## Main results

* `metric_second_derivative_bound`, `metric_heat_bound`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.MetricHeatEnergy

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.LiftedWeakDerivative
  Euler.LiftedPressure Euler.PressureSpatialRegularity Euler.SpatialSobolevInverse
  Euler.CylinderSobolev
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The multiplier by a directional derivative of a smooth metric coefficient. -/
def directionalCoefficientOperator (K : SmoothCoefficient period) (a : LiftTangent) :
    LiftL2 period →L[ℝ] LiftL2 period :=
  coefficientOperator (translatedCoefficientDerivative period a K.coefficient 0)
    (translatedCoefficientDerivative_measurable period a K.coefficient K.smooth)
    (K.firstBound * ‖a‖₊)
    (fun x ↦
          translatedCoefficientDerivative_bound period a K.coefficient K.firstBound K.norm_first x)

/-- The directional coefficient multiplier has norm at most `K.firstBound * ‖a‖`. -/
private theorem directionalCoefficientOperator_bound (K : SmoothCoefficient period)
    (a : LiftTangent) (f : LiftL2 period) :
    ‖directionalCoefficientOperator period K a f‖ ≤ (K.firstBound : ℝ) * ‖a‖ * ‖f‖ := by
  have h := coefficientOperator_norm_le (translatedCoefficientDerivative period a K.coefficient 0)
    (translatedCoefficientDerivative_measurable period a K.coefficient K.smooth)
    (K.firstBound * ‖a‖₊)
    (fun x ↦
          translatedCoefficientDerivative_bound period a K.coefficient K.firstBound K.norm_first x)
  have h' : ‖directionalCoefficientOperator period K a‖ ≤ (K.firstBound : ℝ) * ‖a‖ := by
    simpa only [directionalCoefficientOperator, NNReal.coe_mul, coe_nnnorm] using h
  exact ((directionalCoefficientOperator period K a).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right h' (norm_nonneg f))

/-- Strong translation differentiation of a coefficient product. -/
private theorem metric_product_hasDerivAt (K : SmoothCoefficient period) (a : LiftTangent)
    (f f' : LiftL2 period)
    (hf : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) f' 0) :
    HasDerivAt (fun t ↦ translation period (translationPath period a t) (K.operator f))
      (K.operator f' + directionalCoefficientOperator period K a f) 0 := by
  have hprod := (K.operator_translation_hasDerivAt a).clm_apply hf
  have hcov : (fun t ↦ coefficientOperator
      (translatedCoefficient period (translationPath period a t) K.coefficient)
      (translatedCoefficient_measurable period (translationPath period a t)
            K.coefficient K.measurable)
      K.bound (fun x ↦ K.norm_bound (x + translationPath period a t))
      (translation period (translationPath period a t) f)) =
      fun t ↦ translation period (translationPath period a t) (K.operator f) := by
    funext t
    exact (coefficientOperator_translation period (translationPath period a t) K.coefficient
      K.measurable K.bound K.norm_bound f).symm
  rw [hcov] at hprod
  have hop0 : coefficientOperator
      (translatedCoefficient period (translationPath period a 0) K.coefficient)
      (translatedCoefficient_measurable period (translationPath period a 0)
            K.coefficient K.measurable)
      K.bound (fun x ↦ K.norm_bound (x + translationPath period a 0)) = K.operator := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [coefficientOperator_ae
      (translatedCoefficient period (translationPath period a 0) K.coefficient)
      (translatedCoefficient_measurable period (translationPath period a 0)
            K.coefficient K.measurable)
      K.bound (fun x ↦ K.norm_bound (x + translationPath period a 0)) u,
      K.operator_ae u] with x hx hy
    rw [hx, hy]
    simp [translatedCoefficient]
  rw [hop0] at hprod
  simp only [translationPath_zero, translation_zero] at hprod
  convert hprod using 1
  exact add_comm _ _

/-- Metric integration by parts for one second translation derivative. -/
private theorem metric_second_derivative_identity (K : SmoothCoefficient period) (a : LiftTangent)
    (f f' f'' : LiftL2 period)
    (hf : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) f' 0)
    (hf' : HasDerivAt (fun t ↦ translation period (translationPath period a t) f') f'' 0) :
    ⟪K.operator f, f''⟫_ℝ = -⟪K.operator f', f'⟫_ℝ -
      ⟪directionalCoefficientOperator period K a f, f'⟫_ℝ := by
  have h := translation_derivative_pairing period a (K.operator f)
    (K.operator f' + directionalCoefficientOperator period K a f) f' f''
    (metric_product_hasDerivAt period K a f f' hf) hf'
  rw [inner_add_left] at h
  linarith

/-- A positive metric absorbs half of the second-derivative dissipation, leaving an explicit
L² error. -/
private theorem metric_second_derivative_bound (K : SmoothCoefficient period) (a : LiftTangent)
    (f f' f'' : LiftL2 period)
    (hf : HasDerivAt (fun t ↦ translation period (translationPath period a t) f) f' 0)
    (hf' : HasDerivAt (fun t ↦ translation period (translationPath period a t) f') f'' 0)
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) :
    ⟪K.operator f, f''⟫_ℝ ≤ -(c ^ 2 / 2) * ‖f'‖ ^ 2 +
      (((K.firstBound : ℝ) * ‖a‖) ^ 2 / (2 * c ^ 2)) * ‖f‖ ^ 2 := by
  rw [metric_second_derivative_identity period K a f f' f'' hf hf']
  have hcoer : c ^ 2 * ‖f'‖ ^ 2 ≤ ⟪K.operator f', f'⟫_ℝ :=
    coefficientOperator_coercive K.coefficient K.measurable K.bound K.norm_bound (c ^ 2) hpos f'
  have hcross : -⟪directionalCoefficientOperator period K a f, f'⟫_ℝ ≤
      ((K.firstBound : ℝ) * ‖a‖) * ‖f‖ * ‖f'‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (directionalCoefficientOperator period K a f) f'
    have hb := mul_le_mul_of_nonneg_right (directionalCoefficientOperator_bound period K a f)
      (norm_nonneg f')
    have ha := neg_le_abs ⟪directionalCoefficientOperator period K a f, f'⟫_ℝ
    rw [Real.norm_eq_abs] at h
    exact ha.trans (h.trans hb)
  have hy := CAS.Analysis.Scalar.mixed_energy_le_of_discriminant (c ^ 2 / 2)
    (((K.firstBound : ℝ) * ‖a‖) ^ 2 / (2 * c ^ 2)) ((K.firstBound : ℝ) * ‖a‖) ‖f'‖ ‖f‖
    (by positivity) (by positivity) (le_of_eq (by field_simp; ring))
  linarith

/-- The cylinder Laplacian assembled from strong second coordinate derivatives. -/
@[expose] def jetLaplacian {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f) :
    LiftL2 period :=
  ∑ i : Fin 4, J.word (fun _ : Fin 2 ↦ i)

/-- The L² metric heat estimate for a second-order cylinder jet. -/
theorem metric_heat_bound (K : SmoothCoefficient period) (f : LiftL2 period)
    (J : SpatialJet period standardDirection 2 f) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) :
    ⟪K.operator f, jetLaplacian period J⟫_ℝ ≤
      -(c ^ 2 / 2) * ∑ i : Fin 4, ‖J.word (fun _ : Fin 1 ↦ i)‖ ^ 2 +
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by
  have hfirst (i : Fin 4) : HasDerivAt
      (fun t ↦ translation period (translationPath period (standardDirection i) t) f)
      (J.word (fun _ : Fin 1 ↦ i)) 0 := by
    have hw : Fin.cons i (Fin.elim0 : Fin 0 → Fin 4) = (fun _ : Fin 1 ↦ i) := by
      funext j
      fin_cases j
      rfl
    simpa only [SpatialJet.word_zero, hw] using
      J.word_hasDerivAt (by omega : 0 < 2) (Fin.elim0 : Fin 0 → Fin 4) i
  have hsecond (i : Fin 4) : HasDerivAt
      (fun t ↦ translation period (translationPath period (standardDirection i) t)
        (J.word (fun _ : Fin 1 ↦ i))) (J.word (fun _ : Fin 2 ↦ i)) 0 := by
    convert J.word_hasDerivAt (by omega : 1 < 2) (fun _ : Fin 1 ↦ i) i using 1
    congr 1
    funext j
    cases j using Fin.cases <;> rfl
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦
    metric_second_derivative_bound period K (standardDirection i) f
      (J.word (fun _ : Fin 1 ↦ i)) (J.word (fun _ : Fin 2 ↦ i)) (hfirst i) (hsecond i) c hc hpos)
  simp only [standardDirection_norm, mul_one] at hsum
  simp only [jetLaplacian, inner_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum ⊢
  have harith : (K.firstBound : ℝ) ^ 2 / (2 * c ^ 2) * ((4 : ℝ) * ‖f‖ ^ 2) =
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by ring
  simpa only [Nat.cast_ofNat, harith] using hsum

end Euler.MetricHeatEnergy
