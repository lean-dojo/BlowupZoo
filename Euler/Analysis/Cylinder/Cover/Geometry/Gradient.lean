/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lifted.WeakDerivative
public import Euler.Analysis.Cylinder.Sobolev.Basic

/-!
# Full gradients from coordinate derivatives

The full cylinder derivative is bounded pointwise by the sum of the four coordinate derivatives, so
a field whose coordinate derivatives are square integrable has a square-integrable full gradient.

## Main results

* `linear_norm_le_standard_sum`: the full product-tangent operator norm is bounded by its four
  coordinate values
* `fieldFDeriv_norm_le_standard_sum`: the full derivative is bounded by the sum of the four
  coordinate derivatives
* `fieldFDeriv_memLp_of_coordinates`: square-integrable coordinate derivatives give a
  square-integrable full gradient

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.CylinderGradient

open MeasureTheory Euler.CylinderSobolev Euler.CylinderCoordinates
open Euler.LiftedGradientSpace Euler.MetricTransport Euler.TransportDerivatives
  Euler.LiftedWeakDerivative
open scoped ENNReal ContDiff

variable (period : ℝ) [Fact (0 < period)]

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
/-- Each Euclidean coordinate of a tangent vector is bounded by its norm. -/
private theorem tangent_coordinate_norm_le (v : LiftTangent) (i : Fin 4) :
    ‖coordinateEquiv.symm v i‖ ≤ ‖v‖ := by
  cases i using Fin.cases with
  | zero => simpa using norm_snd_le v
  | succ i => exact (PiLp.norm_apply_le v.1 i).trans (norm_fst_le v)

omit [Fact (0 < period)] in
/-- The full product-tangent operator norm is bounded by its four coordinate values. -/
private theorem linear_norm_le_standard_sum (A : LiftTangent →L[ℝ] F) :
    ‖A‖ ≤ ∑ i : Fin 4, ‖A (standardDirection i)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
  intro v
  have he : (∑ i : Fin 4, (coordinateEquiv.symm v i) • EuclideanSpace.single i (1 : ℝ)) =
      coordinateEquiv.symm v := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have hv : (∑ i : Fin 4, (coordinateEquiv.symm v i) • standardDirection i) = v := by
    change (∑ i : Fin 4, (coordinateEquiv.symm v i) •
        coordinateEquiv (EuclideanSpace.single i (1 : ℝ))) = v
    simp_rw [← map_smul]
    rw [← map_sum, he, ContinuousLinearEquiv.apply_symm_apply]
  have hA : A v = ∑ i : Fin 4, (coordinateEquiv.symm v i) • A (standardDirection i) := by
    simp_rw [← map_smul]
    rw [← map_sum, hv]
  rw [hA]
  calc
    _ ≤ ∑ i : Fin 4, ‖(coordinateEquiv.symm v i) • A (standardDirection i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖coordinateEquiv.symm v i‖ * ‖A (standardDirection i)‖ := by
        simp only [norm_smul]
    _ ≤ ∑ i : Fin 4, ‖v‖ * ‖A (standardDirection i)‖ := by
      exact Finset.sum_le_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_right (tangent_coordinate_norm_le v i) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [Fact (0 < period)] in
/-- The full derivative is bounded by the sum of the four coordinate derivatives. -/
private theorem fieldFDeriv_norm_le_standard_sum (f : LiftDomain period → F)
    (x : LiftDomain period) :
    ‖fieldFDeriv period f x‖ ≤ ∑ i : Fin 4, ‖fieldDerivative period (standardDirection i) f x‖ :=
  linear_norm_le_standard_sum (fieldFDeriv period f x)

/-- Square-integrable coordinate derivatives give a square-integrable full gradient. -/
theorem fieldFDeriv_memLp_of_coordinates (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hD : ∀ i : Fin 4, MemLp (fieldDerivative period (standardDirection i) f) 2
      (liftMeasure period)) :
    MemLp (fieldFDeriv period f) 2 (liftMeasure period) := by
  have hsum : MemLp (fun x ↦ ∑ i : Fin 4, ‖fieldDerivative period (standardDirection i) f x‖) 2
      (liftMeasure period) :=
    memLp_finsetSum _ (fun i _ ↦ (hD i).norm)
  have hc : Continuous (fieldFDeriv period f) :=
      smoothField_continuous period _ (fieldFDeriv_smooth period f hf)
  apply hsum.of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))]
  exact fieldFDeriv_norm_le_standard_sum period f x

end General
end Euler.CylinderGradient

end

end
