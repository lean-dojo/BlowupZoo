/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Graph.Potential.PressurePotential
public import Euler.Analysis.Cylinder.Sobolev.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Derivatives of the physical graph field

The physical field `x ↦ f(cylinderGraph k m x)` is the Euclidean lift of a cylinder field composed
with the linear graph coordinates. It is smooth, and its ordinary spatial derivative tensors are
bounded by the cylinder derivative words at the graph point, times `frequencyFactor k m ^ n`. The
frequency factor `‖coordinateEquiv⁻¹‖ (1 + |k| ‖m‖)` is the operator norm bound of the graph
coordinates.

## Main definitions

* `graphCoordinates`: the graph map `x ↦ (x, k m · x)` written in the Euclidean coordinates of the
  cover
* `frequencyFactor`: the frequency factor `‖coordinateEquiv⁻¹‖ (1 + |k| ‖m‖)`, one power per
  derivative
* `physicalField`: the physical field `x ↦ f(cylinderGraph k m x)` on ℝ³

## Main results

* `physicalField_eq_euclidean`: the physical field is the Euclidean lift at the origin composed with
  the graph coordinates
* `physicalField_contDiff`: the physical field of a smooth cylinder field is smooth

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPhysicalTensor

open Set MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.CylinderCoordinates Euler.CylinderSobolev Euler.GraphPullback Euler.GraphPressurePotential
open scoped ContDiff

/-- The graph map `x ↦ (x, k m · x)` written in the Euclidean coordinates of the cover. -/
def graphCoordinates (k : ℝ) (m : ℝ^3) : ℝ^3 →L[ℝ] ℝ^4 :=
  coordinateEquiv.symm.toContinuousLinearMap.comp (graphMap k m)

/-- The graph coordinates recover the graph map under the coordinate equivalence. -/
private theorem coordinateEquiv_graphCoordinates (k : ℝ) (m x : ℝ^3) :
    coordinateEquiv (graphCoordinates k m x) = graphMap k m x :=
  coordinateEquiv.apply_symm_apply _

/-- The frequency factor `‖coordinateEquiv⁻¹‖ (1 + |k| ‖m‖)`, one power per derivative. -/
@[expose] def frequencyFactor (k : ℝ) (m : ℝ^3) : ℝ :=
  ‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+|k| * ‖m‖)

/-- The frequency factor is nonnegative. -/
theorem frequencyFactor_nonneg (k : ℝ) (m : ℝ^3) : 0 ≤ frequencyFactor k m := by cas

/-- The graph map has norm at most `1 + |k| ‖m‖`. -/
theorem graphMap_norm_le (k : ℝ) (m : ℝ^3) : ‖graphMap k m‖ ≤ 1+|k| * ‖m‖ := by
  apply (graphMap k m).opNorm_le_bound (by positivity)
  intro x
  rw [graphMap_apply,Prod.norm_def]
  apply max_le
  · nlinarith [norm_nonneg x,mul_nonneg (abs_nonneg k) (norm_nonneg m)]
  · have hi := norm_inner_le_norm (𝕜 := ℝ) m x
    rw [norm_mul,Real.norm_eq_abs]
    calc
      |k| * ‖inner ℝ m x‖ ≤ |k| * (‖m‖*‖x‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg k)
      _ ≤ (1+|k| * ‖m‖)*‖x‖ := by nlinarith [norm_nonneg x]

/-- The graph coordinates have norm at most the frequency factor. -/
private theorem graphCoordinates_norm_le (k : ℝ) (m : ℝ^3) :
    ‖graphCoordinates k m‖ ≤ frequencyFactor k m :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (graphMap_norm_le k m) (norm_nonneg _))

variable (P : ℝ) [Fact (0 < P)]

/-- The physical field `x ↦ f(cylinderGraph k m x)` on ℝ³. -/
@[expose] def physicalField (k : ℝ) (m : ℝ^3) (f : LiftDomain P → ℝ^3) : ℝ^3 → ℝ^3 :=
  fun x ↦ f (cylinderGraph P k m x)

omit [Fact (0 < P)] in
/-- The physical field is the Euclidean lift at the origin composed with the graph coordinates. -/
private theorem physicalField_eq_euclidean (k : ℝ) (m : ℝ^3) (f : LiftDomain P → ℝ^3) :
    physicalField P k m f = euclideanLift P f 0 ∘ graphCoordinates k m := by
  funext x
  simp only [Function.comp_apply,euclideanLift,coordinateEquiv_graphCoordinates,
    localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add,graphMap_apply,physicalField,cylinderGraph]

omit [Fact (0 < P)] in
/-- The physical field of a smooth cylinder field is smooth. -/
theorem physicalField_contDiff (k : ℝ) (m : ℝ^3) (f : LiftDomain P → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) :
    ContDiff ℝ ∞ (physicalField P k m f) := by
  rw [physicalField_eq_euclidean]
  exact (euclideanLift_smooth P f hf 0).comp (graphCoordinates k m).contDiff

omit [Fact (0 < P)] in
/-- The `n`-th derivative of the physical field is bounded by `frequencyFactor k m ^ n` times the
sum of the cylinder words at the graph point. -/
theorem physicalTensor_norm_le (k : ℝ) (m : ℝ^3) (f : LiftDomain P → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (physicalField P k m f) x‖ ≤
      frequencyFactor k m ^ n *
        ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖ := by
  have ht := euclideanLift_tensor_norm_le P n f hf 0 (graphCoordinates k m x)
  have he (w : Fin n → Fin 4) :
      euclideanLift P (iteratedFieldDerivative P w f) 0 (graphCoordinates k m x) =
        iteratedFieldDerivative P w f (cylinderGraph P k m x) :=
    (congrFun (physicalField_eq_euclidean P k m (iteratedFieldDerivative P w f)) x).symm
  simp_rw [he] at ht
  rw [physicalField_eq_euclidean,
    (graphCoordinates k m).iteratedFDeriv_comp_right (euclideanLift_smooth P f hf 0) x (by simp)]
  have hc :=
    (iteratedFDeriv ℝ n (euclideanLift P f 0)
        (graphCoordinates k m x)).norm_compContinuousLinearMap_le
    (fun _ : Fin n ↦ graphCoordinates k m)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (euclideanLift P f 0) (graphCoordinates k m x)‖*
        ‖graphCoordinates k m‖^n := hc
    _ ≤ (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖)*
        frequencyFactor k m^n :=
      mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) (graphCoordinates_norm_le k m) n)
        (by positivity) (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
    _ = _ := mul_comm _ _

end Euler.CylinderPhysicalTensor
