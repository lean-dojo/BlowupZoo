/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.Vorticity

/-!
# Coordinates of velocity and vorticity

The scalar coordinates of a smooth velocity field are smooth `L²` fields with norms and jets
bounded by those of the velocity. For a divergence-free velocity the Laplacian of each
coordinate is a combination of first derivatives of the vorticity coordinates. An operator
on `ℝ³` whose nine entries are at most `K` has norm at most `9K`. These are the coordinate
facts behind the logarithmic vorticity control of §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open PDE (partialDeriv)
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap Laplacian EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanCutoffCurl EulerMeanVectorIdentities
  Finset
open scoped ContDiff Gradient
open PDE

/-- The `j`-th coordinate of a smooth velocity field. -/
def componentField (A : SmoothL2Field ℝ^3) (j : Fin 3) : SmoothL2Field ℝ :=
  mapField (EuclideanSpace.proj j) A

/-- Pointwise formula for `componentField`. -/
@[simp] theorem componentField_apply (A : SmoothL2Field ℝ^3) (j : Fin 3) (x : ℝ^3) :
    (componentField A j).field x = A.field x j := by rfl

/-- A coordinate has `L²` norm at most that of the field. -/
theorem componentField_toLp_norm (A : SmoothL2Field ℝ^3) (j : Fin 3) :
    ‖(componentField A j).toLp‖ ≤ ‖A.toLp‖ :=
  (mapField_norm_le (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ) A).trans
    ((mul_le_mul_of_nonneg_right (norm_proj_le j) (norm_nonneg _)).trans_eq (one_mul _))

/-- The jets of a coordinate are bounded by those of the field. -/
theorem componentField_jetLp_norm (A : SmoothL2Field ℝ^3) (j : Fin 3) (n : ℕ) :
    ‖(componentField A j).jetLp n‖ ≤ ‖A.jetLp n‖ := by
  have hJ : ‖jetPostcompose (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ) n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    change ‖(EuclideanSpace.proj j).compContinuousMultilinearMap F‖ ≤ 1 * ‖F‖
    exact ((EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).norm_compContinuousMultilinearMap_le F).trans
      (mul_le_mul_of_nonneg_right (norm_proj_le j) (norm_nonneg _))
  change ‖(mapField (EuclideanSpace.proj j) A).jetLp n‖ ≤ _
  rw [jetLp_mapField]
  exact ((jetPostcompose (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ) n).norm_compLp_le
      (A.jetLp n)).trans
    ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (one_mul _))

/-- Partial derivatives of a coordinate are coordinates of the derivative. -/
theorem componentField_partial (A : SmoothL2Field ℝ^3) (j i : Fin 3) (x : ℝ^3) :
    (∂[i] (componentField A j).field) x = (fderiv ℝ A.field x (basisVector i)) j :=
  (partialDeriv_apply i j (A.smooth.differentiable (by simp) x)).symm

/-- The Laplacian of a velocity coordinate in terms of the vorticity, for divergence-free fields. -/
theorem componentField_laplacian (A : SmoothL2Field ℝ^3)
    (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0) (j : Fin 3) (x : ℝ^3) :
    Δ (componentField A j).field x =
      (∂[j + 2] (componentField (vorticityField A) (j + 1)).field) x -
        (∂[j + 1] (componentField (vorticityField A) (j + 2)).field) x := by
  have hz : ∇ (EulerSmoothLimit.divergence A.field) x = 0 := by
    rw [show EulerSmoothLimit.divergence A.field = (fun _ : ℝ^3 ↦ (0 : ℝ)) from funext hdiv]
    exact gradient_fun_const x 0
  have hc := congrArg (fun y : ℝ^3 ↦ y j) (congrFun (vectorCurl_vectorCurl A.field A.smooth) x)
  change (vectorCurl (vectorCurl A.field) x) j =
      (∇ (EulerSmoothLimit.divergence A.field) x - Δ A.field x) j at hc
  rw [hz, zero_sub, PiLp.neg_apply, vector_laplacian_coordinate A.field A.smooth x j] at hc
  have hv (i : Fin 3) : (componentField (vorticityField A) i).field =
      fun y ↦ vectorCurl A.field y i := by
    funext y
    rw [componentField_apply, vorticityField_apply]
  rw [hv (j + 1), hv (j + 2)]
  change Δ (fun y ↦ A.field y j) x = _
  change partialDeriv (j + 1) (fun y ↦ vectorCurl A.field y (j + 2)) x -
      partialDeriv (j + 2) (fun y ↦ vectorCurl A.field y (j + 1)) x =
        -(Δ (fun y ↦ A.field y j) x) at hc
  linarith

/-- `‖L‖ ≤ 3K` when every entry `(L eᵢ)ⱼ` has absolute value at most `K`: every column has norm
at most `√3 K`, and `∑ |vᵢ| ≤ √3 ‖v‖`. -/
theorem operator_norm_le_of_entries (L : ℝ^3 →L[ℝ] ℝ^3) (K : ℝ) (hK : 0 ≤ K)
    (hentries : ∀ i j : Fin 3, ‖(L (basisVector i)) j‖ ≤ K) : ‖L‖ ≤ 3 * K := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ha (i : Fin 3) : ‖L (basisVector i)‖ ≤ Real.sqrt 3 * K := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hK, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _j : Fin 3, K ^ 2 := sum_le_sum (fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hentries i j) 2)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hK)
  intro v
  have hs : ∑ i : Fin 3, ‖v i‖ ≤ Real.sqrt 3 * ‖v‖ := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 1‖ - ‖v 2‖), sq_nonneg (‖v 0‖ - ‖v 2‖)]
  have hv : (∑ i : Fin 3, (v i) • basisVector i) = v := by
    ext j
    simp [basisVector, Pi.single_apply]
  have hLv : L v=∑ i : Fin 3, (v i) • L (basisVector i) := by
    calc
      L v = L (∑ i : Fin 3, (v i) • basisVector i) := congrArg L hv.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hLv]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin 3, ‖v i‖ * (Real.sqrt 3 * K) := by
      apply sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)
    _ = (∑ i : Fin 3, ‖v i‖) * (Real.sqrt 3 * K) := by rw [sum_mul]
    _ ≤ (Real.sqrt 3 * ‖v‖) * (Real.sqrt 3 * K) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.sqrt_nonneg 3) hK)
    _ = _ := by linear_combination (‖v‖ * K) * h3

end EulerOrdinarySobolev
