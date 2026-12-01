/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Operator

/-!
# The curl as a bounded map on gradient tensors

The curl of a field is an antisymmetrization of its gradient, so it extends to a bounded map on
L² gradient tensors. The curl tensor is written through coordinate insertions, and the field
`w` of (3.23) is bounded by the weak potential.

## Main definitions

* `curlTensor`: the curl on L² gradient tensors.
* `potentialCurl`: the field `w` of (3.23).

## Main results

* `curlTensor_test_ae`: on tests it is the classical curl.
* `norm_potentialCurl_le`: `‖w‖ ≤ 6 ‖φ‖` for the weak potential `φ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCurlTensor

open MeasureTheory EulerMeanSolenoidal EulerMeanCutoffCurl Euler.MeanGradientTest EulerMeanBoundary
open scoped ContDiff ENNReal NNReal

/-- The linear map `v ↦ v_j eᵢ`. -/
def coordinateInsertion (i j : Fin 3) : ℝ^3 →L[ℝ] ℝ^3 :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

/-- Coordinate insertion has norm at most one. -/
private theorem coordinateInsertion_norm_le (i j : Fin 3) : ‖coordinateInsertion i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa [coordinateInsertion, ContinuousLinearMap.smulRight_apply, norm_smul]
      using PiLp.norm_apply_le v j

/-- Coordinate insertion `u ↦ u_j eᵢ` acting on L². -/
@[expose] def coordinateL2 (i j : Fin 3) : L2 →L[ℝ] L2 :=
  (coordinateInsertion i j).compLpL 2 volume

/-- Coordinate insertion acts pointwise almost everywhere. -/
private theorem coordinateL2_ae (i j : Fin 3) (u : L2) :
    coordinateL2 i j u =ᵐ[volume] fun x ↦ (u x j) • EuclideanSpace.single i 1 :=
  (coordinateInsertion i j).coeFn_compLpL (p := 2) (μ := volume) u

/-- Coordinate insertion does not increase the L² norm. -/
private theorem coordinateL2_apply_norm_le (i j : Fin 3) (u : L2) : ‖coordinateL2 i j u‖ ≤ ‖u‖ := by
  refine ((coordinateInsertion i j).norm_compLp_le u).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (coordinateInsertion_norm_le i j)
      (norm_nonneg u)

/-- The curl of a gradient tensor: each component is the difference of two off-diagonal entries.
-/
@[expose] def curlTensor : GradientTensor →L[ℝ] L2 :=
  ∑ i : Fin 3,
    ((coordinateL2 i (i+2)).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ L2) (i+1)) -
      (coordinateL2 i (i+1)).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ L2) (i+2)))

/-- The curl tensor as a sum of coordinate insertions of gradient columns. -/
private theorem curlTensor_apply (G : GradientTensor) :
    curlTensor G = ∑ i : Fin 3,
      (coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))) := by rfl

/-- The curl tensor has norm at most six. The constant is not sharp. -/
private theorem curlTensor_norm_le (G : GradientTensor) : ‖curlTensor G‖ ≤ 6 * ‖G‖ := by
  rw [curlTensor_apply]
  calc
    _ ≤ ∑ i : Fin 3, ‖coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, 2 * ‖G‖ := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := (coordinateL2_apply_norm_le i (i+2) (G (i+1))).trans (PiLp.norm_apply_le G (i+1))
      have h2 := (coordinateL2_apply_norm_le i (i+1) (G (i+2))).trans (PiLp.norm_apply_le G (i+2))
      exact (norm_sub_le _ _).trans (by linarith)
    _ = 6 * ‖G‖ := by simp; ring

/-- The curl tensor is almost everywhere the pointwise curl of the gradient columns. -/
private theorem curlTensor_ae (G : GradientTensor) :
    curlTensor G =ᵐ[volume] fun x ↦ WithLp.toLp 2 (fun i : Fin 3 ↦
      (G (i+1) x) (i+2) - (G (i+2) x) (i+1)) := by
  rw [curlTensor_apply]
  have hpart (i : Fin 3) :
      (coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))) =ᵐ[volume]
        fun x ↦ ((G (i+1) x) (i+2) - (G (i+2) x) (i+1)) • EuclideanSpace.single i 1 := by
    filter_upwards [Lp.coeFn_sub (coordinateL2 i (i+2) (G (i+1)))
      (coordinateL2 i (i+1) (G (i+2))), coordinateL2_ae i (i+2) (G (i+1)),
      coordinateL2_ae i (i+1) (G (i+2))] with x hs h1 h2
    simp only [Pi.sub_apply] at hs
    rw [hs, h1, h2, sub_smul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin 3 ↦ coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))),
    ae_all_iff.mpr hpart] with x hs hp
  simp only [Finset.sum_apply] at hs
  rw [hs]
  simp_rw [hp]
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- On test gradients the curl tensor is the classical curl. -/
theorem curlTensor_test_ae (f : Test) :
    curlTensor (testGradient f) =ᵐ[volume] vectorCurl (f : ℝ^3 → ℝ^3) := by
  filter_upwards [curlTensor_ae (testGradient f),
    ae_all_iff.mpr (fun i ↦ derivativeColumn_ae f i)] with x hc hd
  rw [hc, vectorCurl_eq_matrix _ x ((f.smooth.differentiable (by simp)).differentiableAt)]
  ext i
  change (derivativeColumn f (i+1) x) (i+2) - (derivativeColumn f (i+2) x) (i+1) = _
  rw [hd, hd, Core.SpatialCurl.curlLinear_apply]

/-- The field `w = N curl (χ curl z)` used for (3.23), the curl of the weak potential. -/
@[expose] def potentialCurl (χ : Cutoff) (z : L2) : L2 :=
  curlTensor (weakPotential χ z : GradientTensor)

/-- The curl field `w` is bounded by six times the weak potential. -/
theorem norm_potentialCurl_le (χ : Cutoff) (z : L2) :
    ‖potentialCurl χ z‖ ≤ 6 * ‖weakPotential χ z‖ :=
  curlTensor_norm_le (weakPotential χ z : GradientTensor)

end Euler.MeanCurlTensor
