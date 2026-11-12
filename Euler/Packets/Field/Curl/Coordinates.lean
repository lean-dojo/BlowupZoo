/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Potential.Regularity
public import Euler.Analysis.Cylinder.Lp.Rectangular.Regularity
public import Euler.Analysis.Cylinder.Sobolev.Basic
public import Euler.Packets.Potential.Multiplier

/-!
# Coordinates of the slow curl

The slow curl of a lifted field applies the curl matrix to the spatial part of the derivative
after the frame change `G`. In coordinates it is the sum over `i` of `crossLeft (Gᵀ eᵢ)` applied
to the derivative in direction `i + 1`, so each coefficient `curlCoefficient i G` has norm at
most `‖G‖`. The same coefficients lifted to time-dependent bounded paths keep their translation
smoothness and their derivative bounds.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPiola

open Set ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace Euler.PacketCrossProduct
  Euler.CylinderSobolev Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- The coefficient of one spatial derivative in the slow curl. -/
@[expose] def curlCoefficient (i : Fin 3) : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3) :=
  crossOperator.comp ((ContinuousLinearMap.apply ℝ ℝ^3 (EuclideanSpace.single i 1)).comp
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
      : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3)))

/-- The `i`-th curl coefficient is the cross product with `Gᵀ eᵢ`. -/
@[simp] private theorem curlCoefficient_apply (i : Fin 3) (G : ℝ^3 →L[ℝ] ℝ^3) :
    curlCoefficient i G = crossLeft (G.adjoint (EuclideanSpace.single i 1)) := rfl

/-- The curl coefficient map has operator norm at most one. -/
private theorem curlCoefficient_norm (i : Fin 3) : ‖curlCoefficient i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro G
  rw [curlCoefficient_apply, one_mul]
  calc
    ‖crossLeft (G.adjoint (EuclideanSpace.single i 1))‖ ≤
        ‖G.adjoint (EuclideanSpace.single i 1)‖ := crossLeft_norm_le _
    _ ≤ ‖G.adjoint‖*‖EuclideanSpace.single i (1 : ℝ)‖ := G.adjoint.le_opNorm _
    _ = ‖G‖ := by simp only [PiLp.norm_single, norm_one, mul_one, LinearIsometryEquiv.norm_map]

/-- The derivative composed with the spatial frame change, written as a sum of rank-one maps. -/
private theorem slowDerivative_coordinates (D : LiftTangent →L[ℝ] ℝ^3) (G : ℝ^3 →L[ℝ] ℝ^3) :
    D.comp ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp G) =
      ∑ i : Fin 3, rankOne ℝ (D (standardDirection i.succ))
        (G.adjoint (EuclideanSpace.single i 1)) := by
  have he (v : ℝ^3) :
      (∑ i : Fin 3, ⟪G.adjoint (EuclideanSpace.single i 1), v⟫_ℝ •
        standardDirection i.succ) = (G v, 0) := by
    simp_rw [G.adjoint_inner_left, standardDirection_succ]
    apply Prod.ext
    · change (∑ i : Fin 3, ⟪EuclideanSpace.single i 1, G v⟫_ℝ • EuclideanSpace.single i 1) = G v
      ext j
      simp [EuclideanSpace.inner_single_left, Pi.single_apply]
    · simp [Fin.sum_univ_succ]
  apply ContinuousLinearMap.ext
  intro v
  change D (G v, 0) = ∑ i : Fin 3, ⟪G.adjoint (EuclideanSpace.single i 1), v⟫_ℝ •
    D (standardDirection i.succ)
  rw [← he v, map_sum]
  simp only [map_smul]

/-- The slow curl is a sum of three rectangular coefficient products. -/
theorem curlLinear_coordinates (D : LiftTangent →L[ℝ] ℝ^3) (G : ℝ^3 →L[ℝ] ℝ^3) :
    Core.SpatialCurl.curlLinear (D.comp ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp G)) =
      ∑ i : Fin 3, curlCoefficient i G (D (standardDirection i.succ)) := by
  rw [slowDerivative_coordinates]
  change Core.SpatialCurl.curlLinear (∑ i : Fin 3, rankOne ℝ (D (standardDirection i.succ))
    (G.adjoint (EuclideanSpace.single i 1))) = _
  rw [map_sum]
  simp only [curlLinear_rankOne, curlCoefficient_apply, crossLeft_apply]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- The curl coefficient applied pointwise to a continuous path of bounded coefficient fields. -/
@[expose] def curlCoefficientPath (i : Fin 3) :
    C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) :=
  ((curlCoefficient i).compLeftContinuousBounded ℝ^3).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise evaluation of the curl coefficient path. -/
@[simp] theorem curlCoefficientPath_apply (i : Fin 3)
    (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3)) (t : K) (y : ℝ^3) :
    curlCoefficientPath i G t y = curlCoefficient i (G t y) := by rfl

/-- The curl coefficient path map has operator norm at most one. -/
private theorem curlCoefficientPath_norm (i : Fin 3) : ‖curlCoefficientPath (K := K) i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro G
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg G)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg G)).mpr
  intro y
  change ‖curlCoefficient i (G t y)‖ ≤ ‖G‖
  exact ((curlCoefficient i).le_of_opNorm_le (curlCoefficient_norm i) (G t y)).trans
    (by simpa only [one_mul] using ((G t).norm_coe_le_norm y).trans (G.norm_coe_le_norm t))

omit [CompactSpace K] in
/-- The curl coefficient path commutes with spatial translation. -/
private theorem curlCoefficientPath_translation (i : Fin 3)
    (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3)) (a : ℝ^3) :
    translateCoefficientPath (curlCoefficientPath i G) a =
      curlCoefficientPath i (translateCoefficientPath G a) := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro y
  rfl

/-- A smooth translation orbit stays smooth under the curl coefficient path. -/
theorem curlCoefficientPath_orbit (i : Fin 3) (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G)) :
    ContDiff ℝ ∞ (translateCoefficientPath (curlCoefficientPath i G)) := by
  have he : translateCoefficientPath (curlCoefficientPath i G) =
      fun a ↦ curlCoefficientPath i (translateCoefficientPath G a) :=
    funext (curlCoefficientPath_translation i G)
  rw [he]
  exact (curlCoefficientPath i).contDiff.comp hG

/-- Derivative bounds of the translation orbit pass to the curl coefficient path with the same
constant. -/
theorem curlCoefficientPath_bound (i : Fin 3) (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (curlCoefficientPath i G)) a‖ ≤ C := by
  have he : translateCoefficientPath (curlCoefficientPath i G) =
      fun a ↦ curlCoefficientPath i (translateCoefficientPath G a) :=
    funext (curlCoefficientPath_translation i G)
  rw [he]
  have h := (curlCoefficientPath (K := K) i).norm_iteratedFDeriv_comp_left
    (hG.contDiffAt (x := a)) (n := n) (by simp)
  exact h.trans ((mul_le_mul_of_nonneg_right (curlCoefficientPath_norm i) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb a))

end Euler.PacketPiola
