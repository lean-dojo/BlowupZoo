/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Bounded.Basic

/-!
# Geometry of the bounded frame and normal

The fields `Q = FR⊥` and `m = F⁻ᵀm₀` of §3.4 satisfy the tangency, range and strain identities
and the quantitative lower bound on the normal used by the transverse solver. The only inputs
are the deformation and its pointwise inverse.

## Main definitions

* `normalMap`: the linear map `A ↦ Aᵀ m₀`.
* `normalCoefficient`: the normal field `m = F⁻ᵀ m₀`.

## Main results

* `coefficient_tangent`: `F R⊥` maps into `m⊥`.
* `coefficient_range`: every vector of `m⊥` lies in the range of `F R⊥`.
* `coefficient_strain`: `F_t = M F` gives `(F R⊥)_t = M F R⊥`.
* `normalCoefficient_lower`: `B⁻² ≤ ‖m‖²` when `‖F‖ ≤ B`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseBoundedFrame

open Set ContinuousLinearMap InnerProductSpace Euler.TransverseFrameCoordinates
open scoped BoundedContinuousFunction ContDiff

variable (m₀ : ℝ^3)

/-- The linear map sending `F⁻¹` to `F⁻ᵀ m₀`. -/
@[expose] def normalMap : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] ℝ^3 :=
  (ContinuousLinearMap.apply ℝ ℝ^3 m₀).comp
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap :
      (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3))

/-- The normal map sends `A` to `Aᵀ m₀`. -/
@[simp] theorem normalMap_apply (A : ℝ^3 →L[ℝ] ℝ^3) : normalMap m₀ A = A.adjoint m₀ := by rfl

/-- The normal map has norm at most one when `‖m₀‖ = 1`. -/
theorem norm_normalMap_le (hm₀ : ‖m₀‖ = 1) : ‖normalMap m₀‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖A.adjoint m₀‖ ≤ 1*‖A‖
  have h := A.adjoint.le_opNorm m₀
  simpa only [hm₀,mul_one,one_mul,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.norm_map] using h

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The normal has the spatial jets inherited from the inverse deformation. -/
@[expose] def normalCoefficient (FInv : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)) :
    SmoothTimeField K ℝ^3 ℝ^3 := SmoothTimeField.map (normalMap m₀) FInv

/-- The normal coefficient is `m = F⁻ᵀ m₀` pointwise. -/
@[simp] private theorem normalCoefficient_apply (FInv : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (t : K) (x : ℝ^3) : (normalCoefficient m₀ FInv).field t x = (FInv.field t x).adjoint m₀ := rfl

/-- Derivative bounds on `F⁻¹` pass to the normal `m`. -/
theorem normalCoefficient_derivative_bound (FInv : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (hm₀ : ‖m₀‖ = 1) (n : ℕ) (C : ℝ)
    (hF : ∀ t x, ‖iteratedFDeriv ℝ n (FInv.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C)
    (t : K) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n ((normalCoefficient m₀ FInv).field t : ℝ^3 → ℝ^3) x‖ ≤ C :=
  SmoothTimeField.map_derivative_bound (normalMap m₀) (norm_normalMap_le m₀ hm₀) FInv n C hF t x

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (R : U ≃ₗᵢ[ℝ] referencePlane m₀)
  (F FInv : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))

/-- The frame `FR⊥` maps into the plane orthogonal to `m = F⁻ᵀm₀`. -/
theorem coefficient_tangent
    (hInv : ∀ t x v, FInv.field t x (F.field t x v) = v) (t : K) (x : ℝ^3) (v : U) :
    ⟪(normalCoefficient m₀ FInv).field t x, (coefficient m₀ R F).field t x v⟫_ℝ = 0 := by
  rw [normalCoefficient_apply,coefficient_apply,adjoint_inner_left,hInv]
  have h := (R v).property
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at h

/-- Every vector orthogonal to `m` lies in the range of `FR⊥`. -/
theorem coefficient_range
    (hInv : ∀ t x v, F.field t x (FInv.field t x v) = v)
    (t : K) (x η : ℝ^3) (hη : ⟪(normalCoefficient m₀ FInv).field t x, η⟫_ℝ = 0) :
    ∃ v, (coefficient m₀ R F).field t x v = η := by
  have hmem : FInv.field t x η ∈ referencePlane m₀ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa only [normalCoefficient_apply,adjoint_inner_left] using hη
  let z : referencePlane m₀ := ⟨FInv.field t x η,hmem⟩
  refine ⟨R.symm z,?_⟩
  rw [coefficient_apply,R.apply_symm_apply]
  exact hInv t x η

/-- If `F_t = M F`, then the frame derivative is `M` applied to the frame. -/
theorem coefficient_strain (F₁ M : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (hFlow : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v)) (t : K) (x : ℝ^3) :
    (coefficient m₀ R F₁).field t x = (M.field t x).comp ((coefficient m₀ R F).field t x) := by
  apply ContinuousLinearMap.ext
  intro v
  exact hFlow t x (R v : ℝ^3)

/-- If `F⁻¹ F = 1` and `‖F‖ ≤ B` pointwise, then `B⁻² ≤ ‖m‖²`. -/
theorem normalCoefficient_lower (hm₀ : ‖m₀‖ = 1)
    (hInv : ∀ t x v, FInv.field t x (F.field t x v) = v)
    (B : ℝ) (hB : 0 < B) (hFnorm : ∀ t x, ‖F.field t x‖ ≤ B) (t : K) (x : ℝ^3) :
    (B⁻¹) ^ 2 ≤ ‖(normalCoefficient m₀ FInv).field t x‖ ^ 2 := by
  have he : (F.field t x).adjoint ((normalCoefficient m₀ FInv).field t x) = m₀ := by
    apply ext_inner_right ℝ
    intro v
    rw [adjoint_inner_left,normalCoefficient_apply,adjoint_inner_left,hInv]
  have hnorm : ‖(F.field t x).adjoint‖ = ‖F.field t x‖ :=
    ContinuousLinearMap.adjoint.norm_map (F.field t x)
  have hn : 1 ≤ B*‖(normalCoefficient m₀ FInv).field t x‖ := by
    calc
      1 = ‖(F.field t x).adjoint ((normalCoefficient m₀ FInv).field t x)‖ := by rw [he,hm₀]
      _ ≤ ‖(F.field t x).adjoint‖*‖(normalCoefficient m₀ FInv).field t x‖ :=
        (F.field t x).adjoint.le_opNorm _
      _ ≤ B*‖(normalCoefficient m₀ FInv).field t x‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (hFnorm t x) (norm_nonneg _)
  have hd : B⁻¹ ≤ ‖(normalCoefficient m₀ FInv).field t x‖ := by
    rw [← one_div]
    exact (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hn)
  exact (sq_le_sq₀ (inv_nonneg.mpr hB.le) (norm_nonneg _)).2 hd

end Euler.TransverseBoundedFrame
