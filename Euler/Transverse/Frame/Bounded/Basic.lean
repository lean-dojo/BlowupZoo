/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Paths.Coefficient.Map
public import Euler.Transverse.Frame.Source.CoefficientPath

/-!
# The frame as a bounded smooth coefficient path

Restriction to the reference plane is a fixed linear contraction. The fields `F` and `F_t`
therefore give bounded smooth frame fields `Q = FR⊥` of §3.4, with their jets and time
derivative. A pointwise bound on `F⁻¹` gives the uniform frame coercivity used by the Gram
inverse `K_R⁻¹`.

## Main definitions

* `coefficient`: the frame field `F R⊥`.

## Main results

* `coefficient_derivative_bound`: derivative bounds on `F` pass to `F R⊥`.
* `coefficient_lower`: `B⁻² ‖v‖² ≤ ‖F R⊥ v‖²` when `‖F⁻¹‖ ≤ B`.
* `coefficient_hasDerivWithinAt`: the time derivative of `F R⊥` is `F_t R⊥`.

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

open Set ContinuousLinearMap Euler.TransverseFrameCoordinates Euler.TransverseSourceFrame
  Euler.TransverseSourceCoefficientPath Euler.VolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m₀ : ℝ^3) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)

/-- Restricting a matrix to the orthonormal reference plane is a contraction. -/
private theorem norm_referenceRestriction_le : ‖referenceRestriction m₀ R‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖A.comp (referenceEmbedding m₀ R)‖ ≤ 1*‖A‖
  exact (opNorm_comp_le A (referenceEmbedding m₀ R)).trans
    (by simpa only [mul_one,one_mul] using
      mul_le_mul_of_nonneg_left (norm_referenceEmbedding_le m₀ R) (norm_nonneg A))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The frame field `F R⊥`, with its uniformly continuous spatial jets. -/
@[expose] def coefficient (F : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)) :
    SmoothTimeField K ℝ^3 (U →L[ℝ] ℝ^3) :=
  SmoothTimeField.map (referenceRestriction m₀ R) F

/-- The frame coefficient `F R⊥` evaluated at `v`. -/
@[simp] theorem coefficient_apply (F : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (t : K) (x : ℝ^3) (v : U) : (coefficient m₀ R F).field t x v =
    F.field t x (R v : ℝ^3) := by rfl

/-- A pointwise bound on the `n`-th spatial derivative of `F` bounds that of `F R⊥`. -/
theorem coefficient_derivative_bound (F : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (n : ℕ) (C : ℝ)
    (hF : ∀ t x, ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C)
    (t : K) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n ((coefficient m₀ R F).field t : ℝ^3 → U →L[ℝ] ℝ^3) x‖ ≤ C :=
  SmoothTimeField.map_derivative_bound (referenceRestriction m₀ R)
      (norm_referenceRestriction_le m₀ R) F n C hF t x

/-- If `‖F⁻¹‖ ≤ B` pointwise, then `B⁻² ‖v‖² ≤ ‖F R⊥ v‖²`. -/
theorem coefficient_lower (F : SmoothTimeField K ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (FInv : K → ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (B : ℝ) (hB : 0 < B)
    (hInv : ∀ t x v, FInv t x (F.field t x v) = v)
    (hNorm : ∀ t x, ‖FInv t x‖ ≤ B) (t : K) (x : ℝ^3) (v : U) :
    (B⁻¹) ^ 2 * ‖v‖ ^ 2 ≤ ‖(coefficient m₀ R F).field t x v‖ ^ 2 := by
  have hn : ‖v‖ ≤ B*‖(coefficient m₀ R F).field t x v‖ := by
    calc
      ‖v‖ = ‖(R v : ℝ^3)‖ := (R.norm_map v).symm
      _ = ‖FInv t x (F.field t x (R v : ℝ^3))‖ := congrArg norm (hInv t x (R v : ℝ^3)).symm
      _ ≤ ‖FInv t x‖*‖F.field t x (R v : ℝ^3)‖ := (FInv t x).le_opNorm _
      _ ≤ B*‖(coefficient m₀ R F).field t x v‖ :=
        mul_le_mul_of_nonneg_right (hNorm t x) (norm_nonneg _)
  have hdiv : ‖v‖/B ≤ ‖(coefficient m₀ R F).field t x v‖ :=
    (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hn)
  have hs := (sq_le_sq₀ (div_nonneg (norm_nonneg v) hB.le) (norm_nonneg _)).2 hdiv
  simpa only [div_eq_mul_inv,mul_pow,mul_comm] using hs

section Time

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))

/-- If `F_t` is the time derivative of `F`, then `F_t R⊥` is that of `F R⊥`. -/
theorem coefficient_hasDerivWithinAt
    (hF : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath T hT F.field s x)
        (extendPath T hT F₁.field t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ extendPath T hT (coefficient m₀ R F).field s x)
      (extendPath T hT (coefficient m₀ R F₁).field t x) (Icc (0 : ℝ) T) t := by
  -- Outside the closed interval every derivative within it holds.
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · exact (referenceRestriction m₀ R).hasFDerivAt.comp_hasDerivWithinAt t (hF t ht x)
  · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

end Time

end Euler.TransverseBoundedFrame
