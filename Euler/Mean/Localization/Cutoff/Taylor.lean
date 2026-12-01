/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Localization.Cutoff.DifferenceBound
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Taylor remainders for smooth cutoffs

For the spatial regularity of the boundary operator, difference quotients of a cutoff must converge
to its directional derivative in the cutoff norm. The first-order Taylor remainder is bounded by the
second derivative. The directional derivative and the difference error are cutoffs, and the error
tends to zero in the norm that controls the boundary operator.

## Main definitions

* `Cutoff.directional`: the directional derivative of a cutoff.
* `Cutoff.differenceError`: the difference quotient minus the directional derivative.

## Main results

* `cutoffBound_differenceError`: the difference error is `O(|h|)` in the cutoff bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerMeanCutoffCurl
open scoped ContDiff ENNReal

-- Fix the canonical structures before forming the third nested operator space.
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) := inferInstance

local instance cutoffThirdDerivativeNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ℝ^3) (F := ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ) := inferInstance

/-- If `‖D²f‖ ≤ M` everywhere, then `|f(x + v) - f(x) - Df(x) v| ≤ M |v|²`. -/
theorem norm_linearization_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ^3 → E) (hf : ContDiff ℝ ∞ f) (M : ℝ)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x v : ℝ^3) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  have hM : 0 ≤ M := le_trans (by positivity) (hD₂ 0)
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdifference (y : ℝ^3) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (s := Set.univ) (fun z _ ↦ hdf z) (fun z _ ↦ hD₂ z)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ^3)) (Set.mem_univ x) (Set.mem_univ y)
  have hbound (y : ℝ^3) (hy : y ∈ Metric.closedBall x ‖v‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖v‖ := by
    exact (hdifference y).trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,
      dist_eq_norm] using hy) hM)
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := f) (s := Metric.closedBall x ‖v‖) (C := M * ‖v‖)
    (φ := fderiv ℝ f x) (x := x) (y := x+v)
    (fun y _ ↦ (hf.differentiable (by simp)) y) hbound (convex_closedBall x ‖v‖)
    (by simp) (by simp [dist_eq_norm])
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using H

/-- If `‖D²f‖ ≤ M` everywhere, then `|h⁻¹(f(x + h a) - f(x)) - Df(x) a| ≤ M |h| |a|²`. -/
private theorem norm_differenceQuotient_remainder_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ^3 → E) (hf : ContDiff ℝ ∞ f) (M : ℝ)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (a : ℝ^3) (h : ℝ) (hh : h ≠ 0) (x : ℝ^3) :
    ‖h⁻¹ • (f (x+h•a) - f x) - fderiv ℝ f x a‖ ≤ M * |h| * ‖a‖ ^ 2 := by
  have heq : h⁻¹ • (f (x+h•a) - f x) - fderiv ℝ f x a =
      h⁻¹ • (f (x+h•a) - f x - fderiv ℝ f x (h•a)) := by
    simp only [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [heq, norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    _ ≤ |h|⁻¹ * (M * ‖h•a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_linearization_remainder_le f hf M hD₂ x (h•a))
        (inv_nonneg.mpr (abs_nonneg h))
    _ = M * |h| * ‖a‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      field_simp [abs_ne_zero.mpr hh]

/-- The directional derivative `x ↦ Dχ(x) a` of a cutoff, as a cutoff. -/
@[expose] def Cutoff.directional (χ : Cutoff) (a : ℝ^3) : Cutoff :=
  ⟨fun x ↦ fderiv ℝ χ.field x a,
    (χ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    χ.compact.fderiv_apply ℝ a⟩

/-- The derivative of the directional cutoff is the second derivative applied to `a`. -/
private theorem Cutoff.directional_fderiv (χ : Cutoff) (a x : ℝ^3) :
    fderiv ℝ (χ.directional a).field x = fderiv ℝ (fderiv ℝ χ.field) x a := by
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ (fun y ↦ fderiv ℝ χ.field y a) x) v = _
  have hd : DifferentiableAt ℝ (fderiv ℝ χ.field) x :=
    ((χ.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const a)]
  simpa using χ.smooth.contDiffAt.isSymmSndFDerivAt (by simp) v a

/-- The directional cutoff is supported in the support of the cutoff. -/
theorem Cutoff.directional_support (χ : Cutoff) (a : ℝ^3) :
    tsupport (χ.directional a).field ⊆ tsupport χ.field := tsupport_fderiv_apply_subset ℝ a

/-- The difference of two cutoffs supported in a closed set is supported there. -/
private theorem Cutoff.sub_support (χ ψ : Cutoff) (K : Set ℝ^3) (hK : IsClosed K)
    (hχ : tsupport χ.field ⊆ K) (hψ : tsupport ψ.field ⊆ K) : tsupport (χ.sub ψ).field ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  have h₁ : χ.field x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hn (hχ ht))
  have h₂ : ψ.field x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hn (hψ ht))
  apply hx
  change χ.field x - ψ.field x = 0
  rw [h₁, h₂, sub_self]

/-- For a cutoff supported in `B̄_R` with `|χ| ≤ M₀` and `‖Dχ‖ ≤ M₁`, `cutoffBound χ ≤ 3 C (M₀ + M₁
vol(B̄_R)^{1/3})`. -/
theorem cutoffBound_le_of_support (χ : Cutoff) (R M₀ M₁ : ℝ)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (hb : ∀ x, ‖χ.field x‖ ≤ M₀) (hdb : ∀ x, ‖fderiv ℝ χ.field x‖ ≤ M₁) :
    cutoffBound χ ≤ 3 * cutoffCurlConstant *
      (M₀ + M₁ * (volume (Metric.closedBall (0 : ℝ^3) R)).toReal ^ (1/3 : ℝ)) := by
  have hK := (isCompact_closedBall (0 : ℝ^3) R).measure_ne_top (μ := (volume : Measure ℝ^3))
  have h₀ := lpNorm_le_bound_volume χ.field χ.smooth.continuous.aestronglyMeasurable _ hK
    M₀ ((norm_nonneg _).trans (hb 0)) hb
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hs ht))) (∞ : ℝ≥0∞)
  simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one] at h₀
  have h₁ := lpNorm_le_bound_volume (fderiv ℝ χ.field)
    (χ.smooth.fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable _ hK M₁
    ((norm_nonneg _).trans (hdb 0)) hdb
    (fun x hx ↦ fderiv_of_notMem_tsupport ℝ (fun ht ↦ hx (hs ht))) 3
  norm_num only [ENNReal.toReal_ofNat] at h₁
  unfold cutoffBound
  rw [lpNorm_gradient_eq_fderiv _ χ.smooth]
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
    (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)

/-- The difference between a difference quotient and the directional derivative, as a cutoff. -/
@[expose] def Cutoff.differenceError (χ : Cutoff) (a : ℝ^3) (h : ℝ) : Cutoff :=
  (χ.differenceQuotient a h).sub (χ.directional a)

/-- For short steps, the difference error of a cutoff supported in `B_R` is supported in
`B_{R+1}`. -/
private theorem Cutoff.differenceError_support (χ : Cutoff) (R : ℝ)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (a : ℝ^3) (h : ℝ) (hstep : ‖h • a‖ ≤ 1) :
    tsupport (χ.differenceError a h).field ⊆ Metric.closedBall (0 : ℝ^3) (R+1) := by
  apply Cutoff.sub_support _ _ _ Metric.isClosed_closedBall
  · exact differenceQuotient_support χ R hs a h hstep
  · intro x hx
    have ht := hs (Cutoff.directional_support χ a hx)
    simp only [Metric.mem_closedBall, dist_zero_right] at ht ⊢
    linarith

/-- The derivative of the difference error. -/
private theorem Cutoff.differenceError_fderiv (χ : Cutoff) (a : ℝ^3) (h : ℝ) (x : ℝ^3) :
    fderiv ℝ (χ.differenceError a h).field x =
      h⁻¹ • (fderiv ℝ χ.field (x+h•a) - fderiv ℝ χ.field x) -
        fderiv ℝ (fderiv ℝ χ.field) x a := by
  change fderiv ℝ ((χ.differenceQuotient a h).field - (χ.directional a).field) x = _
  rw [fderiv_sub (f := (χ.differenceQuotient a h).field) (g := (χ.directional a).field)
    ((χ.differenceQuotient a h).smooth.differentiable (by simp) x)
    ((χ.directional a).smooth.differentiable (by simp) x),
    differenceQuotient_fderiv, Cutoff.directional_fderiv]

/-- The cutoff bound of the difference error is at most `cutoffDifferenceConstant R M₂ M₃ · |h|
|a|²` for steps with `|h a| ≤ 1`. -/
theorem cutoffBound_differenceError (χ : Cutoff) (R M₂ M₃ : ℝ)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : ℝ^3) R)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ.field) x‖ ≤ M₂)
    (hD₃ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field)) x‖ ≤ M₃)
    (a : ℝ^3) (h : ℝ) (hh : h ≠ 0) (hstep : ‖h • a‖ ≤ 1) :
    cutoffBound (χ.differenceError a h) ≤ cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2 := by
  have hb (x : ℝ^3) : ‖(χ.differenceError a h).field x‖ ≤ M₂ * |h| * ‖a‖ ^ 2 :=
    norm_differenceQuotient_remainder_le χ.field χ.smooth M₂ hD₂ a h hh x
  have hdb (x : ℝ^3) : ‖fderiv ℝ (χ.differenceError a h).field x‖ ≤ M₃ * |h| * ‖a‖ ^ 2 := by
    rw [Cutoff.differenceError_fderiv]
    exact norm_differenceQuotient_remainder_le (fderiv ℝ χ.field)
      (χ.smooth.fderiv_right (m := ∞) (by simp)) M₃ hD₃ a h hh x
  have H := cutoffBound_le_of_support (χ.differenceError a h) (R+1)
    (M₂ * |h| * ‖a‖ ^ 2) (M₃ * |h| * ‖a‖ ^ 2)
    (Cutoff.differenceError_support χ R hs a h hstep) hb hdb
  refine H.trans_eq ?_
  unfold cutoffDifferenceConstant
  ring

end EulerMeanBoundary
