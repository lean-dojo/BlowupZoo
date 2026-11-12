/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Differentiation.Derivative
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth dependence of the cutoff operators on translation

Using the Taylor controls of `Euler.Mean.Boundary.Differentiation.Derivative`, every operation `L`
on cutoffs that is linear and bounded by `cutoffBound` has a Fréchet derivative along translations,
given by `L` of the directional derivative of the cutoff. Iterating, the families `a ↦ cutoffCurl
(τ_a χ)` and `a ↦ weakPotential (τ_a χ)` are smooth. This is the spatial regularity of the boundary
term in (3.21).

## Main definitions

* `cutoffDirectionalMap`: the derivative `v ↦ L (∂_v χ)` of a linear cutoff operation along
  translations.

## Main results

* `cutoffOperation_hasFDerivAt`: Fréchet derivative of `b ↦ L (τ_b χ)` for a bounded linear cutoff
  operation `L`.
* `cutoffOperation_contDiff`: such families are smooth.
* `cutoffCurl_contDiff`: the translated cutoff curls form a smooth family.
* `weakPotential_contDiff`: the translated weak potentials form a smooth family.
* `mixedBoundaryOperator_contDiff`: the mixed boundary operator with both cutoffs translated is
  smooth.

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

open MeasureTheory InnerProductSpace Filter
open scoped ContDiff Topology

/-- Translating twice is translating by the sum. -/
private theorem Cutoff.translate_add (χ : Cutoff) (a b : ℝ^3) :
    (χ.translate a).translate b = χ.translate (a+b) := by
  apply Cutoff.ext
  funext x
  change χ.field ((x+b)+a) = χ.field (x+(a+b))
  congr 1
  abel

/-- Directional derivative commutes with translation of the cutoff. -/
theorem Cutoff.directional_translate (χ : Cutoff) (a b : ℝ^3) :
    (χ.translate b).directional a = (χ.directional a).translate b := by
  apply Cutoff.ext
  funext x
  change (fderiv ℝ (fun y ↦ χ.field (y+b)) x) a = (fderiv ℝ χ.field (x+b)) a
  rw [fderiv_comp_add_right]

/-- The directional derivative of a cutoff is additive in the direction. -/
private theorem Cutoff.directional_add (χ : Cutoff) (a b : ℝ^3) :
    χ.directional (a+b) = (χ.directional a).add (χ.directional b) := by
  apply Cutoff.ext
  exact funext fun x ↦ (fderiv ℝ χ.field x).map_add a b

/-- The directional derivative of a cutoff is homogeneous in the direction. -/
private theorem Cutoff.directional_smul (χ : Cutoff) (c : ℝ) (a : ℝ^3) :
    χ.directional (c • a) = (χ.directional a).scale c := by
  apply Cutoff.ext
  exact funext fun x ↦ (fderiv ℝ χ.field x).map_smul c a

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative with respect to a translation parameter of an operation linear in the cutoff. -/
@[expose] def cutoffDirectionalMap (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ) (χ : Cutoff) : ℝ^3 →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ L (χ.directional a)
      map_add' := fun a b ↦ by rw [Cutoff.directional_add, hadd]
      map_smul' := fun c a ↦ by rw [Cutoff.directional_smul, hsmul]; rfl }

/-- The directional map sends `a` to the operation applied to `∂_a χ`. -/
@[simp] theorem cutoffDirectionalMap_apply (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ) (χ : Cutoff) (a : ℝ^3) :
    cutoffDirectionalMap L hadd hsmul χ a = L (χ.directional a) := by rfl

/-- For a linear cutoff operation `L`, `L` of the Taylor error between `τ_a χ` and `τ_b χ` is
the first-order Taylor remainder of `a ↦ L(τ_a χ)`. -/
private theorem cutoffOperation_differenceError (L : Cutoff → E)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ) (χ : Cutoff) (a b : ℝ^3) :
    L ((χ.translate a).differenceError (b-a) 1) =
      L (χ.translate b) - L (χ.translate a) - L ((χ.translate a).directional (b-a)) := by
  rw [Cutoff.differenceError, hsub, Cutoff.differenceQuotient, hsmul, hsub]
  simp only [inv_one, one_smul, Cutoff.translate_add, add_sub_cancel]

/-- For an operation `L` on cutoffs that is linear and bounded by `cutoffBound`, the map `b ↦ L (τ_b
χ)` has Fréchet derivative `cutoffDirectionalMap L` at `τ_a χ`. -/
theorem cutoffOperation_hasFDerivAt (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ) (χ : Cutoff) (a : ℝ^3) :
    HasFDerivAt (fun b : ℝ^3 ↦ L (χ.translate b))
      (cutoffDirectionalMap L hadd hsmul (χ.translate a)) a := by
  obtain ⟨R, M₂, M₃, hM₂, hM₃, hs, h₂, h₃⟩ := (χ.translate a).exists_taylor_controls
  have hstep : ∀ᶠ b : ℝ^3 in 𝓝 a, ‖b-a‖ ≤ 1 := by
    have hc : ContinuousAt (fun b : ℝ^3 ↦ ‖b-a‖) a := by fun_prop
    exact (hc.eventually (gt_mem_nhds (by simp : ‖a-a‖ < 1))).mono (fun _ h ↦ h.le)
  have hrem (b : ℝ^3) (hb : ‖b-a‖ ≤ 1) :
      ‖L (χ.translate b) - L (χ.translate a) -
        cutoffDirectionalMap L hadd hsmul (χ.translate a) (b-a)‖ ≤
          cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖^2 := by
    rw [cutoffDirectionalMap_apply, ← cutoffOperation_differenceError L hsmul hsub]
    have H := (hbound _).trans
      (cutoffBound_differenceError (χ.translate a) R M₂ M₃ hs h₂ h₃
        (b-a) 1 one_ne_zero (by simpa only [one_smul] using hb))
    simpa only [abs_one, mul_one] using H
  -- The quadratic Taylor remainder is little-o of the parameter displacement.
  apply hasFDerivAt_iff_isLittleO.mpr
  refine (Asymptotics.IsBigO.of_bound (cutoffDifferenceConstant R M₂ M₃) ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub a (by norm_num : 1 < 2))
  filter_upwards [hstep] with b hb
  simpa only [norm_pow, norm_norm] using hrem b hb

/-- An operation on cutoffs that is linear and bounded by `cutoffBound` is smooth along
translations: `a ↦ L (τ_a χ)` is `C^∞`. -/
theorem cutoffOperation_contDiff (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ) (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ L (χ.translate a)) := by
  have hnat : ∀ n : ℕ, ∀ ψ : Cutoff, ContDiff ℝ n (fun a : ℝ^3 ↦ L (ψ.translate a)) := by
    intro n
    induction n with
    | zero =>
      intro ψ
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun a ↦ (cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound ψ a).continuousAt))
    | succ n ih =>
      intro ψ
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun a ↦ cutoffDirectionalMap L hadd hsmul (ψ.translate a), ?_,
        fun a ↦ cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound ψ a⟩
      apply contDiff_clm_apply_iff.mpr
      intro b
      simpa only [cutoffDirectionalMap_apply, Cutoff.directional_translate] using ih
          (ψ.directional b)
  exact contDiff_iff_forall_nat_le.mpr (fun n _ ↦ hnat n χ)

end LinearCutoffOperation

/-- The translated cutoff curls form a smooth family in operator norm. -/
theorem cutoffCurl_contDiff (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ cutoffCurl (χ.translate a)) :=
  cutoffOperation_contDiff cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le χ

/-- The translated weak potentials form a smooth family in operator norm. -/
theorem weakPotential_contDiff (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ weakPotential (χ.translate a)) :=
  cutoffOperation_contDiff weakPotential weakPotential_add weakPotential_scale weakPotential_sub
    weakPotential_operatorNorm_le χ

/-- Joint translation of both cutoffs is smooth in the full three-dimensional parameter. -/
theorem mixedBoundaryOperator_contDiff (χ ψ : Cutoff) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦
      mixedBoundaryOperator (χ.translate a) (ψ.translate a)) :=
  (cutoffCurl_contDiff χ).clm_comp (weakPotential_contDiff ψ)

end EulerMeanBoundary
