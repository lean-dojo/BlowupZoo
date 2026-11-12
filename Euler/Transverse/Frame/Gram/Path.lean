/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Calculus.Inverse.Regularity
import Mathlib.Analysis.Calculus.Deriv.Comp

public import Euler.Transverse.Frame.Gram.Inverse
public import Euler.Analysis.Time.H1.OperatorProduct

/-!
# Time-dependent inverse of a coercive Gram matrix

The inverse `K_R⁻¹` of §3.4 along a time path, and its derivative `-K⁻¹ K_t K⁻¹`, are
constructed from the frame `Q` and a lower bound `c ‖x‖² ≤ ‖Q(t) x‖²`.

## Main definitions

* `gramPath`, `gramDerivativePath`: the paths `K = QᵀQ` and `K_t = Q_tᵀQ + QᵀQ_t`.
* `gramInversePath`, `gramInverseDerivativePath`: the paths `K⁻¹` and `-K⁻¹ K_t K⁻¹`.
* `frameLeftInversePath`, `frameLeftInverseDerivativePath`: the path `K⁻¹ Qᵀ` and its derivative.

## Main results

* `hasDerivWithinAt_gramInverse`: the derivative of `K⁻¹` is `-K⁻¹ K_t K⁻¹`.
* `gramInversePath_hasDerivWithinAt`, `frameLeftInversePath_hasDerivWithinAt`: the paths `K⁻¹`
  and `K⁻¹ Qᵀ` have the stated derivatives on `[0, T]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseGramPath

open Set ContinuousLinearMap Euler.CoerciveProjection Euler.InverseRegularity
  Euler.TransverseGramInverse Euler.VolterraConvolution

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `Q` has derivative `Q₁` within `s`, then `Qᵀ` has derivative `Q₁ᵀ`. -/
theorem hasDerivWithinAt_adjoint (Q : ℝ → U →L[ℝ] E) (Q₁ : U →L[ℝ] E)
    (s : Set ℝ) (t : ℝ) (hQ : HasDerivWithinAt Q Q₁ s t) :
    HasDerivWithinAt (fun r ↦ (Q r).adjoint) Q₁.adjoint s t :=
  ((realAdjoint (U := U) (E := E)).hasFDerivAt).comp_hasDerivWithinAt t hQ

/-- If `Q` has derivative `Q₁` within `s`, then `QᵀQ` has derivative `Q₁ᵀQ + QᵀQ₁`. -/
theorem hasDerivWithinAt_gram (Q : ℝ → U →L[ℝ] E) (Q₁ : U →L[ℝ] E)
    (s : Set ℝ) (t : ℝ) (hQ : HasDerivWithinAt Q Q₁ s t) :
    HasDerivWithinAt (fun r ↦ gram (Q r))
      (Q₁.adjoint.comp (Q t) + (Q t).adjoint.comp Q₁) s t :=
  (hasDerivWithinAt_adjoint Q Q₁ s t hQ).clm_comp hQ

/-- If `Q` has derivative `Q₁` within `s`, then `(QᵀQ)⁻¹` has derivative `-K⁻¹ K_t K⁻¹`. -/
private theorem hasDerivWithinAt_gramInverse (Q : ℝ → U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ r x, c * ‖x‖ ^ 2 ≤ ‖Q r x‖ ^ 2)
    (Q₁ : U →L[ℝ] E) (s : Set ℝ) (t : ℝ)
    (hd : HasDerivWithinAt Q Q₁ s t) :
    HasDerivWithinAt (fun r ↦ gramInverse (Q r) c hc (hQ r))
      (-(gramInverse (Q t) c hc (hQ t)).comp
        ((Q₁.adjoint.comp (Q t) + (Q t).adjoint.comp Q₁).comp
          (gramInverse (Q t) c hc (hQ t)))) s t := by
  let B := gram (Q t)
  let hB := gram_coercive (Q t) c (hQ t)
  let u : (U →L[ℝ] U)ˣ := (coerciveEquiv B c hc hB).toUnit
  have hu : (u : U →L[ℝ] U) = B := by
    ext x
    exact coerciveEquiv_apply B c hc hB x
  have hui : (↑u⁻¹ : U →L[ℝ] U) = gramInverse (Q t) c hc (hQ t) := rfl
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hcomp := hi.comp_hasDerivWithinAt t (hasDerivWithinAt_gram Q Q₁ s t hd)
  have hfun : (fun r ↦ gramInverse (Q r) c hc (hQ r)) =
      Ring.inverse ∘ (fun r ↦ gram (Q r)) := by
    funext r
    exact coerciveInverse_eq_ringInverse (gram (Q r)) c hc (gram_coercive (Q r) c (hQ r))
  rw [hfun]
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hui,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hcomp

variable (T : ℝ)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- The continuous path `t ↦ Q(t)ᵀQ(t)`. -/
@[expose] def gramPath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t ↦ gram (Q t),
    ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp Q.continuous⟩

/-- The continuous path `t ↦ Q₁(t)ᵀQ(t) + Q(t)ᵀQ₁(t)`, the derivative of `QᵀQ`. -/
@[expose] def gramDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t ↦ (Q₁ t).adjoint.comp (Q t) + (Q t).adjoint.comp (Q₁ t),
    (((realAdjoint (U := U) (E := E)).continuous.comp Q₁.continuous).clm_comp
      Q.continuous).add
      (((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp
        Q₁.continuous)⟩

/-- The continuous path `t ↦ (Q(t)ᵀQ(t))⁻¹`. -/
@[expose] def gramInversePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) where
  toFun t := gramInverse (Q t) c hc (hQ t)
  continuous_toFun := by
    have heq : (fun t ↦ gramInverse (Q t) c hc (hQ t)) =
        fun t ↦ Ring.inverse (gram (Q t)) := by
      funext t
      exact coerciveInverse_eq_ringInverse (gram (Q t)) c hc (gram_coercive (Q t) c (hQ t))
    rw [heq, continuous_iff_continuousAt]
    intro t
    let e := coerciveEquiv (gram (Q t)) c hc (gram_coercive (Q t) c (hQ t))
    have he : (e.toUnit : U →L[ℝ] U) = gram (Q t) := by
      ext x
      exact coerciveEquiv_apply (gram (Q t)) c hc (gram_coercive (Q t) c (hQ t)) x
    have hcont := (hasFDerivAt_ringInverse (𝕜 := ℝ) e.toUnit).continuousAt
    rw [he] at hcont
    exact hcont.comp (x := t) (gramPath T Q).continuous.continuousAt

/-- The continuous path `-K⁻¹ K_t K⁻¹`, the derivative of `K⁻¹`. -/
@[expose] def gramInverseDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t ↦ -(gramInversePath T Q c hc hQ t).comp
      ((gramDerivativePath T Q Q₁ t).comp (gramInversePath T Q c hc hQ t)),
    ((gramInversePath T Q c hc hQ).continuous.clm_comp
      ((gramDerivativePath T Q Q₁).continuous.clm_comp
        (gramInversePath T Q c hc hQ).continuous)).neg⟩

/-- The continuous path `t ↦ K(t)⁻¹ Q(t)ᵀ` of left inverses of the frame. -/
@[expose] def frameLeftInversePath : C(Icc (0 : ℝ) T, E →L[ℝ] U) :=
  ⟨fun t ↦ (gramInversePath T Q c hc hQ t).comp (Q t).adjoint,
    (gramInversePath T Q c hc hQ).continuous.clm_comp
      ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous)⟩

/-- The continuous path `(K⁻¹)_t Qᵀ + K⁻¹ Q₁ᵀ`, the derivative of `K⁻¹ Qᵀ`. -/
@[expose] def frameLeftInverseDerivativePath : C(Icc (0 : ℝ) T, E →L[ℝ] U) :=
  ⟨fun t ↦ (gramInverseDerivativePath T Q Q₁ c hc hQ t).comp (Q t).adjoint +
      (gramInversePath T Q c hc hQ t).comp (Q₁ t).adjoint,
    ((gramInverseDerivativePath T Q Q₁ c hc hQ).continuous.clm_comp
      ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous)).add
      ((gramInversePath T Q c hc hQ).continuous.clm_comp
        ((realAdjoint (U := U) (E := E)).continuous.comp Q₁.continuous))⟩

variable (hT : 0 ≤ T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- `gramInverseDerivativePath` is the derivative of `gramInversePath` on `[0, T]`. -/
theorem gramInversePath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (gramInversePath T Q c hc hQ))
      (gramInverseDerivativePath T Q Q₁ c hc hQ t) (Icc (0 : ℝ) T) t := by
  have hi := hasDerivWithinAt_gramInverse (extendPath T hT Q) c hc
    (fun r ↦ hQ (projIcc 0 T hT r)) (Q₁ t) (Icc (0 : ℝ) T) t (hd t)
  convert hi using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

include hd in
/-- `frameLeftInverseDerivativePath` is the derivative of `frameLeftInversePath` on `[0, T]`. -/
theorem frameLeftInversePath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (frameLeftInversePath T Q c hc hQ))
      (frameLeftInverseDerivativePath T Q Q₁ c hc hQ t) (Icc (0 : ℝ) T) t := by
  have hi := (gramInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd t).clm_comp
    (hasDerivWithinAt_adjoint (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t (hd t))
  convert hi using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

end Euler.TransverseGramPath
