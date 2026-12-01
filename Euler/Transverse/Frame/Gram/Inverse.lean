/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Variational.Operator
public import Euler.Analysis.Hilbert.Coercive.Projection

/-!
# The transverse Gram inverse

The inverse of the Gram matrix `K_R = QᵀQ` of §3.4, for `Q = FR⊥`, is constructed from a lower
frame bound `c ‖x‖² ≤ ‖Q x‖²` by the coercive operator inverse.

## Main definitions

* `realAdjoint`: the adjoint as a bounded real-linear map.
* `gram`: the Gram operator `QᵀQ`.
* `gramInverse`: the inverse of `QᵀQ`.
* `frameLeftInverse`: the left inverse `(QᵀQ)⁻¹ Qᵀ` of `Q`.
* `adjointPath`: the pointwise adjoint of a continuous coefficient path.

## Main results

* `gram_gramInverse_apply`, `gramInverse_gram_apply`: the two inverse identities.
* `norm_gramInverse_le`: `‖(QᵀQ)⁻¹‖ ≤ c⁻¹`.
* `timeMultiplier_adjoint`: the adjoint of a Bochner multiplier is the multiplier by `Qᵀ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseGramInverse

open InnerProductSpace ContinuousLinearMap Euler.CoerciveProjection

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Taking an adjoint is a bounded real-linear map. -/
@[expose] def realAdjoint : (U →L[ℝ] E) →L[ℝ] (E →L[ℝ] U) :=
  ({ toFun := fun Q ↦ Q.adjoint
     map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
     map_smul' := fun a A ↦ by simp } :
      (U →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] U)).mkContinuous 1
    (fun Q ↦ by norm_num)

/-- The Gram operator `QᵀQ`. -/
@[expose] def gram (Q : U →L[ℝ] E) : U →L[ℝ] U := Q.adjoint.comp Q

/-- The Gram quadratic form is `⟪QᵀQ x, x⟫ = ‖Q x‖²`. -/
private theorem gram_inner (Q : U →L[ℝ] E) (x : U) :
    ⟪gram Q x, x⟫_ℝ = ‖Q x‖ ^ 2 := by
  simp only [gram, comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- A lower frame bound is a coercivity bound for the Gram matrix. -/
theorem gram_coercive (Q : U →L[ℝ] E) (c : ℝ)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    c * ‖x‖ ^ 2 ≤ ⟪gram Q x, x⟫_ℝ := by
  rw [gram_inner]
  exact hQ x

/-- The inverse of `QᵀQ`, given by the coercive inverse under the lower frame bound. -/
@[expose] def gramInverse (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) : U →L[ℝ] U :=
  coerciveInverse (gram Q) c hc (gram_coercive Q c hQ)

/-- `gramInverse` is a right inverse of `QᵀQ`. -/
theorem gram_gramInverse_apply (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    gram Q (gramInverse Q c hc hQ x) = x :=
  operator_inverse_apply (gram Q) c hc (gram_coercive Q c hQ) x

/-- `gramInverse` is a left inverse of `QᵀQ`. -/
theorem gramInverse_gram_apply (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    gramInverse Q c hc hQ (gram Q x) = x :=
  inverse_operator_apply (gram Q) c hc (gram_coercive Q c hQ) x

/-- The Gram inverse has norm at most `c⁻¹`. -/
theorem norm_gramInverse_le (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) :
    ‖gramInverse Q c hc hQ‖ ≤ c⁻¹ :=
  coerciveInverse_norm_le (gram Q) c hc (gram_coercive Q c hQ)

/-- The left inverse `(QᵀQ)⁻¹ Qᵀ` of the frame `Q`. -/
@[expose] def frameLeftInverse (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) : E →L[ℝ] U :=
  (gramInverse Q c hc hQ).comp Q.adjoint

/-- `(QᵀQ)⁻¹ Qᵀ Q x = x`. -/
theorem frameLeftInverse_apply (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    frameLeftInverse Q c hc hQ (Q x) = x :=
  gramInverse_gram_apply Q c hc hQ x

open MeasureTheory Set Euler.TimeLp

/-- The pointwise adjoint `t ↦ Q(t)ᵀ` of a continuous coefficient path. -/
@[expose] def adjointPath (T : ℝ) (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    C(Icc (0 : ℝ) T, E →L[ℝ] U) :=
  ⟨fun t ↦ (Q t).adjoint, (realAdjoint (U := U) (E := E)).continuous.comp Q.continuous⟩

/-- The adjoint of the Bochner multiplier by `Q` is the multiplier by `Qᵀ`. -/
theorem timeMultiplier_adjoint (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    (timeMultiplier T hT Q).adjoint = timeMultiplier T hT (adjointPath T Q) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeMultiplier_ae T hT Q v,
    timeMultiplier_ae T hT (adjointPath T Q) u] with t hQ hQT
  rw [hQ, hQT]
  exact (adjoint_inner_left (Q (projIcc 0 T hT t)) (v t) (u t)).symm

end Euler.TransverseGramInverse
