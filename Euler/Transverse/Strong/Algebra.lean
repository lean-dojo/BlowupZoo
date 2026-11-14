/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Gram.Path

/-!
# Coefficient identities in the strong transverse equation

The strong equation (3.28) follows from the momentum balance by pointwise algebra. The only
cancellation used is the frame equation `F_tt = -HF`, and the time derivatives of `K_R` and of
the mixed coefficient `QᵀQ_t` come from the given coefficient paths.

## Main definitions

* `mixedPath`: the mixed coefficient `QᵀQ_t`.
* `mixedDerivativePath`: its derivative `Q_tᵀQ_t + QᵀQ_tt`.

## Main results

* `gramPath_hasDerivWithinAt`, `mixedPath_hasDerivWithinAt`: the two time derivatives.
* `gramInverse_adjoint_sub_eq`: `K⁻¹(Qᵀη_t - QᵀQ_t ξ) = ξ_t`.
* `projected_equation_of_momentum_balance`: the momentum balance gives (3.28).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseStrongAlgebra

open Set ContinuousLinearMap Euler.VolterraConvolution
  Euler.TransverseGramInverse Euler.TransverseGramPath

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

/-- The mixed coefficient `QᵀQ_t` in the transverse momentum. -/
@[expose] def mixedPath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t ↦ (Q t).adjoint.comp (Q₁ t),
    ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp Q₁.continuous⟩

/-- The derivative `Q_tᵀQ_t + QᵀQ_tt` of the mixed coefficient. -/
@[expose] def mixedDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t ↦ (Q₁ t).adjoint.comp (Q₁ t) + (Q t).adjoint.comp (Q₂ t),
    (((realAdjoint (U := U) (E := E)).continuous.comp Q₁.continuous).clm_comp
      Q₁.continuous).add
      (((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp
        Q₂.continuous)⟩

variable (hT : 0 ≤ T)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)

include hd in
/-- `gramDerivativePath` is the derivative of `gramPath` on `[0, T]`. -/
theorem gramPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (gramPath T Q))
      (gramDerivativePath T Q Q₁ t) (Icc (0 : ℝ) T) t := by
  have h := hasDerivWithinAt_gram (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t (hd t)
  convert h using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

include hd hd₁ in
/-- `mixedDerivativePath` is the derivative of `mixedPath` on `[0, T]`. -/
theorem mixedPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (mixedPath T Q Q₁))
      (mixedDerivativePath T Q Q₁ Q₂ t) (Icc (0 : ℝ) T) t := by
  have h := (hasDerivWithinAt_adjoint (extendPath T hT Q) (Q₁ t)
    (Icc (0 : ℝ) T) t (hd t)).clm_comp (hd₁ t)
  convert h using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

/-- If `u = Q₁ ξ + Q v`, then `(QᵀQ)⁻¹ (Qᵀu - QᵀQ₁ ξ) = v`. -/
theorem gramInverse_adjoint_sub_eq (Q Q₁ : U →L[ℝ] E)
    (c : ℝ) (hc : 0 < c) (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2)
    (ξ v : U) (u : E) (hu : u = Q₁ ξ + Q v) :
    gramInverse Q c hc hQ (Q.adjoint u - Q.adjoint (Q₁ ξ)) = v := by
  rw [hu, map_add, add_sub_cancel_left]
  exact gramInverse_gram_apply Q c hc hQ v

/-- If `Q₂ = -HQ`, then the momentum balance reduces to the projected equation (3.28),
`QᵀQ a = Qᵀ(f - 2 Q₁ v)`. -/
theorem projected_equation_of_momentum_balance
    (Q Q₁ Q₂ : U →L[ℝ] E) (H : E →L[ℝ] E)
    (ξ v a : U) (u f : E)
    (hu : u = Q₁ ξ + Q v)
    (hframe : Q₂ = -(H.comp Q))
    (hbalance : Q₁.adjoint u - Q.adjoint (H (Q ξ)) + Q.adjoint f =
      (Q₁.adjoint.comp Q + Q.adjoint.comp Q₁) v + gram Q a +
      (Q₁.adjoint.comp Q₁ + Q.adjoint.comp Q₂) ξ + Q.adjoint (Q₁ v)) :
    gram Q a = Q.adjoint (f - (2 : ℝ) • Q₁ v) := by
  simp only [hu, hframe, comp_apply, add_apply, neg_apply, map_add, map_neg] at hbalance
  simp only [map_sub, map_smul]
  linear_combination (norm := module) -hbalance

end Euler.TransverseStrongAlgebra
