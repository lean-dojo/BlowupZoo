/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Gram.Path

/-!
# The generator of the forward transverse equation

For `t ≥ t0` the transverse coordinate `a` of `A = F R⊥ a` solves the first-order equation
(3.30), `K_R a_t + 2 R⊥ᵀ Fᵀ F_t R⊥ a = R⊥ᵀ Fᵀ f`. With the frame `Q = F R⊥` and the Gram matrix
`K = QᵀQ`, its homogeneous part is `a_t = -2 K⁻¹ Qᵀ Q_t a`.

## Main definitions

* `generator`: the coefficient path `-2 K⁻¹ Qᵀ Q_t`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section


namespace Euler.TransverseForwardInverse

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseGramInverse Euler.TransverseGramPath

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)

/-- The coefficient `-2 K⁻¹ Qᵀ Q₁` of the homogeneous part of (3.30), with `K = QᵀQ`. -/
@[expose] def generator : C(Icc (0 : ℝ) T, V →L[ℝ] V) :=
  ⟨fun t ↦ (-2 : ℝ) • (gramInversePath T Q c hc hQ t).comp ((Q t).adjoint.comp (Q₁ t)),
    ((gramInversePath T Q c hc hQ).continuous.clm_comp
      ((adjointPath T Q).continuous.clm_comp Q₁.continuous)).const_smul (-2 : ℝ)⟩

end Euler.TransverseForwardInverse
