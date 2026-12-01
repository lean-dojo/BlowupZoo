/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Strong.Estimates

/-!
# The acceleration path from the Gram inverse

A continuous velocity and a continuous forcing give the continuous acceleration path `(Q*Q)⁻¹ Q*(f -
2 Q₁ v)`. It solves the pointwise equation, has an explicit uniform bound, and agrees almost
everywhere with the strong `L²` acceleration. In the mean inverse of §3.3 the velocity `v = z_t`
solves `Q*Q v_t = Q*(f - 2 Q₁ v)` with `Q = F` and `Q₁ = F_t`, and the transverse inverse of §3.4
has the same form.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7 and 8.
-/

public section

noncomputable section

namespace Euler.ContinuousGramAcceleration

open Set MeasureTheory ContinuousLinearMap Euler.TimeLp Euler.VolterraConvolution
  Euler.TransverseGramInverse Euler.TransverseGramPath

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)

/-- The continuous acceleration recovered from velocity and forcing. -/
@[expose] def accelerationPath (v : C(Icc (0 : ℝ) T, U)) (f : C(Icc (0 : ℝ) T, E)) :
    C(Icc (0 : ℝ) T, U) :=
  ⟨fun t ↦ gramInverse (Q t) c hc (hQ t)
      ((Q t).adjoint (f t - (2 : ℝ) • Q₁ t (v t))),
    (gramInversePath T Q c hc hQ).continuous.clm_apply
      ((adjointPath T Q).continuous.clm_apply
        (f.continuous.sub ((Q₁.continuous.clm_apply v.continuous).const_smul (2 : ℝ))))⟩

/-- The acceleration path at `t` is `(Q* Q)⁻¹ Q* (f - 2 Q₁ v)`, all at time `t`. -/
@[simp] theorem accelerationPath_apply (v : C(Icc (0 : ℝ) T, U))
    (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    accelerationPath T Q Q₁ c hc hQ v f t =
      gramInverse (Q t) c hc (hQ t) ((Q t).adjoint (f t - (2 : ℝ) • Q₁ t (v t))) := by rfl

/-- The strong projected equation holds at every time for this path. -/
theorem accelerationPath_equation (v : C(Icc (0 : ℝ) T, U))
    (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    gram (Q t) (accelerationPath T Q Q₁ c hc hQ v f t) =
      (Q t).adjoint (f t - (2 : ℝ) • Q₁ t (v t)) :=
  gram_gramInverse_apply (Q t) c hc (hQ t) _

/-- Every L² strong acceleration with the given continuous data is
almost everywhere this constructed continuous path. -/
theorem accelerationPath_ae (hT : 0 ≤ T) (v a : TimeLp T U) (f : TimeLp T E)
    (vC : C(Icc (0 : ℝ) T, U)) (fC : C(Icc (0 : ℝ) T, E))
    (hv : (v : ℝ → U) =ᵐ[timeMeasure T] extendPath T hT vC)
    (hf : (f : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT fC)
    (heq : ∀ᵐ t ∂timeMeasure T, gram (extendPath T hT Q t) (a t) =
      (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t))) :
    (a : ℝ → U) =ᵐ[timeMeasure T] extendPath T hT (accelerationPath T Q Q₁ c hc hQ vC fC) := by
  filter_upwards [heq, hv, hf] with t ht hvt hft
  dsimp only [extendPath] at ht hvt hft ⊢
  have hi := congrArg (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ _)) ht
  rw [gramInverse_gram_apply, hvt, hft] at hi
  exact hi

end Euler.ContinuousGramAcceleration
