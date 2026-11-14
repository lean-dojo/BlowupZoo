/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Fixed.Strong
public import Euler.Analysis.Time.Lp.Gram.Inverse
public import Euler.Analysis.Time.H1.Reconstruction.Basic

/-!
# Continuous coordinate velocity of the fixed Dirichlet inverse

The coordinate acceleration is defined by the Gram inverse, following (3.28),
`K_R ξ_tt = R⊥ᵀ Fᵀ (f - 2 F_t R⊥ ξ_t)`. The weak solve shows that it is the derivative of the
coordinate velocity, and bounded H¹ reconstruction gives the continuous history path.

## Main definitions

* `velocityLp`: the coordinate velocity of the fixed Dirichlet solve.
* `accelerationLp`: the coordinate acceleration `K⁻¹ Qᵀ (f - 2 Q_t ξ_t)`.
* `velocityPath`: the continuous representative of the coordinate velocity.

## Main results

* `accelerationLp_equation`: `K ξ_tt = Qᵀ (f - 2 Q_t ξ_t)` almost everywhere.
* `velocityLp_h1`: the velocity is absolutely continuous with derivative `accelerationLp`.
* `velocityPath_eq`, `velocityPath_ae`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseFixedEvolution

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeH1FrameTransport Euler.TransverseFixedSpaceInverse Euler.TransverseFixedStrong
  Euler.TransverseMomentumRegularity Euler.TransverseGramInverse Euler.TransverseGramPath
  Euler.TimeLpGramInverse Euler.TimeH1Reconstruction

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- The coordinate velocity of the fixed Dirichlet solve, as a bounded map from forcing. -/
@[expose] def velocityLp : TimeLp T E →L[ℝ] TimeLp T U :=
  (zeroTraceDerivatives (U := U) T hT).subtypeL.comp
    (fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

/-- The coordinate acceleration `K⁻¹ Qᵀ(f - 2 Q_t ξ_t)` of (3.28). -/
@[expose] def accelerationLp : TimeLp T E →L[ℝ] TimeLp T U :=
  (gramSolver T hT Q c hc hQ).comp ((timeMultiplier T hT Q).adjoint.comp
    (ContinuousLinearMap.id ℝ (TimeLp T E)-(2 : ℝ) • (timeMultiplier T hT Q₁).comp
      (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall)))

/-- The continuous representative of the coordinate velocity. -/
@[expose] def velocityPath : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, U) :=
  (valuePart T hT).comp (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall)+
    (derivativePart T hT).comp (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

/-- The acceleration is almost everywhere the Gram inverse formula of (3.28). -/
private theorem accelerationLp_ae (f : TimeLp T E) :
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T]
      fun t ↦ gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))
        ((Q (projIcc 0 T hT t)).adjoint (f t-(2 : ℝ) • Q₁ (projIcc 0 T hT t)
          (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t))) := by
  let v := velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
  let w := f-(2 : ℝ) • timeMultiplier T hT Q₁ v
  change (gramSolver T hT Q c hc hQ ((timeMultiplier T hT Q).adjoint w) : ℝ → U) =ᵐ[timeMeasure T] _
  rw [gramSolver_eq_multiplier]
  filter_upwards [timeMultiplier_ae T hT (gramInversePath T Q c hc hQ)
      ((timeMultiplier T hT Q).adjoint w), momentum_ae T hT Q w,
    Lp.coeFn_sub f ((2 : ℝ) • timeMultiplier T hT Q₁ v),
    Lp.coeFn_smul (2 : ℝ) (timeMultiplier T hT Q₁ v),timeMultiplier_ae T hT Q₁ v]
      with t ha hm hw hs hv
  change w t = _ at hw
  change ((timeMultiplier T hT Q).adjoint w) t = _ at hm
  rw [ha,hm,hw,Pi.sub_apply,hs,Pi.smul_apply,hv]
  rfl

/-- The acceleration satisfies `K ξ_tt = Qᵀ(f - 2 Q_t ξ_t)` almost everywhere. -/
theorem accelerationLp_equation (f : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT Q t) (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) =
        (extendPath T hT Q t).adjoint (f t-(2 : ℝ) • extendPath T hT Q₁ t
          (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t)) := by
  filter_upwards [accelerationLp_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall f] with t ht
  change gram (Q (projIcc 0 T hT t)) _ = _
  rw [ht]
  exact gram_gramInverse_apply _ c hc (hQ (projIcc 0 T hT t)) _

variable (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hd₁ hframe in
/-- The coordinate velocity has an absolutely continuous representative with derivative
`accelerationLp`. -/
theorem velocityLp_h1 (hTpos : 0 < T) (f : TimeLp T E) :
    ∃ v : ℝ → U, AbsolutelyContinuousOnInterval v 0 T ∧
      (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) t := by
  obtain ⟨v,hv,hrep,hder,heq⟩ := Euler.TransverseFixedStrong.exists_strong T hT Q Q₁ H c hc hQ
    hd K hK hH hsmall Q₂ hd₁ hframe hTpos f
  refine ⟨v,hv,hrep,?_⟩
  filter_upwards [hder,heq,hrep,accelerationLp_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall f]
    with t hdt het hvt hat
  dsimp only [extendPath] at het
  have hi := congrArg (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))) het
  rw [gramInverse_gram_apply] at hi
  change (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) t = v t at hvt
  rw [← hvt,← hat] at hi
  rw [← hi]
  exact hdt

/-- `velocityPath` equals every absolutely continuous representative of the velocity. -/
theorem velocityPath_eq (hTpos : 0 < T) (f : TimeLp T E) (v : ℝ → U)
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hrep : (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T] v)
    (hder : ∀ᵐ t ∂timeMeasure T,
      HasDerivAt v (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) t)
    (t : Icc (0 : ℝ) T) :
    velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t = v t :=
  reconstruction_eq_path T hTpos _ _ v hv hrep hder t

include hd₁ hframe in
/-- `velocityPath` represents the coordinate velocity almost everywhere. -/
theorem velocityPath_ae (hTpos : 0 < T) (f : TimeLp T E) :
    (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T]
      extendPath T hT (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) := by
  obtain ⟨v, hv, hrep, hder⟩ :=
      velocityLp_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos f
  filter_upwards [hrep,ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change v t = velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f (projIcc 0 T hT t)
  rw [projIcc_of_mem hT hmem]
  exact (velocityPath_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall hTpos f v hv hrep hder ⟨t,hmem⟩).symm

end Euler.TransverseFixedEvolution
