/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Time.H1.ContinuousDerivative

public import Euler.Original.Transverse.Fixed.Evolution
public import Euler.Analysis.Continuous.Time.Integral
public import Euler.Analysis.Continuous.Gram.Acceleration

/-!
# Classical time evolution for the fixed-coordinate Dirichlet solve

For continuous forcing, the Gram acceleration of the zero-endpoint solve of (3.28) is
continuous. The H¹ velocity therefore has a derivative throughout the closed interval, and the
displacement vanishes at both ends.

## Main definitions

* `classicalAcceleration`: the continuous coordinate acceleration `ξ_tt`.
* `displacementPath`: the coordinate displacement `ξ`.
* `physicalVelocityPath`, `physicalDerivativePath`: the physical velocity `Q ξ_t` and its time
  derivative `Q_t ξ_t + Q ξ_tt`.

## Main results

* `velocityPath_hasDerivWithinAt`, `displacementPath_hasDerivWithinAt`,
  `physicalVelocityPath_hasDerivWithinAt`: derivatives at every time, one-sided at the endpoints.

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

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.VolterraConvolution Euler.ContinuousTimeIntegral
  Euler.TimeH1ContinuousDerivative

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

/-- The continuous coordinate acceleration `ξ_tt` of (3.28) for continuous forcing `f`. -/
@[expose] def classicalAcceleration (f : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, U) :=
  Euler.ContinuousGramAcceleration.accelerationPath T Q Q₁ c hc hQ
    (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) f

/-- The coordinate displacement, the terminal-zero primitive of the velocity. -/
@[expose] def displacementPath (f : TimeLp T E) : C(Icc (0 : ℝ) T, U) :=
  terminalPrimitive T hT (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)

/-- The physical velocity `Q ξ_t`. -/
@[expose] def physicalVelocityPath (f : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, E) :=
  multiplier Q (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))

/-- The physical time derivative `Q_t ξ_t + Q ξ_tt`. -/
@[expose] def physicalDerivativePath (f : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, E) :=
  multiplier Q₁ (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) +
    multiplier Q (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)

variable (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
  (hTpos : 0 < T)

include hd₁ hframe hTpos in
/-- The continuous acceleration represents the Bochner acceleration almost everywhere. -/
private theorem classicalAcceleration_ae (f : C(Icc (0 : ℝ) T, E)) :
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) : ℝ → U) =ᵐ[timeMeasure T]
      extendPath T hT (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) :=
  Euler.ContinuousGramAcceleration.accelerationPath_ae T Q Q₁ c hc hQ hT
    (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (pathLp T hT f) (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) f
    (velocityPath_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos _)
    (pathLp_ae T hT f) (accelerationLp_equation T hT Q Q₁ H c hc hQ hd K hK hH hsmall _)

include hd₁ hframe hTpos in
/-- The coordinate velocity has derivative `classicalAcceleration` at every time, with one-sided
derivatives at the endpoints. -/
theorem velocityPath_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT
      (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)))
      (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) (Icc (0 : ℝ) T) t := by
  obtain ⟨v,hv,hrep,hder⟩ := velocityLp_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    Q₂ hd₁ hframe hTpos (pathLp T hT f)
  have hdv := hasDerivWithinAt_of_continuous_representative T hT
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)
    (classicalAcceleration_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos f)
    v hv hder t
  apply hdv.congr_of_mem _ t.property
  intro s hs
  change velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) (projIcc 0 T hT s) = v s
  rw [projIcc_of_mem hT hs]
  exact velocityPath_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall hTpos _ v hv hrep hder ⟨s,hs⟩

include hd₁ hframe hTpos in
/-- The displacement has the velocity as derivative at every time. -/
theorem displacementPath_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT
      (displacementPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)))
      (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) t) (Icc (0 : ℝ) T) t := by
  let w := velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)
  have hdr := hasDerivWithinAt_of_continuous_representative T hT w
    (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (velocityPath_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos _)
    (realPrimitive T w) (realPrimitive_absolutelyContinuous T w)
    (realPrimitive_hasDerivAt_ae T w) t
  apply hdr.congr_of_mem _ t.property
  intro s hs
  change realPrimitive T w (projIcc 0 T hT s) = realPrimitive T w s
  rw [projIcc_of_mem hT hs]

include hd₁ hframe hTpos in
/-- The physical velocity has `physicalDerivativePath` as derivative at every time. -/
theorem physicalVelocityPath_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT
      (physicalVelocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f))
      (physicalDerivativePath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) (Icc (0 : ℝ) T) t := by
  have h := (hd t).clm_apply
    (velocityPath_hasDerivWithinAt T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos f t)
  change HasDerivWithinAt
    (fun s ↦ extendPath T hT Q s
      (extendPath T hT (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) s))
    (Q₁ t (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) t)+
      Q t (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t)) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem hT t.property] using h

end Euler.TransverseFixedEvolution
