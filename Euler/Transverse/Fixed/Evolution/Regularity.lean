/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Transverse.Fixed.Classical
import Euler.Transverse.Variational.ParameterRegularity
import Euler.Analysis.Time.Lp.Acceleration.Forcing
import Euler.Analysis.Continuous.Acceleration.Gevrey
import Euler.Analysis.Time.Lp.Linearity

/-!
# Smooth dependence of the fixed-coordinate history

The transverse inverse of §3.4 is built from a coercive solve, a Gram inverse and a
bounded `H¹` reconstruction. Each depends smoothly on the frame, its derivative and the
forcing. So smooth families of coefficients and forcings give smooth families of
continuous-time coordinate and physical velocities, which is the input for the parameter
derivatives in the bounds of Lemma 3.2.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransverseFixedEvolution

open Set ContinuousLinearMap InnerProductSpace Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeH1FrameTransport Euler.TransverseParameterRegularity Euler.TimeLpGramGevrey
  Euler.TimeH1Reconstruction Euler.ContinuousPathCalculus
open scoped ContDiff

variable {X U E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
  {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
  (Q₂ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (hd₁ : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q₁ x)) (Q₂ x t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ x t, Q₂ x t = -((H x t).comp (Q x t)))

include hQ hQ₁ hd₁ hframe

/-- The `L²` velocity depends smoothly on smooth coefficient and forcing parameters. -/
theorem velocityLp_contDiff (f : X → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ velocityLp T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  (zeroTraceDerivatives (U := U) T hT).subtypeL.contDiff.comp
    (contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁
        hframe f hf)

/-- The `L²` acceleration depends smoothly on smooth coefficient and forcing parameters. -/
theorem accelerationLp_contDiff (f : X → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ accelerationLp T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) := by
  let v := fun x ↦ velocityLp T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
    K hK (hPotential x) hsmall (f x)
  have hv : ContDiff ℝ n v := velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  exact gramSolution_contDiff T hT Q c hc hLower
    (Euler.TimeLpAccelerationForcing.forcing T hT Q Q₁ f v) hQ
    (Euler.TimeLpAccelerationForcing.forcing_contDiff T hT Q Q₁ f v hQ hQ₁ hf hv)

/-- The continuous velocity path depends smoothly on smooth `L²` forcing parameters. -/
private theorem velocityPath_contDiff (f : X → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ velocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  ((valuePart T hT).contDiff.comp
    (velocityLp_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f
        hf)).add
  ((derivativePart T hT).contDiff.comp
    (accelerationLp_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe
        f hf))

/-- The continuous velocity path depends smoothly on smooth continuous forcing parameters. -/
theorem continuousVelocity_contDiff (f : X → C(Icc (0 : ℝ) T, E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ velocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (pathLp T hT (f x))) := by
  have hmap : ContDiff ℝ n (pathLpOperator (E := E) T hT) :=
    (pathLpOperator (E := E) T hT).contDiff
  exact velocityPath_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe
    (fun x ↦ pathLp T hT (f x)) (hmap.comp hf)

/-- The classical acceleration depends smoothly on smooth continuous forcing parameters. -/
theorem classicalAcceleration_contDiff (f : X → C(Icc (0 : ℝ) T, E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ classicalAcceleration T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  Euler.ContinuousAccelerationGevrey.acceleration_contDiff T Q Q₁ c hc hLower
    (fun x ↦ velocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (pathLp T hT (f x))) f hQ hQ₁
    (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁
        hframe
        f hf) hf

/-- The physical velocity path depends smoothly on smooth continuous forcing parameters. -/
theorem physicalVelocity_contDiff (f : X → C(Icc (0 : ℝ) T, E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ physicalVelocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) := by
  exact Euler.ContinuousPathCalculus.contDiff_apply Q _ hQ
    (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁
        hframe f hf)

/-- The physical derivative path depends smoothly on smooth continuous forcing parameters. -/
theorem physicalDerivative_contDiff (f : X → C(Icc (0 : ℝ) T, E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ physicalDerivativePath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  (Euler.ContinuousPathCalculus.contDiff_apply Q₁ _ hQ₁
    (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁
        hframe f
        hf)).add
  (Euler.ContinuousPathCalculus.contDiff_apply Q _ hQ
    (classicalAcceleration_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁
        Q₂ hd₁ hframe f hf))

end Euler.TransverseFixedEvolution
