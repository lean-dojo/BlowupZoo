/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Variational.FrameCoefficients
public import Euler.Analysis.Time.H1.FrameTransport

/-!
# A fixed Hilbert space for the mean inverse

The variational problem (3.21) is posed on derivatives `B = F z_t` whose admissible class depends on
the frame `F`. Different coefficients are compared in the fixed space `TimeLp T solenoidalSpace` of
coordinate derivatives. The terminal condition is built into the primitive and the initial value is
free. Forward transport multiplies by `F`, backward transport applies the Gram left inverse, and the
two are proved inverse with an explicit polynomial cost.

## Main definitions

* `meanBackward`: backward transport to the fixed space.
* `meanTransportCost`: the transport cost.

## Main results

* `meanBackward_forward`: backward transport inverts forward transport.
* `meanForward_backward`: forward transport inverts backward transport.
* `meanForward_norm_sq_lower`: the quantitative lower bound for forward transport.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanVariationalInverse

open Set InnerProductSpace ContinuousLinearMap Euler.TimeLp EulerMeanSolenoidal
  Euler.VolterraConvolution Euler.TimeH1OperatorProduct Euler.TimeH1FrameTransport
  Euler.TransverseGramPath Euler.TransverseCoordinateRegularity

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)

/-- Backward transport from admissible mean derivatives to the fixed space `TimeLp T
solenoidalSpace`, through the Gram left inverse of the frame. -/
@[expose] def meanBackward : meanDerivatives T hT FInv →L[ℝ] TimeLp T solenoidalSpace :=
  (productDerivative T hT
    (frameLeftInversePath T (solenoidalFrame T F) (meanFrameCoercivity T FInv)
      (meanFrameCoercivity_pos T FInv) (solenoidalFrame_lower T FInv F hInv))
    (frameLeftInverseDerivativePath T (solenoidalFrame T F) (solenoidalFrame T F₁)
      (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
      (solenoidalFrame_lower T FInv F hInv))).comp (meanDerivatives T hT FInv).subtypeL

variable (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)

/-- Forward then backward transport recovers every fixed derivative field. -/
theorem meanBackward_forward (v : TimeLp T solenoidalSpace) :
    meanBackward T hT FInv F F₁ hInv (meanTestMap T hT FInv F F₁ hF hInv v) = v :=
  coordinateDerivative_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) v

/-- Backward then forward transport recovers every admissible mean derivative. -/
theorem meanForward_backward
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (u : meanDerivatives T hT FInv) :
    meanTestMap T hT FInv F F₁ hF hInv (meanBackward T hT FInv F F₁ hInv u) = u := by
  apply Subtype.ext
  exact coordinateDerivative_reconstruct_of_range T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF)
    (u : TimeLp T L2) (meanPrimitive_in_frame_range T hT FInv F hRight u)

/-- The polynomial transport cost of the fixed-space formulation, in terms of `T`, the frames `F`,
`F₁` and the frame coercivity. -/
@[expose] def meanTransportCost : ℝ :=
  transportCost T (solenoidalFrame T F) (solenoidalFrame T F₁) (meanFrameCoercivity T FInv)

include hT in
/-- The transport cost is positive. -/
theorem meanTransportCost_pos : 0 < meanTransportCost T FInv F F₁ :=
  transportCost_pos T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)

/-- Lower bound for forward transport: `(meanTransportCost)⁻² ‖v‖² ≤ ‖meanTestMap v‖²`. -/
theorem meanForward_norm_sq_lower (v : TimeLp T solenoidalSpace) :
    (meanTransportCost T FInv F F₁)⁻¹^2*‖v‖^2 ≤
      ‖meanTestMap T hT FInv F F₁ hF hInv v‖^2 :=
  productDerivative_norm_sq_lower T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) v

end Euler.MeanVariationalInverse
