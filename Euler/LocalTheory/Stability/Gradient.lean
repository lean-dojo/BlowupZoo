/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Evolution.Core.Gronwall.Variable

public import Euler.LocalTheory.Continuation.GradientControl

/-!
# L² stability with the integrated reference gradient

The `L²` distance of two Euler evolutions grows at most like the exponential of the time
integral of `‖∇u‖_∞` for the reference solution `u`. The pressure and the transport term
cancel exactly, leaving `E' ≤ 2‖∇u(t)‖_∞·E` for the squared distance `E`. Grönwall then
gives `‖v(t) - u(t)‖₂ ≤ ‖v(0) - u(0)‖₂·exp(∫₀ᵗ ‖∇u‖_∞)`. This is the uniqueness and
continuation estimate of §5.1 and §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.VolterraConvolution Euler.ContinuousTimeIntegral
open PDE.Analysis.Evolution (le_mul_exp_integral_of_hasDerivWithinAt_le)
open scoped Topology

variable {T : ℝ} {hT : 0 ≤ T}

/-- `E' ≤ 2‖∇u(t)‖_∞·E` for the squared `L²` distance. -/
private theorem l2EnergyDerivative_gradient (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    U.l2EnergyDerivative V t ≤ 2 * U.gradientNormPath t * U.l2EnergyPath V t := by
  rw [l2EnergyDerivative, differenceDerivative_eq]
  exact differenceRhs_l2_bound _ _ _ _ (U.pointwise_gradient_le t)
    (U.divergence_add_difference V t) (U.difference_solenoidal V t)
    (U.pressureDifference_gradient V t)

/-- `E(t) ≤ E(0)·exp(2∫₀ᵗ ‖∇u‖_∞)`. -/
private theorem l2_energy_gradientIntegral (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    ‖(U.difference V t).toLp‖ ^ 2 ≤
      ‖(U.difference V ⟨0, le_rfl, hT⟩).toLp‖ ^ 2 * Real.exp (2 * U.gradientIntegral t) := by
  have hd (r : ℝ) (hr : r ∈ Ico 0 T) :
      HasDerivWithinAt (extendPath T hT (U.l2EnergyPath V))
        (U.l2EnergyDerivative V (projIcc 0 T hT r)) (Icc 0 T) r := by
    have h := U.l2Energy_hasDerivWithinAt V ⟨r, hr.1, hr.2.le⟩
    simpa only [projIcc_of_mem hT (show r ∈ Icc 0 T from ⟨hr.1, hr.2.le⟩)] using h
  have hb (r : ℝ) (_hr : r ∈ Ico 0 T) :
      U.l2EnergyDerivative V (projIcc 0 T hT r) ≤
        2 * extendPath T hT U.gradientNormPath r * extendPath T hT (U.l2EnergyPath V) r :=
    U.l2EnergyDerivative_gradient V (projIcc 0 T hT r)
  have h := le_mul_exp_integral_of_hasDerivWithinAt_le
    (k := fun r ↦ 2 * extendPath T hT U.gradientNormPath r) hT
    (extendPath_continuous T hT _).continuousOn
    (continuous_const.mul (extendPath_continuous T hT _)).continuousOn hd hb t t.property
  simpa only [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), l2EnergyPath,
    ContinuousMap.coe_mk, gradientIntegral, realIntegral, intervalIntegral.integral_const_mul]
    using h

/-- `‖v(t) - u(t)‖₂ ≤ ‖v(0) - u(0)‖₂·exp(∫₀ᵗ ‖∇u‖_∞)`. -/
theorem l2_stability_gradientIntegral (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    ‖(U.difference V t).toLp‖ ≤
      ‖(U.difference V ⟨0, le_rfl, hT⟩).toLp‖ * Real.exp (U.gradientIntegral t) := by
  have h := U.l2_energy_gradientIntegral V t
  rw [two_mul, Real.exp_add] at h
  have hp : 0 ≤ ‖(U.difference V ⟨0, le_rfl, hT⟩).toLp‖ * Real.exp (U.gradientIntegral t) := by
    positivity
  nlinarith [norm_nonneg (U.difference V t).toLp]

end EulerOrdinarySobolev.Evolution
