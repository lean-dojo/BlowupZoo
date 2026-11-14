/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.GradientControl
import Euler.LocalTheory.Sobolev.HelmholtzField

/-!
# Conservation of kinetic energy

For a smooth Euler evolution in `L²` the transport term and the pressure term are both
orthogonal to the velocity. So `‖u(t)‖²_{L²}` has zero derivative and the kinetic energy is
conserved. This is the undifferentiated energy used in the proof of (5.2).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set InnerProductSpace EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  EulerMeanClassical Euler.ContinuousTimeIntegral

variable {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)

/-- The velocity is orthogonal to its time derivative in `L²`. -/
private theorem velocity_derivative_inner_zero (t : Icc (0 : ℝ) T) :
    ⟪(U.velocity t).toLp, (U.derivative t).toLp⟫_ℝ=0 := by
  have hd := solenoidal_representative_divergence _ (U.solenoidal t)
    (U.velocity t).field (U.velocity t).smooth (U.velocity t).toLp_ae
  have ha := advection_inner_zero (U.velocity t) (U.velocity t) hd
  have hp := pressure_pairing_zero (U.gradient t) (U.solenoidal t)
  rw [real_inner_comm, U.derivative_eq_eulerRhs, eulerRhs, toLp_fieldNeg, toLp_addField,
    inner_neg_left, inner_add_left, ha, hp, add_zero, neg_zero]

/-- The kinetic energy has zero time derivative. -/
private theorem kineticEnergy_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r ↦ ‖(U.velocity (projIcc 0 T hT r)).toLp‖ ^ 2)
      0 (Icc (0 : ℝ) T) t := by
  have h := (U.velocityPath_hasDerivWithinAt t).norm_sq
  rw [U.velocityPath_extend] at h
  simpa only [projIcc_of_mem hT t.property, U.velocity_derivative_inner_zero, mul_zero] using h

/-- The kinetic energy is constant in time. -/
theorem kineticEnergy_conserved (t : Icc (0 : ℝ) T) :
    ‖(U.velocity t).toLp‖ ^ 2 = ‖(U.velocity ⟨0, le_rfl, hT⟩).toLp‖ ^ 2 := by
  have h := eq_initial_add_integral T hT (0 : C(Icc (0 : ℝ) T, ℝ))
    (fun r ↦ ‖(U.velocity (projIcc 0 T hT r)).toLp‖ ^ 2)
    (fun s ↦ U.kineticEnergy_hasDerivWithinAt s) t
  simpa only [map_zero, ContinuousMap.zero_apply, add_zero,
    projIcc_of_mem hT t.property, projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)]
        using h

/-- The `L²` norm of the velocity is constant in time. -/
theorem velocity_norm_conserved (t : Icc (0 : ℝ) T) :
    ‖(U.velocity t).toLp‖ = ‖(U.velocity ⟨0, le_rfl, hT⟩).toLp‖ := by
  have h := U.kineticEnergy_conserved t
  nlinarith only [h, norm_nonneg (U.velocity t).toLp, norm_nonneg (U.velocity ⟨0, le_rfl, hT⟩).toLp]

end EulerOrdinarySobolev.Evolution
