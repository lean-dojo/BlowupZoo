/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.StationaryResidual
public import PDE.Fluid.NavierStokes.Nonuniqueness.WeakEquations
import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalProfile

/-!
# The weak residual of a stationary candidate

Tested with a smooth compactly supported divergence-free field, the weak profile density of a
coefficient candidate integrates to the pairing of its stationary residual
`-½(Ū + ξ·∇Ū) + (Ū·∇)Ū - ΔŪ + ∇P̄` (Hou, Wang and Yang, Assumption 1) with the field
(`CandidateCoefficients.integral_weakProfileDensity_cartesianVelocity`): the velocity part is the
general identity for fields smooth off the origin, and the pressure gradient pairs to zero with
a divergence-free field (`CandidateCoefficients.integral_inner_gradient_cartesianPaperPressure`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness
open scoped RealInnerProductSpace

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- The paper pressure gradient of a candidate pairs to zero with a divergence-free test
field. -/
theorem CandidateCoefficients.integral_inner_gradient_cartesianPaperPressure
    (hscale : 0 < B.scale) {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) :
    ∫ x, ⟪gradient B.cartesianPaperPressure x, φ x⟫ = 0 := by
  have h := integral_inner_gradient_eq_zero
    ((B.memLp_two_cartesianPressure hscale).locallyIntegrable (by norm_num))
    (B.hasWeakDerivativeOn_cartesianPressure hscale)
    (fun i ↦ (B.memLp_two_partialDeriv_cartesianPressure hscale i).locallyIntegrable
      (by norm_num)) hφ
  simp only [B.gradient_cartesianPaperPressure, inner_neg_left, integral_neg, h, neg_zero]

/-- The pairing of two square-integrable vector fields is integrable. -/
private theorem integrable_inner_of_memLp {f g : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x ↦ ⟪f x, g x⟫) volume := by
  refine (L2.integrable_inner (hf.toLp _) (hg.toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- **Weak residual of a candidate.** Tested with a smooth compactly supported divergence-free
field, the weak profile density of the reconstructed velocity integrates to the pairing of the
stationary residual with the field. -/
theorem CandidateCoefficients.integral_weakProfileDensity_cartesianVelocity
    (hscale : 0 < B.scale) {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) :
    ∫ x, weakProfileDensity B.cartesianVelocity φ x = ∫ x, ⟪B.stationaryResidual x, φ x⟫ := by
  rw [integral_weakProfileDensity_eq_integral_inner_stationaryVelocityOperator
    B.locallyLipschitz_cartesianVelocity.continuous
    (fun x hx ↦ (B.contDiffAt_cartesianVelocity hx).of_le (by simp))
    (fun x hx ↦ B.divergence_cartesianVelocity hx)
    (fun i j ↦ (B.memLp_partialDeriv_cartesianVelocity_component hscale (p := 2)
      (by norm_num) i j).locallyIntegrable (by norm_num))
    (fun i j ↦ (B.memLp_two_secondPartialDeriv_cartesianVelocity_component hscale i j
      j).locallyIntegrable (by norm_num)) hφ.1 hφ.2.1]
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hP : MemLp (gradient B.cartesianPaperPressure) 2 volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      B.memLp_two_gradient_cartesianPaperPressure hscale
  have hE := B.memLp_two_stationaryResidual hscale
  have hsplit (x : ℝ^3) : B.stationaryResidual x =
      (B.stationaryResidual x - gradient B.cartesianPaperPressure x) +
        gradient B.cartesianPaperPressure x := by abel
  have hF : ∀ x, B.stationaryResidual x - gradient B.cartesianPaperPressure x =
      stationaryVelocityOperator B.cartesianVelocity x := by
    intro x
    simp only [CandidateCoefficients.stationaryResidual, stationaryVelocityOperator,
      velocityDrift, add_sub_cancel_right]
  have hFm : MemLp (stationaryVelocityOperator B.cartesianVelocity) 2 volume := by
    have h : stationaryVelocityOperator B.cartesianVelocity =
        B.stationaryResidual - gradient B.cartesianPaperPressure := funext fun x ↦ (hF x).symm
    rw [h]
    exact hE.sub hP
  simp_rw [fun x ↦ congrArg (fun z ↦ ⟪z, φ x⟫) (hsplit x), inner_add_left, hF]
  rw [integral_add (integrable_inner_of_memLp hFm hφ2) (integrable_inner_of_memLp hP hφ2),
    B.integral_inner_gradient_cartesianPaperPressure hscale hφ, add_zero]

end NavierStokes.SpectralProfile
