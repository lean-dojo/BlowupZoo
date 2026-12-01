/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Pressure
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.CartesianReconstruction
public import PDE.Fluid.NavierStokes.Nonuniqueness.ProfileExhaustion
public import PDE.Fluid.NavierStokes.Stationary.Linearization
import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalProfile
import NavierStokes.Nonuniqueness.Profile.FiniteRank.Symmetry
import NavierStokes.Nonuniqueness.Profile.FiniteRank.SobolevRegularity
import NavierStokes.Nonuniqueness.Profile.FiniteRank.HessianSobolev
import NavierStokes.Nonuniqueness.Profile.FiniteRank.LocalLipschitz
import NavierStokes.Nonuniqueness.Profile.LocalLipschitz
import NavierStokes.Nonuniqueness.Profile.GradientIntegrability

/-!
# The weak linearized equation of a decaying finite-rank field

A decaying finite-rank field `φ` with pressure `π` is an even solenoidal whole-space `H¹`
velocity (`velocityH1`, `velocityH1_mem_evenSectorH1`), and its pairing with the adjoint of the
linearization at a coefficient candidate `Ū`, tested with a smooth compactly supported
divergence-free field, is the pairing of `L_Ū φ + ∇π` with the field
(`integral_inner_profileAdjoint`): the linearized operator by the weak linearized identity for
fields smooth off the origin, the pressure gradient pairing to zero.
For the residual `r̃ = L_Ū φ + ∇π - Q ψ̄` of the finite-rank correction of Hou, Wang and Yang
this is the weak form of `L_Ū φ = Q ψ̄ + r̃` against divergence-free tests.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness PDE
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

set_option linter.missingDocs true

variable {M L N K : ℕ} (B : DecayingCoefficients M L)

/-- A decaying finite-rank field of positive scale is the representative of a solenoidal
whole-space `H¹` velocity, whose weak gradient entries are the classical partials. -/
theorem exists_velocityH1 (hscale : 0 < B.scale) :
    ∃ Φ : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM Φ = 0 ∧
      Stationary.representative Φ =ᵐ[volume] B.cartesianVelocity ∧
      ∀ i j, (fun x ↦ Stationary.gradientRepresentative Φ x i j) =ᵐ[volume]
        PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i) := by
  obtain ⟨U, hbase, hgrad, hdiv⟩ := B.exists_solenoidal_sobolev_cartesianVelocity hscale
  refine ⟨WithLp.toLp 2 U, ?_, ?_, fun i j ↦ ?_⟩
  · rw [Stationary.divergenceCLM_apply]
    have h : negativeDivergence U = -∑ j, wkpCoordinateCLM (singleDerivIndex 3 j) (U j) := rfl
    rw [hdiv, eq_comm, neg_eq_zero] at h
    exact h
  · have h : ∀ᵐ x ∂volume, ∀ i, baseRepresentative (U i) x = B.cartesianVelocity x i := by
      simpa only [domainMeasure, Measure.restrict_univ] using ae_all_iff.mpr hbase
    filter_upwards [h] with x hx
    ext i
    exact hx i
  · have h := hgrad i j
    simp only [domainMeasure, Measure.restrict_univ] at h
    exact h

/-- The solenoidal whole-space `H¹` velocity of a decaying finite-rank field of positive
scale. -/
def velocityH1 (hscale : 0 < B.scale) : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)) :=
  (B.exists_velocityH1 hscale).choose

/-- The `H¹` velocity of a finite-rank field is solenoidal. -/
theorem divergenceCLM_velocityH1 (hscale : 0 < B.scale) :
    Stationary.divergenceCLM (B.velocityH1 hscale) = 0 :=
  (B.exists_velocityH1 hscale).choose_spec.1

/-- The representative of the `H¹` velocity is the field. -/
theorem representative_velocityH1_ae (hscale : 0 < B.scale) :
    Stationary.representative (B.velocityH1 hscale) =ᵐ[volume] B.cartesianVelocity :=
  (B.exists_velocityH1 hscale).choose_spec.2.1

/-- The weak gradient entries of the `H¹` velocity are the classical partials. -/
theorem gradientRepresentative_velocityH1_ae (hscale : 0 < B.scale) (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative (B.velocityH1 hscale) x i j) =ᵐ[volume]
      PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i) :=
  (B.exists_velocityH1 hscale).choose_spec.2.2 i j

/-- The `H¹` velocity of a finite-rank field lies in the even sector. -/
theorem velocityH1_mem_evenSectorH1 (hscale : 0 < B.scale) :
    B.velocityH1 hscale ∈ evenSectorH1 :=
  mem_evenSectorH1_iff.mpr (B.isEvenAxisymmetric_cartesianVelocity.congr_ae
    (B.representative_velocityH1_ae hscale).symm)

/-- **Weak linearized equation of a finite-rank field.** For a coefficient candidate `A` and a
decaying finite-rank field `B` of positive scales, and a whole-space `H¹` velocity `Φ` with
representative `B.cartesianVelocity`, the pairing of `Φ` with the adjoint of the linearization at
`A` against a smooth compactly supported divergence-free field is the pairing of
`L_A B + ∇π_B` with the field. -/
theorem integral_inner_profileAdjoint (A : SpectralProfile.CandidateCoefficients N K)
    (hbase : 0 < A.scale) (hscale : 0 < B.scale) {Φ : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))}
    (hΦ : Stationary.representative Φ =ᵐ[volume] B.cartesianVelocity) {φ : ℝ^3 → ℝ^3}
    (hφ : IsSolenoidalTestField φ) :
    ∫ x, ⟪Stationary.representative Φ x, profileAdjoint A.cartesianVelocity φ x⟫ =
      ∫ x, ⟪stationaryVelocityLinearization A.cartesianVelocity B.cartesianVelocity x +
        gradient B.cartesianPressure x, φ x⟫ := by
  have hAc := A.locallyLipschitz_cartesianVelocity.continuous
  have hAs : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 A.cartesianVelocity x := fun x hx ↦
    (A.contDiffAt_cartesianVelocity hx).of_le (by simp)
  have hAdiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence A.cartesianVelocity x = 0 := fun x hx ↦
    A.divergence_cartesianVelocity hx
  have hAD (i j : Fin 3) := (A.memLp_partialDeriv_cartesianVelocity_component hbase (p := 2)
    (by norm_num) i j).locallyIntegrable (by norm_num)
  have hBs : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 B.cartesianVelocity x := fun x hx ↦
    (B.contDiffAt_cartesianVelocity hx).of_le (by simp)
  have hBdiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence B.cartesianVelocity x = 0 := fun x hx ↦
    B.divergence_cartesianVelocity hx
  have hBD (i j : Fin 3) := (B.memLp_partialDeriv_cartesianVelocity_component hscale (p := 2)
    (by norm_num) i j).locallyIntegrable (by norm_num)
  have hBH (i j : Fin 3) := (B.memLp_two_secondPartialDeriv_cartesianVelocity_component hscale
    i j j).locallyIntegrable (by norm_num)
  have hlin := integral_inner_profileAdjoint_eq_integral_inner_stationaryVelocityLinearization
    hAc hAs hAdiv hAD B.continuous_cartesianVelocity hBs hBdiv hBD hBH hφ.1 hφ.2.1
  have hint := integrable_inner_stationaryVelocityLinearization hAc hAs hAdiv hAD
    B.continuous_cartesianVelocity hBs hBdiv hBD hBH hφ.1 hφ.2.1
  have hP : MemLp (gradient B.cartesianPressure) 2 volume := by
    refine memLp_piLp_iff.mpr fun i ↦ ?_
    simpa only [gradient_apply_eq_partialDeriv] using
      B.memLp_two_partialDeriv_cartesianPressure hscale i
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hPint : Integrable (fun x ↦ ⟪gradient B.cartesianPressure x, φ x⟫) volume := by
    refine (L2.integrable_inner (hP.toLp _) (hφ2.toLp _)).congr ?_
    filter_upwards [hP.coeFn_toLp, hφ2.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hzero := integral_inner_gradient_eq_zero
    ((B.memLp_two_cartesianPressure hscale).locallyIntegrable (by norm_num))
    (B.hasWeakDerivativeOn_cartesianPressure hscale)
    (fun i ↦ (B.memLp_two_partialDeriv_cartesianPressure hscale i).locallyIntegrable
      (by norm_num)) hφ
  have hrep : ∫ x, ⟪Stationary.representative Φ x, profileAdjoint A.cartesianVelocity φ x⟫ =
      ∫ x, ⟪B.cartesianVelocity x, profileAdjoint A.cartesianVelocity φ x⟫ :=
    integral_congr_ae (by filter_upwards [hΦ] with x hx; rw [hx])
  simp only [inner_add_left]
  rw [hrep, hlin, integral_add hint hPint, hzero, add_zero]

end NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients
