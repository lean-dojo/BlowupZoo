/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualTail
public import EulerBlowup.Boundary.Stability.RescaledParticleField
public import EulerBlowup.Boundary.Stability.JetIdentity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Comparing the residual of the truncated profile with the planar residual

## Motivation

The Boussinesq profile solves the Boussinesq steady equations up to a residual that the bundle
bounds. In the cylinder the profile is truncated and moves with the 3D velocity, so it has
another residual. Which terms make up the difference of the two residuals, and what are its
second-order jets at the origin? (step 4 of the Euler outline, the comparison of Part I
(6.81), (6.82) and (6.87); question `bb-euler`)

## The idea

On the open upper half-plane the residual `F̄` of the truncated profile with the 3D velocity
`ū_E = u(Ψ̄)` of its rescaled stream and the Boussinesq residual `F̄_2D` of the profile differ by
the truncation tail `T` (`residualTail`, the planar velocity `ū` of the profile) and the lower order
part `F̄_R` of Part I, (6.81) (`residualLower`): with `δū = ū_E - ū` and `δc̄ = c̄_E - c̄_ω`,

`F̄_R,ω = -δū·∇ω̄₀ + (r⁻⁴ - 1) ∂ₓθ̄₀ + δc̄ ω̄₀`,  `(F̄_R,η, F̄_R,ξ) = ∇(-δū·∇θ̄₀ + 2 δc̄ θ̄₀)`

(`rescaledResidual_sub_residual_eqOn`). The identity is algebra at each point, after the
truncated profile is written as the profile plus its tail. The jets of the difference at the
origin are `δc̄ D²ₖW̄(0) + [k = 0] 4 C_l θ̄_xx(0)`; they are removed from the lower order part by
the ranges `F̄_{χ,k}` of the nonlinear modes, since only the jet-corrected difference is a
forcing of `W₁`.

## Main results

* `rescaledResidual_sub_residual_eqOn`: `F̄ - F̄_2D = T + F̄_R` on the open upper half-plane, in
  every component (all profiles with `P.Spec`, all truncation cutoffs, scales `c > 0`, `C²`
  streams `Ψ` and `ν > 0` with `2 c ν < 1`).
* `residualLower`, `temperatureResidualLower` (definitions): the lower order part `F̄_R` and its
  temperature part.
* `originJet_rescaledResidual_sub_residual`: for the stream `Ψ` of the truncated profile,
  `D²ₖ(F̄ - F̄_2D)(0) = δc̄ D²ₖW̄(0) + [k = 0] 4 c θ̄_xx(0)` (the same scope);
  `residualDifferenceJet` (definition): these jets.
* `residualLowerCorrected` (definition): `F̄_R - Σₖ jₖ F̄_{χ,k}`;
  `jetCorrected_rescaledResidual_sub_residual_eqOn`: the jet-corrected residual difference is
  the tail plus the jet-corrected lower order part (the same scope).
* `profileTemperatureResidual_eqOn`: the temperature residual of the truncated profile is the
  tail, the lower order part and the Boussinesq temperature residual plus the constant
  `c̄_θ m_ν`; `vorticityTail_eq`, `temperatureTail_eq`: the tails are the truncated profile
  minus the profile.

## Relations

The tail `residualTail` is defined and bounded in `ResidualTail.lean`. The residual
`rescaledResidual` is defined in `Linearization.lean`, and its jets are
`tendsto_mixedDeriv_rescaledResidual_omega` and its companions (`OperatorJets.lean`); the jets
of the Boussinesq residual are in `BoussinesqBlowup/Boundary/FiniteRank/ProfileJets.lean`. The
correction `jetCorrected` is defined in `InnerComparisons.lean`.

`ResidualEstimate.lean` uses `jetCorrected_rescaledResidual_sub_residual_eqOn` for the field
`residual` of `InnerComparisons`. `ResidualNear.lean`, `ResidualFar.lean` and
`ResidualFarTerms.lean` bound `residualLowerCorrected` near the origin and away from it.
`CouplingIdentity.lean` and `FiniteRankNonlocal.lean` use the two tail identities.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`: it has definitions and identities. The
estimates are in the modules named above.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.73), (6.81), (6.82), (6.87).
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_congr_nhds partialDeriv_const
  partialDeriv_sub)

open PDE (partialDeriv_add)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative partialDerivWithin)
open scoped Topology ContDiff

set_option linter.missingDocs true

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {Ψ : ℝ^2 → ℝ}

/-! ### The lower order part of the residual -/

/-- The temperature part `-δū·∇θ̄₀ + 2 δc̄ θ̄₀` of the lower order part of the residual, with
`δū = u(Ψ) - ∇^⊥ψ̄` and `δc̄ = c̄_E - c̄_ω`. -/
def temperatureResidualLower (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ) (Ψ : ℝ^2 → ℝ)
    (x : ℝ^2) : ℝ :=
  -advectiveDerivative (fun y ↦ rescaledVelocity c Ψ y - planarStreamVelocity P.streamFunction y)
      (truncatedProfile P χ ν).2 x +
    2 * (profileVorticityRate P c Ψ - P.vorticityRate) * (truncatedProfile P χ ν).2 x

/-- **The lower order part of the residual** `F̄_R` of Part I, (6.81), for the truncated profile
with the stream `Ψ` at the scale `c`: `F̄_R,ω = -δū·∇ω̄₀ + (r⁻⁴ - 1) ∂ₓθ̄₀ + δc̄ ω̄₀` and
`(F̄_R,η, F̄_R,ξ)` the gradient of `temperatureResidualLower`. -/
def residualLower (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ) (Ψ : ℝ^2 → ℝ) :
    PerturbationState where
  omega x :=
    -advectiveDerivative (fun y ↦ rescaledVelocity c Ψ y - planarStreamVelocity P.streamFunction y)
        (truncatedProfile P χ ν).1 x +
      (1 / radius c x ^ 4 - 1) * (∂[0] (truncatedProfile P χ ν).2) x +
      (profileVorticityRate P c Ψ - P.vorticityRate) * (truncatedProfile P χ ν).1 x
  eta := ∂[0] (temperatureResidualLower P χ ν c Ψ)
  xi := ∂[1] (temperatureResidualLower P χ ν c Ψ)

/-- The tails are the truncated profile minus the profile. -/
theorem vorticityTail_eq (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) :
    vorticityTail P χ ν = fun y ↦ (truncatedProfile P χ ν).1 y - P.vorticity y := by
  funext y; simp only [vorticityTail, truncatedProfile_fst_apply, truncationCutoff]; ring

/-- The temperature tail is the truncated temperature minus `m_ν + θ̄`. -/
theorem temperatureTail_eq (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) :
    temperatureTail P χ ν = fun y ↦
      (truncatedProfile P χ ν).2 y - (truncationLevel P ν + P.temperature y) := by
  funext y; simp only [temperatureTail, truncatedProfile_snd_apply, truncationCutoff]; ring

/-- **The temperature residual of the truncated profile split into tail, lower order part and the
Boussinesq temperature residual** on the open upper half-plane:
`F̄θ_E = F̄θ_T + F̄θ_R + F̄θ_2D + c̄_θ m_ν`. -/
theorem profileTemperatureResidual_eqOn (hP : P.Spec) (hν : 0 < ν) (hχ : IsTruncationCutoff χ) :
    EqOn (profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ)
      (fun y ↦ temperatureResidualTail P χ ν y + temperatureResidualLower P χ ν c Ψ y +
        (-advectiveDerivative (fun z ↦ P.spatialRate • z + planarStreamVelocity P.streamFunction z)
          P.temperature y + P.temperatureRate * P.temperature y) +
        P.temperatureRate * truncationLevel P ν) upperHalfPlane := by
  intro y hy
  have hn : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) fun z (hz : 0 < z 1) ↦ hz.le
  have dQ : DifferentiableAt ℝ (truncatedProfile P χ ν).2 y :=
    ((contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt hn).differentiableAt (by norm_num)
  have dθ : DifferentiableAt ℝ P.temperature y :=
    (hP.temperature_regular.contDiffOn.contDiffAt hn).differentiableAt (by norm_num)
  have dmθ : DifferentiableAt ℝ (fun z ↦ truncationLevel P ν + P.temperature z) y :=
    (differentiableAt_const _).add dθ
  have hd : ∀ k : Fin 2, (∂[k] (temperatureTail P χ ν)) y =
      (∂[k] (truncatedProfile P χ ν).2) y - (∂[k] P.temperature) y := by
    intro k
    rw [temperatureTail_eq, partialDeriv_sub dQ dmθ, partialDeriv_add (differentiableAt_const _) dθ,
      partialDeriv_const, zero_add]
  have hv : temperatureTail P χ ν y =
      (truncatedProfile P χ ν).2 y - (truncationLevel P ν + P.temperature y) :=
    congrFun (temperatureTail_eq P χ ν) y
  simp only [profileTemperatureResidual, temperatureResidualTail, temperatureResidualLower,
    advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, profileTransport,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hd, hv,
    FrozenProfile.temperatureRate, profileVorticityRate]
  ring

/-- The Boussinesq temperature residual near a point of the open upper half-plane. -/
private theorem temperatureResidual_eventuallyEq {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    P.temperatureResidual =ᶠ[𝓝 y] (fun z ↦
      -advectiveDerivative (fun w ↦ P.spatialRate • w + planarStreamVelocity P.streamFunction w)
        P.temperature z + P.temperatureRate * P.temperature z) :=
  Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) fun _ hz ↦
    P.temperatureResidual_eqOn hz

/-- The temperature part of the lower order residual is differentiable on the open upper
half-plane, for a `C²` stream and `2 c ν < 1`: inside `|x| ≤ 2ν` the radius `r = 1 - c y` does not
vanish, beyond it the truncated temperature vanishes near the point. -/
theorem differentiableAt_temperatureResidualLower (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : ContDiff ℝ 2 Ψ) (hcν : c * (2 * ν) < 1) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : DifferentiableAt ℝ (temperatureResidualLower P χ ν c Ψ) x := by
  by_cases hin : ‖x‖ ≤ 2 * ν
  · have hn : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun z (hz : 0 < z 1) ↦ hz.le
    have hc2 := (contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt hn
    have dQ : DifferentiableAt ℝ (truncatedProfile P χ ν).2 x := hc2.differentiableAt (by norm_num)
    have dQk : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (truncatedProfile P χ ν).2) x := fun k ↦
      (hc2.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
    have hr : radius c x ≠ 0 := by
      have h1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
      have : c * x 1 < 1 := by nlinarith
      unfold radius; linarith
    have du : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y k -
        planarStreamVelocity P.streamFunction y k) x := fun k ↦
      (differentiableAt_rescaledVelocity_apply hΨ hr k).sub
        ((hP.contDiffAt_velocity_apply hx k).differentiableAt (by norm_num))
    have heq : temperatureResidualLower P χ ν c Ψ = fun y ↦
        -((rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0) *
              (∂[0] (truncatedProfile P χ ν).2) y +
            (rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1) *
              (∂[1] (truncatedProfile P χ ν).2) y) +
          2 * (profileVorticityRate P c Ψ - P.vorticityRate) * (truncatedProfile P χ ν).2 y := by
      funext y
      simp only [temperatureResidualLower, advectiveDerivative_eq_sum_mul_partialDeriv,
        Fin.sum_univ_two, PiLp.sub_apply]
    rw [heq]
    exact (((du 0).mul (dQk 0)).add ((du 1).mul (dQk 1))).neg.add
      ((differentiableAt_const _).mul dQ)
  · push Not at hin
    have hev : (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hin] with y hy
      exact (truncatedProfile_eq_zero hχ hν hy.le).2
    have hz : ∀ k : Fin 2, (∂[k] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun k ↦ by
      funext w; exact partialDeriv_const (i := k) (x := w) (0 : ℝ)
    have hdk : ∀ k : Fin 2, ∂[k] (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun _ ↦ 0 := fun k ↦ by
      simpa [hz k] using hev.partialDeriv k
    have hT : temperatureResidualLower P χ ν c Ψ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hev, hdk 0, hdk 1] with y e e0 e1
      simp [temperatureResidualLower, advectiveDerivative_eq_sum_mul_partialDeriv,
        Fin.sum_univ_two, e, e0, e1]
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hT

/-- The temperature part of the residual tail is differentiable on the open upper half-plane. -/
theorem differentiableAt_temperatureResidualTail (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    DifferentiableAt ℝ (temperatureResidualTail P χ ν) x := by
  obtain ⟨-, hc₂⟩ := contDiffAt_tails hP hχ hν hx
  have hb : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (temperatureTail P χ ν)) x := fun k ↦
    (hc₂.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha : ∀ k : Fin 2, DifferentiableAt ℝ
      (fun z ↦ P.spatialRate * z k + planarStreamVelocity P.streamFunction z k) x := fun k ↦
    ((differentiableAt_const _).mul
      (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt).add
        ((hP.contDiffAt_velocity_apply hx k).differentiableAt (by norm_num))
  rw [temperatureResidualTail_eq]
  exact (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).neg.add
    ((differentiableAt_const _).mul (hc₂.differentiableAt (by norm_num)))

/-- **The decomposition of the residual difference** (Part I, (6.81)): on the open upper
half-plane `F̄ - F̄_2D = T + F̄_R` componentwise, for `c > 0`, a `C²` stream `Ψ` and
`2 c ν < 1`. -/
theorem rescaledResidual_sub_residual_eqOn (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : ContDiff ℝ 2 Ψ) (hcν : c * (2 * ν) < 1) (i : Fin 3) :
    EqOn ((rescaledResidual P (truncatedProfile P χ ν) c Ψ - P.residual).component i)
      ((residualTail P χ ν + residualLower P χ ν c Ψ).component i) upperHalfPlane := by
  intro x hx
  have hn : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun z (hz : 0 < z 1) ↦ hz.le
  fin_cases i
  · -- the vorticity component
    have dQ₁ : DifferentiableAt ℝ (truncatedProfile P χ ν).1 x :=
      ((contDiffOn_truncatedProfile_fst hP hχ hν).contDiffAt hn).differentiableAt (by norm_num)
    have dQ₂ : DifferentiableAt ℝ (truncatedProfile P χ ν).2 x :=
      ((contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt hn).differentiableAt (by norm_num)
    have dω : DifferentiableAt ℝ P.vorticity x :=
      (hP.vorticity_regular.contDiffOn.contDiffAt hn).differentiableAt (by norm_num)
    have dθ : DifferentiableAt ℝ P.temperature x :=
      (hP.temperature_regular.contDiffOn.contDiffAt hn).differentiableAt (by norm_num)
    have h1 : ∀ k : Fin 2, (∂[k] (vorticityTail P χ ν)) x =
        (∂[k] (truncatedProfile P χ ν).1) x - (∂[k] P.vorticity) x := fun k ↦ by
      rw [vorticityTail_eq, partialDeriv_sub dQ₁ dω]
    have dmθ : DifferentiableAt ℝ (fun z ↦ truncationLevel P ν + P.temperature z) x :=
      (differentiableAt_const _).add dθ
    have h2 : (∂[0] (temperatureTail P χ ν)) x =
        (∂[0] (truncatedProfile P χ ν).2) x - (∂[0] P.temperature) x := by
      rw [temperatureTail_eq, partialDeriv_sub dQ₂ dmθ,
        partialDeriv_add (differentiableAt_const _) dθ, partialDeriv_const, zero_add]
    have hv : vorticityTail P χ ν x = (truncatedProfile P χ ν).1 x - P.vorticity x :=
      congrFun (vorticityTail_eq P χ ν) x
    have hres : P.residual.omega x = _ := P.vorticityResidual_eqOn hx
    simp only [Fin.zero_eta, PerturbationState.component_zero, PerturbationState.sub_omega,
      PerturbationState.add_omega, Pi.sub_apply, Pi.add_apply]
    rw [hres]
    simp only [rescaledResidual, residualTail, residualLower,
      advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, profileTransport,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, hv,
      profileVorticityRate, div_eq_mul_inv, one_mul]
    ring
  all_goals
    -- the temperature components
    have dT := differentiableAt_temperatureResidualTail hP hχ hν hx
    have dL := differentiableAt_temperatureResidualLower hP hχ hν hc hΨ hcν hx
    have dθ : ContDiffAt ℝ 4 P.temperature x := hP.temperature_regular.contDiffOn.contDiffAt hn
    have d2 : DifferentiableAt ℝ (fun z ↦
        -advectiveDerivative (fun w ↦ P.spatialRate • w + planarStreamVelocity P.streamFunction w)
          P.temperature z + P.temperatureRate * P.temperature z) x := by
      have heq : (fun z ↦
          -advectiveDerivative (fun w ↦ P.spatialRate • w + planarStreamVelocity P.streamFunction w)
            P.temperature z + P.temperatureRate * P.temperature z) = fun z ↦
          -((P.spatialRate * z 0 + planarStreamVelocity P.streamFunction z 0) *
              (∂[0] P.temperature) z +
            (P.spatialRate * z 1 + planarStreamVelocity P.streamFunction z 1) *
              (∂[1] P.temperature) z) + P.temperatureRate * P.temperature z := by
        funext z
        simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [heq]
      have ha : ∀ k : Fin 2, DifferentiableAt ℝ
          (fun z ↦ P.spatialRate * z k + planarStreamVelocity P.streamFunction z k) x := fun k ↦
        ((differentiableAt_const _).mul
          (EuclideanSpace.proj k : ℝ^2 →L[ℝ] ℝ).differentiableAt).add
            ((hP.contDiffAt_velocity_apply hx k).differentiableAt (by norm_num))
      have hb : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] P.temperature) x := fun k ↦
        (dθ.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).neg.add
        ((differentiableAt_const _).mul (dθ.differentiableAt (by norm_num)))
    have hEv : profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ =ᶠ[𝓝 x] _ :=
      Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx)
        (profileTemperatureResidual_eqOn (c := c) (Ψ := Ψ) hP hν hχ)
    have key : ∀ k : Fin 2,
        (∂[k] (profileTemperatureResidual P (truncatedProfile P χ ν) c Ψ)) x -
            partialDerivWithin k P.temperatureResidual {y | 0 ≤ y 1} x =
          (∂[k] (temperatureResidualTail P χ ν)) x +
            (∂[k] (temperatureResidualLower P χ ν c Ψ)) x := by
      intro k
      rw [P.residual_eqOn k hx, partialDeriv_congr_nhds k hEv,
        partialDeriv_congr_nhds k (temperatureResidual_eventuallyEq hx),
        partialDeriv_add (g := fun _ ↦ P.temperatureRate * truncationLevel P ν) ?h0
          (differentiableAt_const _), partialDeriv_const, add_zero,
        partialDeriv_add (g := fun z ↦
          -advectiveDerivative (fun w ↦ P.spatialRate • w + planarStreamVelocity P.streamFunction w)
            P.temperature z + P.temperatureRate * P.temperature z) ?h1 d2, add_sub_cancel_right]
      case h0 => exact (dT.add dL).add d2
      case h1 => exact dT.add dL
      exact partialDeriv_add dT dL
  · exact key 0
  · exact key 1

/-! ### The jets of the residual difference -/

/-- **The jets of the residual difference**: for the stream `Ψ` of the truncated profile at the
scale `c > 0`, `D²ₖ(F̄ - F̄_2D)(0) = δc̄ D²ₖW̄(0) + [k = 0] 4 c θ̄_xx(0)`, with the strain
difference `δc̄ = u_x(Ψ)(0) - c_ω(ω̄)`. -/
theorem originJet_rescaledResidual_sub_residual (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (k : Fin 3) :
    (rescaledResidual P (truncatedProfile P χ ν) c Ψ - P.residual).originJet k =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * P.state.originJet k +
        if k = 0 then 4 * c * xxDerivAtOrigin P.temperature else 0 := by
  have hux : originLimit (P.velocityDeriv 0 0) = strainAtOrigin P.vorticity := hP.strain_eq
  have hcE : profileVorticityRate P c Ψ = P.spatialRate / 2 + rescaledStrain c Ψ := rfl
  have hcω : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
    rw [FrozenProfile.vorticityRate, hux]
  fin_cases k
  · obtain ⟨hF, eF⟩ := tendsto_mixedDeriv_rescaledResidual_omega hP hχ hν hc hΨ
    have eB : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 P.residual.omega x :=
      hP.eventually_contDiffAt_residual 0
    have h := tendsto_mixedDeriv_sub 1 0 eF eB hF hP.tendsto_mixedDeriv_residual_omega
    change mixedDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).omega x -
      P.residual.omega x) = _
    refine (Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h).trans ?_
    change _ = (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
      mixedDerivAtOrigin P.vorticity + 4 * c * xxDerivAtOrigin P.temperature
    rw [hcE, hcω]
    ring
  · obtain ⟨hF, eF⟩ := tendsto_mixedDeriv_rescaledResidual_eta hP hχ hν hc hΨ
    have eB : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 P.residual.eta x :=
      hP.eventually_contDiffAt_residual 1
    have h := tendsto_mixedDeriv_sub 1 0 eF eB hF hP.tendsto_mixedDeriv_residual_eta
    change mixedDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).eta x -
      P.residual.eta x) = _
    refine (Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h).trans ?_
    change _ = (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
      mixedDerivAtOrigin P.state.eta + 0
    rw [hcE, hcω, hux]
    ring
  · obtain ⟨hF, eF⟩ := tendsto_xxDeriv_rescaledResidual_xi hP hχ hν hc hΨ
    have eB : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 P.residual.xi x :=
      hP.eventually_contDiffAt_residual 2
    have h := tendsto_mixedDeriv_sub 0 0 eF eB hF hP.tendsto_xxDeriv_residual_xi
    change xxDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).xi x -
      P.residual.xi x) = _
    refine (Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h).trans ?_
    change _ = (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
      xxDerivAtOrigin P.state.xi + 0
    rw [hP.xxDerivAtOrigin_state_xi, hcE, hcω, hux]
    ring

/-- The jets `δc̄ D²ₖW̄(0) + [k = 0] 4 c θ̄_xx(0)` of the residual difference. -/
def residualDifferenceJet (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (k : Fin 3) : ℝ :=
  (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * P.state.originJet k +
    if k = 0 then 4 * c * xxDerivAtOrigin P.temperature else 0

/-- **The jet-corrected lower order part** `F̄_R - Σₖ jₖ F̄_{χ,k}` of the residual difference,
with the jets `jₖ = residualDifferenceJet`. -/
def residualLowerCorrected (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ) (Ψ : ℝ^2 → ℝ) :
    PerturbationState :=
  residualLower P χ ν c Ψ - ∑ k, residualDifferenceJet P c Ψ k • nonlinearRange k

/-- **The jet-corrected residual difference** is the truncation tail plus the jet-corrected lower
order part on the open upper half-plane, componentwise. -/
theorem jetCorrected_rescaledResidual_sub_residual_eqOn (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hcν : c * (2 * ν) < 1) (i : Fin 3) :
    EqOn ((jetCorrected (rescaledResidual P (truncatedProfile P χ ν) c Ψ - P.residual)).component i)
      ((residualTail P χ ν + residualLowerCorrected P χ ν c Ψ).component i) upperHalfPlane := by
  intro x hx
  have h := rescaledResidual_sub_residual_eqOn hP hχ hν hc hΨ.contDiff hcν i hx
  have hj : ∀ k, (rescaledResidual P (truncatedProfile P χ ν) c Ψ - P.residual).originJet k =
      residualDifferenceJet P c Ψ k :=
    originJet_rescaledResidual_sub_residual hP hχ hν hc hΨ
  simp only [jetCorrected, residualLowerCorrected, hj, PerturbationState.sub_component,
    PerturbationState.add_component, Pi.sub_apply, Pi.add_apply] at h ⊢
  rw [h]
  ring

end Euler.BoundaryBlowup
