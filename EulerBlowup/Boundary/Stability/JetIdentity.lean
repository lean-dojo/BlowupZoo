/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.PlanarJets
public import EulerBlowup.Boundary.Stability.ResidualJets
public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity
public import BoussinesqBlowup.Boundary.Stream.QuadraticVanishing

/-!
# The jet identity of the residual and of the operators on the finite-rank part

## Motivation

The coefficients of the nonlinear modes are second-order jets at the wall point of the forcing
of the perturbation equation. How do these jets for 3D Euler differ from the Boussinesq ones?
An exact identity is needed, because the difference must be small for the bootstrap of the
nonlinear modes (step 4 of the Euler outline, the nonlinear modes of Part I, Sections 6.4.5,
6.4.6 and 6.4.9; questions `bb-steps` and `bb-euler`).

## The idea

Chen and Hou, Part I, Section 6.4.5 (after (6.87)) and Section 6.4.9, compare the second-order
jets `D²ₖ = (∂_xy, ∂_xy, ∂_xx)` at the wall point of the 3D residual `F̄` of the truncated profile
and of the difference `(𝓛 - 𝓛_2D) G` of the 3D and the Boussinesq linearizations on a state `G`
vanishing to first order, with the jets of the Boussinesq residual. At a fixed time with the scale
`c > 0`, the profile stream `Ψ`, a stream `φ` of `G.ω` at the scale `c` and a half-plane stream
`ψ` of `G.ω`:

`D²ₖ(F̄ + (𝓛 - 𝓛_2D) G)(0) - D²ₖF̄_2D(0)`
`  = d (D²ₖW̄(0) + D²ₖG(0)) + d₂ D²ₖW̄(0) + [k = 0] 4 c θ̄_xx(0)`,

`d = u_x(Ψ)(0) - c_ω(ω̄)`, `d₂ = u_x(φ)(0) - c_ω(ψ)`. The profile residual is retained as
forcing; no assumption that it vanishes is made, and only its jets enter the comparison. The proof
subtracts the jets of the four operators (`OperatorJets.lean`, `PlanarJets.lean`, and the
Boussinesq residual jets of `FrozenProfile.Spec`). On the horizon of a supported history the
finite-rank part is a Duhamel sum of the modes, which vanishes to first order at the wall point
and beyond the box of the modes, so the identity applies to `G = Ŵ₂`.

## Main results

* `jets_residual_add_sub`: the jet identity at a fixed time (all profiles with `P.Spec`, all
  truncation cutoffs, all states `G` vanishing to first order with the symmetry of the modes,
  with the stated streams).
* `jets_residual_add`: the jets are additive,
  `D²ₖ(F̄ + (𝓛 - 𝓛_2D) G)(0) - D²ₖF̄_2D(0) = D²ₖ(F̄ - F̄_2D)(0) + D²ₖ((𝓛 - 𝓛_2D) G)(0)` (the same
  scope).
* `residualJetIdentity_of_certificates`: the proposition `ResidualJetIdentity` for every
  threshold `ν₁ > 0`, that is the identity for `G = Ŵ₂` on the horizon of every supported history
  (all profiles with `P.Spec`, all data and budgets with the bundle).
* `Certificates.isQuadraticJetState_duhamelSum` and
  `Certificates.duhamelSum_component_eq_zero_of_lt_norm`: a Duhamel sum of the modes is a
  quadratic jet state and vanishes on the closed upper half-plane outside the disc of radius
  `2 max(L, 0) + 1` (all data with the bundle, all continuous coefficients).
* `IsHalfPlaneStream.isJetStream_of_eq_zero`: a half-plane stream of a `C³` odd vorticity with
  bounded support is a jet stream; `FrozenProfile.Spec.xxDerivAtOrigin_state_xi`:
  `ξ̄_xx(0) = η̄_xy(0)` for the profile.

## Relations

`ResidualJetIdentity` is defined in `ResidualJets.lean`, where `residualJetEstimate_of_identity`
turns the identity into the estimate `C₃ (δ + ν^{-γ})` of the jet difference, and
`exists_modesEstimate` (`NonlinearModes.lean`) compares the nonlinear modes from it.
`exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) and
`exists_closing_of_certificates` (`Closing.lean`) apply `residualJetIdentity_of_certificates`.
`FiniteRankComparison.lean`, `ForcingComparison.lean` and `SplitConstruction.lean` use the two
identities and the properties of the Duhamel sums; the support statement is used by about ten
modules of this folder.

## What stays open

Nothing in this module: the identity is exact. `P.Spec` and the bundle are hypotheses of the
statement for histories.
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open scoped Topology

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {Ψ φ ψ : ℝ^2 → ℝ} {G : PerturbationState}

/-- `ξ̄_xx(0) = η̄_xy(0)` for the profile. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.xxDerivAtOrigin_state_xi (hP : P.Spec) :
    xxDerivAtOrigin P.state.xi = mixedDerivAtOrigin P.state.eta := by
  rw [xxDerivAtOrigin_congr P.state_xi_eqOn]
  refine Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (hP.tendsto_mixedDeriv_eta.congr' ?_)
  refine eventuallyEq_nhdsWithin_of_eqOn ?_
  exact eqOn_partialDeriv isOpen_upperHalfPlane (Boussinesq.eqOn_partialDeriv_comm
    (hP.evenTemperature.smooth.contDiffOn.of_le (by norm_num))) 0

/-- **The jet identity at a fixed time.** For `P.Spec`, a truncation `χ` with `ν > 0`, the scale
`c > 0` and the stream `Ψ` of the truncated profile at the scale `c`, and a state `G` vanishing to
first order at the wall point with the symmetry of the modes, whose vorticity is `C³` on the closed
upper half-plane and vanishes there beyond a radius, with a stream `φ` at the scale `c` and a
half-plane jet stream `ψ`:
`D²ₖ(F̄ + (𝓛 - 𝓛_2D) G)(0) - D²ₖF̄_2D(0)` equals
`d (D²ₖW̄(0) + D²ₖG(0)) + d₂ D²ₖW̄(0) + [k = 0] 4 c θ̄_xx(0)` with `d = u_x(Ψ)(0) - c_ω(ω̄)` and
`d₂ = u_x(φ)(0) - c_ω(ψ)`. -/
theorem jets_residual_add_sub (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hG : IsQuadraticJetState G) (hGC : ContDiffOn ℝ 3 G.omega H̄) {R : ℝ} (hR : 0 < R)
    (hG0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G.omega x = 0) (hφ : IsRescaledStream c G.omega φ)
    (hψ : IsJetStream ψ) (hpoisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = G.omega x)
    (k : Fin 3) :
    (rescaledResidual P (truncatedProfile P χ ν) c Ψ +
        (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G -
          P.linearizedOperator G ψ)).originJet k - P.residual.originJet k =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          (P.state.originJet k + G.originJet k) +
        (rescaledStrain c φ - streamStrain ψ) * P.state.originJet k +
        if k = 0 then 4 * c * xxDerivAtOrigin P.temperature else 0 := by
  have hq₀ : Tendsto (∂[0] (∂[1] G.omega)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin G.omega)) :=
    tendsto_originLimit (hG.omega.smooth.exists_tendsto [0, 1] (by norm_num))
  have hq₁ : Tendsto (∂[0] (∂[1] G.eta)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin G.eta)) :=
    tendsto_originLimit (hG.eta.smooth.exists_tendsto [0, 1] (by norm_num))
  have hq₂ : Tendsto (∂[0] (∂[0] G.xi)) (𝓝[upperHalfPlane] 0)
      (𝓝 (xxDerivAtOrigin G.xi)) :=
    tendsto_originLimit (hG.xi.smooth.exists_tendsto [0, 0] (by norm_num))
  have hux : originLimit (P.velocityDeriv 0 0) = strainAtOrigin P.vorticity := hP.strain_eq
  have hcE : profileVorticityRate P c Ψ = P.spatialRate / 2 + rescaledStrain c Ψ := rfl
  have hcω : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
    rw [FrozenProfile.vorticityRate, hux]
  fin_cases k
  · -- the vorticity jet
    obtain ⟨hF, eF⟩ := tendsto_mixedDeriv_rescaledResidual_omega hP hχ hν hc hΨ
    obtain ⟨hL, eL⟩ := tendsto_mixedDeriv_rescaledLinearization_omega hP hχ hν hc hΨ hG hGC hR
      hG0 hφ hq₀ hq₁
    obtain ⟨hL₂, eL₂⟩ := tendsto_mixedDeriv_linearizedOperator_omega hP hG hψ hpoisson hq₀ hq₁
    have eLL : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega x -
          (P.linearizedOperator G ψ).omega x) x := by
      filter_upwards [eL, eL₂] with x h1 h2 using h1.sub h2
    have h := tendsto_mixedDeriv_add 1 0 eF eLL hF (tendsto_mixedDeriv_sub 1 0 eL eL₂ hL hL₂)
    set X : PerturbationState := rescaledResidual P (truncatedProfile P χ ν) c Ψ +
      (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G - P.linearizedOperator G ψ)
      with hX
    have e1 : mixedDerivAtOrigin X.omega = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (f := ∂[0] (∂[1] X.omega)) h
    have e2 : mixedDerivAtOrigin P.residual.omega = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_omega
    change mixedDerivAtOrigin X.omega - mixedDerivAtOrigin P.residual.omega =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          (mixedDerivAtOrigin P.vorticity + mixedDerivAtOrigin G.omega) +
        (rescaledStrain c φ - streamStrain ψ) * mixedDerivAtOrigin P.vorticity +
        4 * c * xxDerivAtOrigin P.temperature
    rw [e1, e2]
    rw [hcE, hcω]
    simp only [FrozenProfile.jetRateOmega, hcω]
    ring
  · -- the `η` jet
    obtain ⟨hF, eF⟩ := tendsto_mixedDeriv_rescaledResidual_eta hP hχ hν hc hΨ
    obtain ⟨hL, eL⟩ := tendsto_mixedDeriv_rescaledLinearization_eta hP hχ hν hc hΨ hG hGC hR hG0
      hφ hq₁
    obtain ⟨hL₂, eL₂⟩ := tendsto_mixedDeriv_linearizedOperator_eta hP hG hψ hpoisson hq₁
    have eLL : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta x -
          (P.linearizedOperator G ψ).eta x) x := by
      filter_upwards [eL, eL₂] with x h1 h2 using h1.sub h2
    have h := tendsto_mixedDeriv_add 1 0 eF eLL hF (tendsto_mixedDeriv_sub 1 0 eL eL₂ hL hL₂)
    set X : PerturbationState := rescaledResidual P (truncatedProfile P χ ν) c Ψ +
      (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G - P.linearizedOperator G ψ)
      with hX
    have e1 : mixedDerivAtOrigin X.eta = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (f := ∂[0] (∂[1] X.eta)) h
    have e2 : mixedDerivAtOrigin P.residual.eta = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_eta
    change mixedDerivAtOrigin X.eta - mixedDerivAtOrigin P.residual.eta =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          (mixedDerivAtOrigin P.state.eta + mixedDerivAtOrigin G.eta) +
        (rescaledStrain c φ - streamStrain ψ) * mixedDerivAtOrigin P.state.eta + 0
    rw [e1, e2]
    rw [hcE, hcω, hux]
    simp only [FrozenProfile.jetRateTheta, hcω, hux]
    ring
  · -- the `ξ` jet
    obtain ⟨hF, eF⟩ := tendsto_xxDeriv_rescaledResidual_xi hP hχ hν hc hΨ
    obtain ⟨hL, eL⟩ := tendsto_xxDeriv_rescaledLinearization_xi hP hχ hν hc hΨ hG hGC hR hG0
      hφ hq₂
    obtain ⟨hL₂, eL₂⟩ := tendsto_xxDeriv_linearizedOperator_xi hP hG hψ hpoisson hq₂
    have eLL : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi x -
          (P.linearizedOperator G ψ).xi x) x := by
      filter_upwards [eL, eL₂] with x h1 h2 using h1.sub h2
    have h := tendsto_mixedDeriv_add 0 0 eF eLL hF (tendsto_mixedDeriv_sub 0 0 eL eL₂ hL hL₂)
    set X : PerturbationState := rescaledResidual P (truncatedProfile P χ ν) c Ψ +
      (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G - P.linearizedOperator G ψ)
      with hX
    have e1 : xxDerivAtOrigin X.xi = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (f := ∂[0] (∂[0] X.xi)) h
    have e2 : xxDerivAtOrigin P.residual.xi = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto hP.tendsto_xxDeriv_residual_xi
    change xxDerivAtOrigin X.xi - xxDerivAtOrigin P.residual.xi =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          (xxDerivAtOrigin P.state.xi + xxDerivAtOrigin G.xi) +
        (rescaledStrain c φ - streamStrain ψ) * xxDerivAtOrigin P.state.xi + 0
    rw [e1, e2]
    rw [hP.xxDerivAtOrigin_state_xi, hcE, hcω, hux]
    simp only [FrozenProfile.jetRateTheta, hcω, hux]
    ring

/-- The Boussinesq residual is `C²` near the wall point in the open upper half-plane: on the open
upper half-plane it is the rescaled tendency of the profile, which is smooth up to the boundary. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.eventually_contDiffAt_residual
    (hP : P.Spec) (k : Fin 3) :
    ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 (P.residual.component k) x := by
  have hθ : IsSmoothToBoundary 4 P.temperature :=
    IsSmoothToBoundary.of_contDiffOn hP.temperature_regular.contDiffOn
  have hω : IsSmoothToBoundary 4 P.vorticity :=
    IsSmoothToBoundary.of_contDiffOn hP.vorticity_regular.contDiffOn
  have hψ : IsSmoothToBoundary 4 P.streamFunction :=
    IsSmoothToBoundary.of_contDiffOn hP.streamFunction_regular
  have transfer : ∀ {f g : ℝ^2 → ℝ}, IsSmoothToBoundary 2 g → EqOn f g upperHalfPlane →
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 f x := fun hg hfg ↦ by
    filter_upwards [hg.eventually_contDiffAt, self_mem_nhdsWithin] with x hx hxu
    exact hx.congr_of_eventuallyEq (eventuallyEq_of_mem
      (isOpen_upperHalfPlane.mem_nhds hxu) hfg)
  fin_cases k
  · exact transfer (IsSmoothToBoundary.rescaledVorticityTendency _ _ (hω.mono (by norm_num))
      ((hθ.partialDeriv 0).mono (by norm_num)) (hψ.mono (by norm_num)))
      FrozenProfile.Spec.vorticityResidual_eq
  · exact transfer (IsSmoothToBoundary.rescaledEtaTendency _ _ (hθ.partialDeriv 0)
      ((hθ.partialDeriv 1).mono (by norm_num)) hψ) hP.eqOn_residual_eta
  · exact transfer (IsSmoothToBoundary.rescaledXiTendency _ _
      ((hθ.partialDeriv 0).mono (by norm_num)) (hθ.partialDeriv 1) hψ) hP.eqOn_residual_xi

/-- **The jets of the residual and of the operators on a state are additive**: in the situation of
`jets_residual_add_sub`, `D²ₖ(F̄ + (𝓛 - 𝓛_2D) G)(0) - D²ₖF̄_2D(0)` is
`D²ₖ(F̄ - F̄_2D)(0) + D²ₖ((𝓛 - 𝓛_2D) G)(0)`: each of the four operators has a limit of its
second-order jet at the wall point and is `C²` near it in the open upper half-plane. -/
theorem jets_residual_add (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (hc : 0 < c) (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hG : IsQuadraticJetState G) (hGC : ContDiffOn ℝ 3 G.omega H̄) {R : ℝ} (hR : 0 < R)
    (hG0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G.omega x = 0) (hφ : IsRescaledStream c G.omega φ)
    (hψ : IsJetStream ψ) (hpoisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = G.omega x)
    (k : Fin 3) :
    (rescaledResidual P (truncatedProfile P χ ν) c Ψ +
        (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G -
          P.linearizedOperator G ψ)).originJet k - P.residual.originJet k =
      (rescaledResidual P (truncatedProfile P χ ν) c Ψ - P.residual).originJet k +
        (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G -
          P.linearizedOperator G ψ).originJet k := by
  have hq₀ : Tendsto (∂[0] (∂[1] G.omega)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin G.omega)) :=
    tendsto_originLimit (hG.omega.smooth.exists_tendsto [0, 1] (by norm_num))
  have hq₁ : Tendsto (∂[0] (∂[1] G.eta)) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin G.eta)) :=
    tendsto_originLimit (hG.eta.smooth.exists_tendsto [0, 1] (by norm_num))
  have hq₂ : Tendsto (∂[0] (∂[0] G.xi)) (𝓝[upperHalfPlane] 0)
      (𝓝 (xxDerivAtOrigin G.xi)) :=
    tendsto_originLimit (hG.xi.smooth.exists_tendsto [0, 0] (by norm_num))
  have e₀ := hP.eventually_contDiffAt_residual 0
  have e₁ := hP.eventually_contDiffAt_residual 1
  have e₂ := hP.eventually_contDiffAt_residual 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at e₀ e₁ e₂
  fin_cases k
  · obtain ⟨hF, eF⟩ := tendsto_mixedDeriv_rescaledResidual_omega hP hχ hν hc hΨ
    obtain ⟨hL, eL⟩ := tendsto_mixedDeriv_rescaledLinearization_omega hP hχ hν hc hΨ hG hGC hR
      hG0 hφ hq₀ hq₁
    obtain ⟨hL₂, eL₂⟩ := tendsto_mixedDeriv_linearizedOperator_omega hP hG hψ hpoisson hq₀ hq₁
    have hF₂ := hP.tendsto_mixedDeriv_residual_omega
    have eLL : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega x -
          (P.linearizedOperator G ψ).omega x) x := by
      filter_upwards [eL, eL₂] with x h1 h2 using h1.sub h2
    have h3 := tendsto_mixedDeriv_sub 1 0 eL eL₂ hL hL₂
    have h1 := tendsto_mixedDeriv_add 1 0 eF eLL hF h3
    have h2 := tendsto_mixedDeriv_sub 1 0 eF e₀ hF hF₂
    change mixedDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).omega x +
        ((rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega x -
          (P.linearizedOperator G ψ).omega x)) - mixedDerivAtOrigin P.residual.omega =
      mixedDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).omega x -
          P.residual.omega x) +
        mixedDerivAtOrigin (fun x ↦
          (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).omega x -
          (P.linearizedOperator G ψ).omega x)
    rw [mixedDerivAtOrigin, mixedDerivAtOrigin, mixedDerivAtOrigin, mixedDerivAtOrigin,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h1,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto hF₂,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h2,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h3]
    ring
  · obtain ⟨hF, eF⟩ := tendsto_mixedDeriv_rescaledResidual_eta hP hχ hν hc hΨ
    obtain ⟨hL, eL⟩ := tendsto_mixedDeriv_rescaledLinearization_eta hP hχ hν hc hΨ hG hGC hR hG0
      hφ hq₁
    obtain ⟨hL₂, eL₂⟩ := tendsto_mixedDeriv_linearizedOperator_eta hP hG hψ hpoisson hq₁
    have hF₂ := hP.tendsto_mixedDeriv_residual_eta
    have eLL : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta x -
          (P.linearizedOperator G ψ).eta x) x := by
      filter_upwards [eL, eL₂] with x h1 h2 using h1.sub h2
    have h3 := tendsto_mixedDeriv_sub 1 0 eL eL₂ hL hL₂
    have h1 := tendsto_mixedDeriv_add 1 0 eF eLL hF h3
    have h2 := tendsto_mixedDeriv_sub 1 0 eF e₁ hF hF₂
    change mixedDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).eta x +
        ((rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta x -
          (P.linearizedOperator G ψ).eta x)) - mixedDerivAtOrigin P.residual.eta =
      mixedDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).eta x -
          P.residual.eta x) +
        mixedDerivAtOrigin (fun x ↦
          (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).eta x -
          (P.linearizedOperator G ψ).eta x)
    rw [mixedDerivAtOrigin, mixedDerivAtOrigin, mixedDerivAtOrigin, mixedDerivAtOrigin,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h1,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto hF₂,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h2,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h3]
    ring
  · obtain ⟨hF, eF⟩ := tendsto_xxDeriv_rescaledResidual_xi hP hχ hν hc hΨ
    obtain ⟨hL, eL⟩ := tendsto_xxDeriv_rescaledLinearization_xi hP hχ hν hc hΨ hG hGC hR hG0
      hφ hq₂
    obtain ⟨hL₂, eL₂⟩ := tendsto_xxDeriv_linearizedOperator_xi hP hG hψ hpoisson hq₂
    have hF₂ := hP.tendsto_xxDeriv_residual_xi
    have eLL : ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2
        (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi x -
          (P.linearizedOperator G ψ).xi x) x := by
      filter_upwards [eL, eL₂] with x h1 h2 using h1.sub h2
    have h3 := tendsto_mixedDeriv_sub 0 0 eL eL₂ hL hL₂
    have h1 := tendsto_mixedDeriv_add 0 0 eF eLL hF h3
    have h2 := tendsto_mixedDeriv_sub 0 0 eF e₂ hF hF₂
    change xxDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).xi x +
        ((rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi x -
          (P.linearizedOperator G ψ).xi x)) - xxDerivAtOrigin P.residual.xi =
      xxDerivAtOrigin (fun x ↦ (rescaledResidual P (truncatedProfile P χ ν) c Ψ).xi x -
          P.residual.xi x) +
        xxDerivAtOrigin (fun x ↦ (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G).xi x -
          (P.linearizedOperator G ψ).xi x)
    rw [xxDerivAtOrigin, xxDerivAtOrigin, xxDerivAtOrigin, xxDerivAtOrigin,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h1,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto hF₂,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h2,
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto h3]
    ring

/-! ### The finite-rank part at the wall point -/

section FiniteRank

variable {D : FiniteRankData}

/-- A half-plane stream function of a `C³` vorticity odd in `x₀` that vanishes on the closed
upper half-plane outside a ball is a jet stream: it is the stream of the compactly supported
cutoff of the vorticity. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsHalfPlaneStream.isJetStream_of_eq_zero
    {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ) (hω : ContDiff ℝ 3 ω)
    (hodd : IsTangentiallyOdd ω) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → ω x = 0) : IsJetStream ψ := by
  obtain ⟨ω', hω'c, hω's, hodd', heq⟩ := exists_hasCompactSupport_eqOn_of_eq_zero hω hodd hR hsupp
  exact (hψ.congr_vorticity fun x hx ↦ heq x (le_of_lt hx)).isJetStream hω'c hω's hodd'

end FiniteRank

/-! ### The Duhamel sums of the modes at the wall point -/

variable {D : FiniteRankData} {B : Budgets D}

/-- **A Duhamel sum of the modes is a quadratic jet state**: with the certificate bundle and
coefficients continuous on `[0, t]`, `∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` is `C³`, has the symmetry of
the modes, its `ξ` component vanishes on the vertical axis, and its first jets `ω_x`, `η_x`
vanish at the wall point with those of the modes. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.isQuadraticJetState_duhamelSum
    (C : Certificates P D B) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) : IsQuadraticJetState (D.duhamelSum a t) := by
  set F := D.duhamelSum a t
  have hreg : ∀ j, ContDiff ℝ 3 (F.component j) := C.contDiff_duhamelSum_component ht ha
  obtain ⟨Rs, -, -, -, -⟩ := C.separated.exists_separated
  have hpar : ∀ j (x : ℝ^2), 0 ≤ x 1 →
      F.component j (coordinateReflection 0 x) = componentParity j * F.component j x :=
    fun j x hx ↦ FiniteRankData.duhamelSum_component_reflection C.spaceTime ht j hx
  have hjet : ∀ j (i : Fin 2), (∂[i] (F.component j)) 0 = 0 := fun j i ↦
    Rs.partialDeriv_duhamelSum_eq_zero ht ha j i fun m τ hτ ↦
      ((C.spaceTime.vanishes m τ j hτ).eq_zero_of_two
        (((C.spaceTime.regular m τ j hτ).1.differentiable (by norm_num)) 0)).2 i
  have htend : ∀ j, Tendsto (∂[0] (F.component j)) (𝓝[upperHalfPlane] 0) (𝓝 0) := fun j ↦ by
    have h := (((hreg j).of_le (by norm_num)).continuous_partialDeriv 0).tendsto 0
    rw [hjet j 0] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact
    { omega := ⟨IsSmoothToBoundary.of_contDiffOn (hreg 0).contDiffOn, fun x hx ↦ by
        simpa [componentParity] using hpar 0 x (le_of_lt hx)⟩
      eta := ⟨IsSmoothToBoundary.of_contDiffOn (hreg 1).contDiffOn, fun x hx ↦ by
        simpa [componentParity] using hpar 1 x (le_of_lt hx)⟩
      xi := ⟨IsSmoothToBoundary.of_contDiffOn (hreg 2).contDiffOn, fun x hx ↦ by
          simpa [componentParity] using hpar 2 x (le_of_lt hx),
        fun x hx hx0 ↦ FiniteRankData.duhamelSum_component_eq_zero_of_forall ht 2
          fun m τ hτ ↦ (C.spaceTime.even m τ hτ).2 x hx0 (le_of_lt hx)⟩
      tendsto_omega_x := htend 0
      tendsto_eta_x := htend 1 }

/-- **A Duhamel sum of the modes vanishes beyond the box of the modes**: on the closed upper
half-plane its components vanish outside the disc of radius `2 max(L, 0) + 1`, `L` the support
budget of the modes, for any coefficients. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.duhamelSum_component_eq_zero_of_lt_norm
    (C : Certificates P D B) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) {x : ℝ^2}
    (hx : 0 ≤ x 1) (hxL : 2 * max B.spaceTime.support 0 + 1 < ‖x‖) :
    (D.duhamelSum a t).component j x = 0 :=
  FiniteRankData.duhamelSum_component_eq_zero
    (fun m τ j z hτ hz hzL ↦ C.spaceTime.support.2 m τ j z hτ hz hzL) ht j hx
    (lt_abs_or_lt_of_two_mul_lt_norm hx (by
      have := le_max_left B.spaceTime.support 0
      linarith))

/-! ### The identity on the horizon of a supported history -/

/-- **The residual jet identity** of Part I, Section 6.4.5 after (6.87) and Section 6.4.9: for
`P.Spec` and the certificate bundle it holds for every threshold `ν₁ > 0`. It is the exact
starting point of the comparison of the nonlinear modes. Proof: on the horizon the
finite-rank part `Ŵ₂ = W - W₁` is a Duhamel sum of the modes, so it is a quadratic jet state
that vanishes beyond the box of the modes; `φ - φ₁` is a rescaled stream and `ψ₂` a half-plane
stream of its vorticity, and `jets_residual_add_sub` applies at each time. -/
theorem residualJetIdentity_of_certificates (hP : P.Spec) (C : Certificates P D B) {ν₂ ν₁ : ℝ}
    (hν₁ : 0 < ν₁) : ResidualJetIdentity P D χ ν₂ ν₁ := by
  intro ν hν δ _ S hS t ht k
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  set F := S.finiteRankPart P D χ ν t with hFdef
  have hW₂ : S.perturbation P χ ν t - S.remainder t = F := by
    rw [hS.split.eq_sub t ht, sub_sub_cancel]
  have hcoef := hS.split.continuousOn_coefficient_Icc ht
  have hreg : ∀ j, ContDiff ℝ 3 (F.component j) := C.contDiff_duhamelSum_component ht.1 hcoef
  have hG : IsQuadraticJetState F := C.isQuadraticJetState_duhamelSum ht.1 hcoef
  have hL : 0 < 2 * max B.spaceTime.support 0 + 1 := by
    have := le_max_right B.spaceTime.support 0; linarith
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * max B.spaceTime.support 0 + 1 < ‖x‖ → F.omega x = 0 :=
    fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hx hxL
  have hφ : IsRescaledStream (S.scale t) F.omega
      (fun x ↦ S.stream t x - S.remainderStream t x) := by
    rw [← hW₂, PerturbationState.sub_omega]
    exact ((hA.solution.stream t ht').sub (hA.profileStream t ht')).sub
      (hS.split.remainderStream t ht)
  have hψ : IsHalfPlaneStream F.omega (S.modeStream t) := hW₂ ▸ hS.split.modeStream t ht
  have hodd : IsTangentiallyOdd F.omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have key := jets_residual_add_sub hP hA.cutoff (hν₁.trans_le hν)
    (hA.solution.scale_pos t ht') (hA.profileStream t ht') hG (hreg 0).contDiffOn hL hsupp hφ
    (hψ.isJetStream_of_eq_zero (hreg 0) hodd hL hsupp) hψ.poisson k
  rw [SplitHistory.residualJet, hW₂]
  exact key

end Euler.BoundaryBlowup
