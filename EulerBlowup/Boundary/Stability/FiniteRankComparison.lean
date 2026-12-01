/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.OperatorDifference
public import EulerBlowup.Boundary.Stability.JetIdentity
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The jet-corrected operator difference on the finite-rank part

## Motivation

The equation of `W₁` is forced by the difference `(𝓛 - 𝓛_2D) Ŵ₂` of the Euler and the Boussinesq
linearized operators on the finite-rank part, with its jets at the origin taken out. Into which
parts does this forcing split, and which bounds of the parts suffice? (step 4 of the Euler
outline, the operators of `Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.9, bound the forcing of `W₁` by the operators on the
finite-rank part, `I = (𝓛 - 𝓛_2D) Ŵ₂ - Σₖ D²ₖ((𝓛 - 𝓛_2D) Ŵ₂)(0) F̄_{χ,k}` (the field `finiteRank`
of `InnerComparisons`), through its local and nonlocal parts. With
`d = u_x(Ψ̄)(0) - c_ω(ω̄) = c̄_ω - c̄_ω,2D` the difference of the profile rates,
`s = u_x(φ₂)(0) - c_ω,2D(ψ₂)` the difference of the strains of the streams of `Ŵ₂`, and
`q = D²Ŵ₂(0)`, `p = D²W̄(0)` the jets of the finite-rank part and of the profile:

* the jets of the operator difference are `D²ₖ((𝓛 - 𝓛_2D) G)(0) = d qₖ + s pₖ` for a state `G`
  vanishing to first order with the symmetry of the modes, by the jets of the four operators of
  `OperatorJets.lean` and `PlanarJets.lean`;
* the corrected local part is the local part minus `Σₖ d qₖ F̄_{χ,k}`, the corrected nonlocal part
  is the nonlocal part minus `Σₖ s pₖ F̄_{χ,k}`; on the open upper half-plane their sum is `I`;
* bounds `K σ` of the two corrected parts in every `Xᵢ`, `σ = δ + ν^{-γ}`, give the field
  `finiteRank` with the constant `2 K`.

The corrected local part acts on `Ŵ₂` through the difference of the profile velocities and is
supported in the union of the box of the modes and of the supports of the nonlinear ranges
(`finiteRankRadius`); the corrected nonlocal part acts on the profile through the
difference of the 3D and the planar velocity of `Ŵ₂` and keeps the planar tails of the
untruncated profile beyond the truncation. Both vanish to third order at the origin.

## Main results

* `jets_rescaledLinearization_sub_linearizedOperator`: `D²ₖ((𝓛 - 𝓛_2D) G)(0) = d qₖ + s pₖ` (all
  profiles with `P.Spec`, all truncation cutoffs, all states `G` and streams with the stated
  regularity and symmetry).
* `correctedLocalDifference`, `correctedNonlocalDifference` (definitions): the two corrected
  parts.
* `SplitHistory.IsSupportedHistory.finiteRankStreams`: `φ₂ = φ - φ₁` is a rescaled stream of
  `ω̂₂`, and `ψ₂` is its half-plane stream and a jet stream (all supported histories, with the
  bundle).
* `SplitHistory.IsSupportedHistory.jetCorrected_eqOn`: on the open upper half-plane `I` is the sum
  of the two corrected parts, in every component (all supported histories, with `P.Spec` and the
  bundle).
* `FiniteRankDifferenceBounds` (a structure of two statements): the bounds `K σ` of the two
  corrected parts in every `Xᵢ`, for the finite-rank part of every bootstrap history.
* `FiniteRankDifferenceBounds.finiteRank`: these bounds give the field `finiteRank` of
  `InnerComparisons` with the constant `2 K` and the same threshold (all profiles with `P.Spec`,
  all data and budgets with the bundle).

## Relations

The local and nonlocal parts `localDifference`, `nonlocalDifference` and the identity
`rescaledLinearization_sub_linearizedOperator_eqOn` are in `OperatorDifference.lean`; the jets
of the operators in `OperatorJets.lean` and `PlanarJets.lean`; the ranges `nonlinearRange` of
the nonlinear modes in `BoussinesqBlowup/Boundary/Interfaces/FiniteRank.lean`; the correction
`jetCorrected` in `InnerComparisons.lean`.

`FiniteRankLocalNear.lean` and `FiniteRankLocalFar.lean` bound the corrected local part,
`FiniteRankNonlocalNear.lean`, `FiniteRankNonlocal.lean` and `FiniteRankEstimate.lean` the
corrected nonlocal part. `exists_finiteRankComparison` (`FiniteRankEstimate.lean`) builds
`FiniteRankDifferenceBounds` from them and applies `FiniteRankDifferenceBounds.finiteRank`.
`SplitHistory.IsSupportedHistory.finiteRankStreams` is used by the modules `FiniteRank*` that
work with the streams of `Ŵ₂`.

## What stays open

The bounds of the two corrected parts are the hypothesis `FiniteRankDifferenceBounds` of
`FiniteRankDifferenceBounds.finiteRank`; this module does not prove them.
`exists_finiteRankComparison` does.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.87), (6.92), Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open scoped Topology

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### The jets of the operator difference -/

section Jets

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {Ψ φ ψ : ℝ^2 → ℝ} {G : PerturbationState}

/-- **The jets of the difference of the linearizations**, Part I, Section 6.4.9: for `P.Spec`, a
truncation `χ` with `ν > 0`, the scale `c > 0` and the stream `Ψ` of the truncated profile, and a
state `G` vanishing to first order with the symmetry of the modes, `C³` with vorticity vanishing
on the closed upper half-plane beyond a radius, a stream `φ` of `G.ω` at the scale `c` and a
half-plane jet stream `ψ`: `D²ₖ((𝓛 - 𝓛_2D) G)(0) = d D²ₖG(0) + d₂ D²ₖW̄(0)` with
`d = u_x(Ψ)(0) - c_ω(ω̄)` and `d₂ = u_x(φ)(0) - c_ω(ψ)`. So the jet correction of the operator
difference splits into a correction of the local part and one of the nonlocal part. Proof: for
each of the three jets, the limits at the origin of the Euler operator (`OperatorJets.lean`) and
of the Boussinesq operator (`PlanarJets.lean`) on such a state. -/
theorem jets_rescaledLinearization_sub_linearizedOperator (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) (hν : 0 < ν) (hc : 0 < c)
    (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ)
    (hG : IsQuadraticJetState G) (hGC : ContDiffOn ℝ 3 G.omega H̄) {R : ℝ} (hR : 0 < R)
    (hG0 : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → G.omega x = 0) (hφ : IsRescaledStream c G.omega φ)
    (hψ : IsJetStream ψ) (hpoisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = G.omega x)
    (k : Fin 3) :
    (rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G -
        P.linearizedOperator G ψ).originJet k =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * G.originJet k +
        (rescaledStrain c φ - streamStrain ψ) * P.state.originJet k := by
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
  set X : PerturbationState := rescaledLinearization P (truncatedProfile P χ ν) c Ψ φ G -
    P.linearizedOperator G ψ with hX
  fin_cases k
  · obtain ⟨hL, eL⟩ := tendsto_mixedDeriv_rescaledLinearization_omega hP hχ hν hc hΨ hG hGC hR
      hG0 hφ hq₀ hq₁
    obtain ⟨hL₂, eL₂⟩ := tendsto_mixedDeriv_linearizedOperator_omega hP hG hψ hpoisson hq₀ hq₁
    have e1 : mixedDerivAtOrigin X.omega = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (f := ∂[0] (∂[1] X.omega))
        (tendsto_mixedDeriv_sub 1 0 eL eL₂ hL hL₂)
    change mixedDerivAtOrigin X.omega =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * mixedDerivAtOrigin G.omega +
        (rescaledStrain c φ - streamStrain ψ) * mixedDerivAtOrigin P.vorticity
    rw [e1, hcE]
    simp only [FrozenProfile.jetRateOmega, hcω]
    ring
  · obtain ⟨hL, eL⟩ := tendsto_mixedDeriv_rescaledLinearization_eta hP hχ hν hc hΨ hG hGC hR hG0
      hφ hq₁
    obtain ⟨hL₂, eL₂⟩ := tendsto_mixedDeriv_linearizedOperator_eta hP hG hψ hpoisson hq₁
    have e1 : mixedDerivAtOrigin X.eta = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (f := ∂[0] (∂[1] X.eta))
        (tendsto_mixedDeriv_sub 1 0 eL eL₂ hL hL₂)
    change mixedDerivAtOrigin X.eta =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * mixedDerivAtOrigin G.eta +
        (rescaledStrain c φ - streamStrain ψ) * mixedDerivAtOrigin P.state.eta
    rw [e1, hcE]
    simp only [FrozenProfile.jetRateTheta, hcω, hux]
    ring
  · obtain ⟨hL, eL⟩ := tendsto_xxDeriv_rescaledLinearization_xi hP hχ hν hc hΨ hG hGC hR hG0
      hφ hq₂
    obtain ⟨hL₂, eL₂⟩ := tendsto_xxDeriv_linearizedOperator_xi hP hG hψ hpoisson hq₂
    have e1 : xxDerivAtOrigin X.xi = _ :=
      Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto (f := ∂[0] (∂[0] X.xi))
        (tendsto_mixedDeriv_sub 0 0 eL eL₂ hL hL₂)
    change xxDerivAtOrigin X.xi =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * xxDerivAtOrigin G.xi +
        (rescaledStrain c φ - streamStrain ψ) * xxDerivAtOrigin P.state.xi
    rw [e1, hP.xxDerivAtOrigin_state_xi, hcE]
    simp only [FrozenProfile.jetRateTheta, hcω, hux]
    ring

end Jets

/-! ### The corrected local and nonlocal parts -/

/-- **The corrected local part** `L - Σₖ d D²ₖW(0) F̄_{χ,k}` of the operator difference on a state
`W`, with `d = u_x(Ψ)(0) - c_ω(ω̄)` the difference of the profile rates (`localDifference`). -/
def correctedLocalDifference (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (W : PerturbationState) :
    PerturbationState :=
  localDifference P c Ψ W -
    ∑ k, ((rescaledStrain c Ψ - strainAtOrigin P.vorticity) * W.originJet k) • nonlinearRange k

/-- **The corrected nonlocal part** `N - Σₖ s D²ₖW̄(0) F̄_{χ,k}` of the operator difference for the
streams `φ` (3D, at the scale `c`) and `ψ` (planar) of a vorticity, with
`s = u_x(φ)(0) - c_ω(ψ)` the difference of the strains (`nonlocalDifference`). -/
def correctedNonlocalDifference (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ)
    (φ ψ : ℝ^2 → ℝ) : PerturbationState :=
  nonlocalDifference P Q c φ ψ -
    ∑ k, ((rescaledStrain c φ - streamStrain ψ) * P.state.originJet k) • nonlinearRange k

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-- **The streams of the finite-rank part** at a time of the horizon of a supported history:
`φ₂ = φ - φ₁` is a rescaled stream of `ω̂₂`, `ψ₂` is its half-plane stream, and `ψ₂` is a jet
stream (`C⁴` up to the boundary, odd in `x₀`, zero on the boundary). -/
theorem IsSupportedHistory.finiteRankStreams (hS : S.IsSupportedHistory P D χ ν ν₂ δ)
    (C : Certificates P D B) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    IsRescaledStream (S.scale t) (S.finiteRankPart P D χ ν t).omega
        (fun y ↦ S.stream t y - S.remainderStream t y) ∧
      IsHalfPlaneStream (S.finiteRankPart P D χ ν t).omega (S.modeStream t) ∧
      IsJetStream (S.modeStream t) := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  set F := S.finiteRankPart P D χ ν t with hFdef
  have hW₂ : S.perturbation P χ ν t - S.remainder t = F := by
    rw [hS.split.eq_sub t ht, sub_sub_cancel]
  have hcoef := hS.split.continuousOn_coefficient_Icc ht
  have hreg : ∀ j, ContDiff ℝ 3 (F.component j) := C.contDiff_duhamelSum_component ht.1 hcoef
  have hL : 0 < 2 * max B.spaceTime.support 0 + 1 := by
    have := le_max_right B.spaceTime.support 0; linarith
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * max B.spaceTime.support 0 + 1 < ‖x‖ → F.omega x = 0 :=
    fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hx hxL
  have hφ : IsRescaledStream (S.scale t) F.omega
      (fun y ↦ S.stream t y - S.remainderStream t y) := by
    rw [← hW₂, PerturbationState.sub_omega]
    exact ((hA.solution.stream t ht').sub (hA.profileStream t ht')).sub
      (hS.split.remainderStream t ht)
  have hψ : IsHalfPlaneStream F.omega (S.modeStream t) := hW₂ ▸ hS.split.modeStream t ht
  have hodd : IsTangentiallyOdd F.omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  exact ⟨hφ, hψ, hψ.isJetStream_of_eq_zero (hreg 0) hodd hL hsupp⟩

/-- **The jet-corrected operator difference on the finite-rank part** of a supported history at a
time of its horizon is, on the open upper half-plane, the sum of the corrected local part (with
the profile stream `Ψ̄`) and the corrected nonlocal part (with the streams `φ₂ = φ - φ₁` and
`ψ₂`), componentwise: the jets of the difference are `d D²Ŵ₂(0) + s D²W̄(0)`
(`jets_rescaledLinearization_sub_linearizedOperator`) and the difference is the local plus the
nonlocal part (`rescaledLinearization_sub_linearizedOperator_eqOn`). It reduces the field
`finiteRank` to one bound for each corrected part. -/
theorem IsSupportedHistory.jetCorrected_eqOn (hS : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (C : Certificates P D B) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (i : Fin 3) :
    EqOn ((jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
          (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
          (S.finiteRankPart P D χ ν t) -
        P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component i)
      ((correctedLocalDifference P (S.scale t) (S.profileStream t)
          (S.finiteRankPart P D χ ν t) +
        correctedNonlocalDifference P (truncatedProfile P χ ν) (S.scale t)
          (fun y ↦ S.stream t y - S.remainderStream t y) (S.modeStream t)).component i)
      upperHalfPlane := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  set F := S.finiteRankPart P D χ ν t with hFdef
  set φ₂ : ℝ^2 → ℝ := fun y ↦ S.stream t y - S.remainderStream t y with hφ₂
  have hcoef := hS.split.continuousOn_coefficient_Icc ht
  have hreg : ∀ j, ContDiff ℝ 3 (F.component j) := C.contDiff_duhamelSum_component ht.1 hcoef
  have hG : IsQuadraticJetState F := C.isQuadraticJetState_duhamelSum ht.1 hcoef
  have hL : 0 < 2 * max B.spaceTime.support 0 + 1 := by
    have := le_max_right B.spaceTime.support 0; linarith
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * max B.spaceTime.support 0 + 1 < ‖x‖ → F.omega x = 0 :=
    fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hx hxL
  obtain ⟨hφ, hψ, hψj⟩ := hS.finiteRankStreams C ht
  have hjet := jets_rescaledLinearization_sub_linearizedOperator hP hA.cutoff hν
    (hA.solution.scale_pos t ht') (hA.profileStream t ht') hG (hreg 0).contDiffOn hL hsupp hφ
    hψj hψ.poisson
  have hdec := rescaledLinearization_sub_linearizedOperator_eqOn hP (truncatedProfile P χ ν)
    (S.scale t) (S.profileStream t) φ₂ F
    (hψ.contDiffOn.mono Boussinesq.upperHalfPlane_subset_closed) i
  intro x hx
  set Y := rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) φ₂ F -
    P.linearizedOperator F (S.modeStream t) with hY
  have hj : Y.originJet = fun k ↦
      (rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity) *
          F.originJet k +
        (rescaledStrain (S.scale t) φ₂ - streamStrain (S.modeStream t)) * P.state.originJet k :=
    funext hjet
  simp only [jetCorrected, correctedLocalDifference, correctedNonlocalDifference,
    PerturbationState.sub_component, PerturbationState.add_component,
    sum_smul_nonlinearRange_component, Pi.sub_apply, Pi.add_apply]
  rw [hj]
  have h := hdec hx
  simp only [PerturbationState.add_component, Pi.add_apply] at h
  rw [h]
  ring

end SplitHistory

/-! ### The bounds of the corrected parts and the field `finiteRank` -/

/-- **The bounds of the corrected local and nonlocal parts of the operator difference on the
finite-rank part**, Part I, Section 6.4.9: with the constant `K` and the thresholds `ν₁`, `γ`
fixed before `ν`, for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every history and every time of the bootstrap
premise, the corrected local part (with the profile stream `Ψ̄`) and the corrected nonlocal part
(with the streams `φ₂ = φ - φ₁` and `ψ₂` of `Ŵ₂`) of the finite-rank part are `K σ`-bounded in every
`Xᵢ`, `σ = δ + ν^{-γ}`. -/
structure FiniteRankDifferenceBounds (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ K ν₁ γ : ℝ) : Prop where
  /-- The corrected local part. -/
  localPart : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
      IsComponentBounded ν i
        ((correctedLocalDifference P (S.scale t) (S.profileStream t)
          (S.finiteRankPart P D χ ν t)).component i)
        (K * (δ + ν ^ (-γ)))
  /-- The corrected nonlocal part. -/
  nonlocalPart : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
      IsComponentBounded ν i
        ((correctedNonlocalDifference P (truncatedProfile P χ ν) (S.scale t)
          (fun y ↦ S.stream t y - S.remainderStream t y) (S.modeStream t)).component i)
        (K * (δ + ν ^ (-γ)))

/-- The weights of the components of `E_{4,m}` are nonnegative. -/
private theorem componentWeights_nonneg (ν : ℝ) (i : Fin 3) (x : ℝ^2) :
    0 ≤ componentDecayWeight ν i x ∧ 0 ≤ componentGrowWeight ν i x := by
  have hg : ∀ j, 0 ≤ growWeight j x := fun j ↦
    (decayWeight_nonneg j x).trans (decayWeight_le_growWeight j x)
  fin_cases i
  · exact ⟨decayWeight_nonneg 0 x, hg 0⟩
  · exact ⟨decayWeight_nonneg 1 x, hg 1⟩
  · simp only [componentDecayWeight, componentGrowWeight, Fin.reduceFinMk, Matrix.cons_val,
      modifiedDecayWeight, modifiedGrowWeight]
    split_ifs
    · exact ⟨decayWeight_nonneg 2 x, hg 2⟩
    · exact ⟨mul_nonneg (by norm_num [decayCoeff]) (Real.rpow_nonneg (norm_nonneg _) _),
        mul_nonneg (by norm_num [growCoeff]) (Real.rpow_nonneg (norm_nonneg _) _)⟩

/-- **The field `finiteRank` from the bounds of the corrected parts**: if the corrected local and
nonlocal parts of the finite-rank part are `K σ`-bounded for `ν ≥ ν₁ ≥ 1`, then the jet-corrected
operator difference on `Ŵ₂` is `2 K σ`-bounded in every `Xᵢ` (`IsSupportedHistory.jetCorrected_eqOn`
and the triangle inequality in `Xᵢ`): the field `finiteRank` of `InnerComparisons` with the
constant `2 K` and the threshold `ν₁`. `exists_finiteRankComparison` applies it to the bounds
of the two parts. -/
theorem FiniteRankDifferenceBounds.finiteRank {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {χ : ℝ → ℝ} {ν₂ K ν₁ γ : ℝ} (H : FiniteRankDifferenceBounds P D B χ ν₂ K ν₁ γ)
    (hP : P.Spec) (C : Certificates P D B) (hK : 0 ≤ K) (hν₁ : 1 ≤ ν₁) :
    ∃ K' ν₁', 0 ≤ K' ∧ 1 ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
              (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
              (S.finiteRankPart P D χ ν t) -
            P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component i)
          (K' * (δ + ν ^ (-γ))) := by
  refine ⟨2 * K, ν₁, by positivity, hν₁, fun ν hν δ hδ S t hSt i ↦ ?_⟩
  have hν0 : 0 < ν := zero_lt_one.trans_le (hν₁.trans hν)
  have heq := hSt.history.toIsSupportedHistory.jetCorrected_eqOn hP C hν0 hSt.mem i
  obtain ⟨hLd, hLg, hLh⟩ := H.localPart ν hν δ hδ S t hSt i
  obtain ⟨hNd, hNg, hNh⟩ := H.nonlocalPart ν hν δ hδ S t hSt i
  set f := (correctedLocalDifference P (S.scale t) (S.profileStream t)
    (S.finiteRankPart P D χ ν t)).component i
  set g := (correctedNonlocalDifference P (truncatedProfile P χ ν) (S.scale t)
    (fun y ↦ S.stream t y - S.remainderStream t y) (S.modeStream t)).component i
  have hq : ∀ x ∈ quadrant, x ∈ upperHalfPlane := fun x hx ↦ hx.2
  have hfg : ∀ x ∈ quadrant, (correctedLocalDifference P (S.scale t) (S.profileStream t)
      (S.finiteRankPart P D χ ν t) + correctedNonlocalDifference P (truncatedProfile P χ ν)
        (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) (S.modeStream t)).component i x =
      f x + g x := fun x _ ↦ by simp only [f, g, PerturbationState.add_component, Pi.add_apply]
  have two : 2 * K * (δ + ν ^ (-γ)) = K * (δ + ν ^ (-γ)) + K * (δ + ν ^ (-γ)) := by ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz hxz ↦ ?_⟩
  · rw [heq (hq x hx), hfg x hx, two]
    have hw := (componentWeights_nonneg ν i x).1
    calc |f x + g x| * componentDecayWeight ν i x ≤
          |f x| * componentDecayWeight ν i x + |g x| * componentDecayWeight ν i x := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
      _ ≤ _ := add_le_add (hLd x hx) (hNd x hx)
  · rw [heq (hq x hx), hfg x hx, two]
    have hw := (componentWeights_nonneg ν i x).2
    calc |f x + g x| * componentGrowWeight ν i x ≤
          |f x| * componentGrowWeight ν i x + |g x| * componentGrowWeight ν i x := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
      _ ≤ _ := add_le_add (hLg x hx) (hNg x hx)
  · rw [heq (hq x hx), heq (hq z hz), hfg x hx, hfg z hz, two]
    have hw := holderGap_nonneg i (x - z)
    calc |(f x + g x) * holderWeight i x - (f z + g z) * holderWeight i z| * holderGap i (x - z)
        = |(f x * holderWeight i x - f z * holderWeight i z) +
            (g x * holderWeight i x - g z * holderWeight i z)| * holderGap i (x - z) := by
          ring_nf
      _ ≤ |f x * holderWeight i x - f z * holderWeight i z| * holderGap i (x - z) +
          |g x * holderWeight i x - g z * holderWeight i z| * holderGap i (x - z) := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
      _ ≤ _ := add_le_add (hLh x hx z hz hxz) (hNh x hx z hz hxz)

end Euler.BoundaryBlowup
