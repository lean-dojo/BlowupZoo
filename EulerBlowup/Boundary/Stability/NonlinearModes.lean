/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import EulerBlowup.Boundary.Stability.HistoryRegularity

/-!
# The nonlinear modes of 3D Euler against those of 2D Boussinesq

## Motivation

The Boussinesq bootstrap keeps the coefficients of the three nonlinear modes below `γ_k E_*`
(Part I (5.83)). The Euler split has its own coefficients `a^E_nl,k`. How far are they from the
Boussinesq functionals of the same perturbation, so that the Boussinesq bound passes to them
(Part I (6.91))? (step 4 of the Euler outline; questions `bb-steps` and `bb-euler`)

## The idea

The coefficients `a^E_nl,k = c_ω D²ₖW(0) + D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0)` of the nonlinear modes of
the Euler split (Part I (6.89), (6.91)) and the Boussinesq functionals
`a_nl,k(W) = c_ω,2D(ω) D²ₖW(0) + D²ₖF̄_2D(0)` of the same perturbation differ by

`(u_x(φ)(0) - c_ω,2D(ω)) D²ₖW(0) + (D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0) - D²ₖF̄_2D(0))`,

an identity of numbers (`SplitHistory.nonlinearCoefficient_sub_nonlinearFunctional`). The first
term is bounded here: the 3D strain of the perturbation is within `C δ` of its 2D strain
(`exists_abs_rescaledStrain_perturbation_le`, with the weighted bound of `ω̂₂` from the budgets
of the modes) and the jets `D²ₖW(0)` are scalar components of `E_{4,m}`. The second term, the jet
difference of the residuals and of the operators on `Ŵ₂` (Part I, Section 6.4.5 after (6.87),
and Section 6.4.9), is bounded by `ResidualJetEstimate`: from the jet identity
`ResidualJetIdentity` and the bundle there are `C₃` and an enlarged threshold `ν_J ≥ ν₁` for
which it holds (`residualJetEstimate_of_identity`).

## Main results

* `SplitHistory.residualJet` (definition): `D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0)` for the Euler split.
* `SplitHistory.nonlinearCoefficient_sub_nonlinearFunctional`: the identity (all split
  histories, profiles, cutoffs, `ν` and times).
* `SplitHistory.IsBootstrapHistory.abs_originJet_perturbation_le`: `|D²ₖW(0)| ≤ 10 E` at a time
  of the horizon with `E_{4,m}(t) ≤ E` (all bootstrap histories, profiles with `P.Spec`).
* `ResidualJetEstimate` (definition): the statement that the jet difference is at most
  `C₃ (δ + ν^{-γ})` under the bootstrap assumption. It is a predicate; it is proved in
  `ResidualJets.lean`.
* `exists_modesEstimate`: the comparison of the nonlinear modes behind (6.91) for 3D Euler.
  There are `C_M ≥ 0` and `ν₁' ≥ ν₁` with `|a^E_nl,k - a_nl,k(W)| ≤ C_M (δ + ν^{-γ})` under the
  bootstrap assumption with (6.91) on `[0, t)` (all profiles with `P.Spec`, all data and
  budgets with the bundle, all budgets `bV` with `ModeVorticityCertificates D bV`, all
  constants with `ResidualJetEstimate`).

## Relations

The strain comparison `exists_abs_rescaledStrain_perturbation_le` and the class bound
`perturbationClassBound` are in `Rate.lean`; the weighted bound of `ω̂₂` is
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`). The coefficients
`nonlinearCoefficient` and the operators `rescaledLinearization`, `rescaledResidual` are defined
in `Linearization.lean`, and the functionals `FrozenProfile.nonlinearFunctional` in
`BoussinesqBlowup/Boundary/Interfaces/FiniteRank.lean`.

`residualJetEstimate_of_identity` (`ResidualJets.lean`) proves `ResidualJetEstimate` from
`ResidualJetIdentity`, which `residualJetIdentity_of_certificates` (`JetIdentity.lean`) proves.
`FiniteRankBounds.lean` and `NonlinearStability.lean` use `exists_modesEstimate` to keep the
Euler coefficients below `γ_k E_*`. `ForcingComparison.lean` uses the identity.

## What stays open

`ResidualJetEstimate` is a hypothesis of `exists_modesEstimate`; it is proved in
`ResidualJets.lean`, not here. `ModeVorticityCertificates D bV` (the field `modeVorticity` of
`CylinderCertificates`), `P.Spec` and the bundle are hypotheses. The constants `C_M` and `ν₁'`
are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.5, (6.89)-(6.91),
  Section 6.4.9.
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ)

/-- The jets `D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0)` at the origin, `D² = (∂_xy, ∂_xy, ∂_xx)`, of the 3D
residual `F̄` of the truncated profile and of the difference of the 3D linearization `𝓛` and the
Boussinesq linearization `𝓛_2D` on `Ŵ₂ = W - W₁`: the part of the coefficients (6.89) of the
nonlinear modes beyond the strain term. -/
def residualJet (k : Fin 3) (t : ℝ) : ℝ :=
  (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) +
    (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
        (fun x ↦ S.stream t x - S.remainderStream t x) (S.perturbation P χ ν t - S.remainder t) -
      P.linearizedOperator (S.perturbation P χ ν t - S.remainder t) (S.modeStream t))).originJet k

/-- **The nonlinear modes of 3D Euler and of 2D Boussinesq**: `a^E_nl,k - a_nl,k(W)` is the 3D
correction of the strain times the jet `D²ₖW(0)` plus the jet difference of the residuals and
of the operators on `Ŵ₂`. -/
theorem nonlinearCoefficient_sub_nonlinearFunctional (k : Fin 3) (t : ℝ) :
    S.nonlinearCoefficient P χ ν k t - P.nonlinearFunctional (S.perturbation P χ ν t) k =
      (rescaledStrain (S.scale t) (S.stream t) - strainAtOrigin (S.perturbation P χ ν t).omega) *
          (S.perturbation P χ ν t).originJet k +
        (S.residualJet P χ ν k t - P.residual.originJet k) := by
  have hB : P.nonlinearFunctional (S.perturbation P χ ν t) k =
      strainAtOrigin (S.perturbation P χ ν t).omega * (S.perturbation P χ ν t).originJet k +
        P.residual.originJet k := by
    fin_cases k <;> rfl
  rw [hB]
  simp only [SplitHistory.nonlinearCoefficient, Euler.BoundaryBlowup.nonlinearCoefficient,
    residualJet]
  ring

variable {S P χ ν} {D : FiniteRankData}

/-- **The jets of the perturbation are components of `E_{4,m}`**: on the horizon of a bootstrap
history with `E_{4,m}(t) ≤ E`, `|D²ₖW(t)(0)| ≤ 10 E`: `ω_xy(0)` and `η_xy(0)` are the scalar
components with the scales `μ₈ = 9/2`, `μ₇ = 19/2`, and `ξ_xx(0) = η_xy(0)`. -/
theorem IsBootstrapHistory.abs_originJet_perturbation_le {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : S.energy P χ ν t ≤ ENNReal.ofReal E) (k : Fin 3) :
    |(S.perturbation P χ ν t).originJet k| ≤ 10 * E := by
  obtain ⟨_, k', _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hk := hA.order
  have hθ : ContDiff ℝ 2 fun y ↦ S.sol.temperature y t :=
    ((hA.slices t ht').2.1).of_le (by exact_mod_cast (show 2 ≤ k' + 1 by omega))
  have h4 := abs_scalarFunctional_le_of_modifiedEnergy₄ hE0 hE 4
  have h5 := abs_scalarFunctional_le_of_modifiedEnergy₄ hE0 hE 5
  simp only [scalarFunctional, Matrix.cons_val, scalarScale] at h4 h5
  norm_num at h4 h5
  fin_cases k
  · change |mixedDerivAtOrigin (S.perturbation P χ ν t).omega| ≤ 10 * E
    linarith
  · change |mixedDerivAtOrigin (S.perturbation P χ ν t).eta| ≤ 10 * E
    linarith
  · change |xxDerivAtOrigin (S.perturbation P χ ν t).xi| ≤ 10 * E
    rw [S.xxDerivAtOrigin_perturbation_xi hP hA.cutoff hθ]
    linarith

end SplitHistory

/-- **The residual jets**, the estimate behind the comparison of the nonlinear modes: for every
`ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and bootstrap history, under the bootstrap assumption `E_{4,m} < E_*` on
`[0, t]` and (6.91) on `[0, t)`, the jets at the origin of the 3D residual of the truncated
profile and of `(𝓛 - 𝓛_2D) Ŵ₂` are within `C₃ (δ + ν^{-γ})` of the jets of the Boussinesq residual,
`|D²ₖ(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)(0) - D²ₖF̄_2D(0)| ≤ C₃ (δ + ν^{-γ})`, Part I, Section 6.4.5 after
(6.87) (the residual, `c₁ = δc̄_ω ω̄_xy(0) + 4 C_l θ̄_xx(0)`, `c₂ = c₃ = δc̄_ω θ̄_xxy(0)`; the
term `4 C_l θ̄_xx(0)` is at most `4 |θ̄_xx(0)| δ` since `C_l (1 + S) < δ`) and Section 6.4.9 (the
operators on `Ŵ₂`; Part I bounds the jet-corrected differences `J - D²J(0) f_χ`, which do not
bound the removed coefficient `D²J(0)`, so the jets need a direct computation). The jets are
`originLimit`s from the open upper half-plane; the identity `ResidualJetIdentity`
(`residualJetIdentity_of_certificates`) computes them from the third derivatives of the rescaled
streams at the wall, and the estimate follows from it, with some `C₃` and an enlarged threshold,
by `residualJetEstimate_of_identity`. -/
def ResidualJetEstimate (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν₂ C₃ ν₁ γ : ℝ) :
    Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
      ∀ k, |S.residualJet P χ ν k t - P.residual.originJet k| ≤ C₃ * (δ + ν ^ (-γ))

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The nonlinear modes of 3D Euler against those of 2D Boussinesq**, the comparison behind
(6.91): from `P.Spec`, the bundle, the vorticity budgets of the modes and the residual-jet
estimate, there are `C_M ≥ 0` and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every
bootstrap history and every time of the horizon under the bootstrap assumption with (6.91) on
`[0, t)`, `|a^E_nl,k(t) - a_nl,k(W(t))| ≤ C_M (δ + ν^{-γ})`. With it the bound of the Boussinesq
functionals passes to the coefficients of the Euler split. Proof: the identity
`nonlinearCoefficient_sub_nonlinearFunctional`; the strain term is at most `2 C_F M δ · 10 E_*`
(the weighted bound of `ω̂₂` holds under (6.91) on `[0, t)`), the jet difference at most
`C₃ (δ + ν^{-γ})`. -/
theorem exists_modesEstimate (hP : P.Spec) (C : Certificates P D B) {bV : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D bV) {χ : ℝ → ℝ} {ν₂ C₃ ν₁ γ : ℝ} (hν₁ : 1 ≤ ν₁)
    (hR : ResidualJetEstimate P D χ ν₂ C₃ ν₁ γ) :
    ∃ CM ν₁', 0 ≤ CM ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
        ∀ k, |S.nonlinearCoefficient P χ ν k t -
            P.nonlinearFunctional (S.perturbation P χ ν t) k| ≤ CM * (δ + ν ^ (-γ)) := by
  -- the weighted bound of the vorticity of `Ŵ₂`, Part I (6.92), with the constant `C_V`
  obtain ⟨CV, νV, hνV, hFV⟩ := finiteRankVorticityBound_of_certificates (χ := χ) (ν₂ := ν₂)
    hP C hV hν₁
  -- the 3D strain of a perturbation in the weighted class is close to its 2D strain
  obtain ⟨νF, CF, hνF, hCF, hPS⟩ := exists_abs_rescaledStrain_perturbation_le (D := D) hP
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  set CM := 2 * CF * M * (10 * E) + |C₃| with hCM
  have hCM0 : 0 ≤ CM := by positivity
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  set ν₁' := max νV (4 / νF) with hν₁'
  have hνV₁' : νV ≤ ν₁' := le_max_left _ _
  have hνVpos : 0 < νV := hν₁pos.trans_le hνV
  refine ⟨CM, ν₁', hCM0, hνV.trans hνV₁', fun ν hν δ hδ S hS t ht hrun hmode k ↦ ?_⟩
  have hνV' : νV ≤ ν := hνV₁'.trans hν
  have hν1 : 1 ≤ ν := (hν₁.trans hνV).trans hνV'
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hδV : δ ≤ νV⁻¹ := hδ.trans (inv_anti₀ hνVpos hνV₁')
  have hδν₁ : δ ≤ ν₁⁻¹ := hδV.trans (inv_anti₀ hν₁pos hνV)
  have hδF : δ ≤ νF / 4 := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rwa [inv_div] at h
  have hδ0 : 0 ≤ δ := hS.delta_pos.le
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal E :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  -- at time `t`: the strain difference is `O(δ)`, the jet of `W` is at most `10 E_*`, and the
  -- jet difference of the residuals and of the operators is at most `C₃ (δ + ν^{-γ})`
  obtain ⟨hV₁, hV₂⟩ := hFV ν hνV' δ hδV S hS.toIsSupportedHistory t ht hrun hmode
  have hstr := hPS hS.toIsSupportedHistory hν1 hδF ht hEt hV₁ hV₂
  have hjet := hS.abs_originJet_perturbation_le hP ht hE0 hEt k
  have hres := hR ν (hνV.trans hνV') δ hδν₁ S hS t ht hrun hmode k
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  -- the difference of the modes is the strain term plus the jet difference
  rw [S.nonlinearCoefficient_sub_nonlinearFunctional P χ ν k t]
  have hprod : |(rescaledStrain (S.scale t) (S.stream t) -
        strainAtOrigin (S.perturbation P χ ν t).omega) * (S.perturbation P χ ν t).originJet k| ≤
      2 * CF * M * δ * (10 * E) := by
    rw [abs_mul]
    exact mul_le_mul hstr hjet (abs_nonneg _) (by positivity)
  have hC₃ : C₃ * (δ + ν ^ (-γ)) ≤ |C₃| * (δ + ν ^ (-γ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  calc |(rescaledStrain (S.scale t) (S.stream t) -
          strainAtOrigin (S.perturbation P χ ν t).omega) * (S.perturbation P χ ν t).originJet k +
        (S.residualJet P χ ν k t - P.residual.originJet k)|
      ≤ 2 * CF * M * δ * (10 * E) + |C₃| * (δ + ν ^ (-γ)) :=
        (abs_add_le _ _).trans (add_le_add hprod (hres.trans hC₃))
    _ ≤ CM * (δ + ν ^ (-γ)) := by
        have h1 : 0 ≤ 2 * CF * M * (10 * E) * ν ^ (-γ) := by positivity
        rw [hCM]
        nlinarith

end Euler.BoundaryBlowup
