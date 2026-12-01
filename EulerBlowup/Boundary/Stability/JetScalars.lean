/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ScalarComponents
public import EulerBlowup.Boundary.Stability.RemainderJets
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import BoussinesqBlowup.Boundary.Stability.ScalarComponents

/-!
# The jet scalars of the Euler inner estimate

## Motivation

Two of the six scalars of the energy are second-order jets of the perturbation at the wall
point. They solve ordinary differential equations. How do these equations for 3D Euler differ
from the Boussinesq ones, and are the extra terms small? (step 4 of the Euler outline, the
scalar components of the inner estimate; questions `bb-steps` and `bb-euler`)

## The idea

The last two scalars of `E_{4,m}` (Part I (5.80)) are the jets `s₄ = θ_xyx(0) = η_xy(0)` and
`s₅ = ω_xy(0)` of the perturbation `W`. They are the jets of the solution at the wall point minus
those of the profile, so along a bootstrap history they are differentiable at the times of
`(0, T₀)` with the jet equations of the solution:

```text
θ_xyx(0)' = (c_θ - 3 c_l - s) θ_xyx(0) - 2 ω_x(0) θ_xx(0),
ω_xy(0)'  = (c_ω - 2 c_l) ω_xy(0) + θ_xyx(0) + 4 C_l θ_xx(0) - ω_x(0)²,
```

with the total strain `s = u_x(0)`. With the normalization `c_ω = c_l/2 + s`, `c_θ = c_l + 2 c_ω`,
`c_l = c̄_l`, the traces `ω_x(0) = ω̄_x(0)`, `θ_xx(0) = θ̄_xx(0)` and the residual jets
`∂_xy F̄₁(0)`, `∂_xy F̄₂(0)` of the numerical profile, the forcing with the Boussinesq damping is
the Boussinesq forcing of the jet ODEs (5.79) plus

```text
ε (θ̄_xyx(0) + s₄)   and   ε (ω̄_xy(0) + s₅) + 4 C_l θ̄_xx(0),    ε = c_ω - c̄_ω - c_ω(ω),
```

where `ε` is the rate defect of `RateEstimate`. The residual of the profile is not assumed to
vanish: its jets are the constant terms of the Boussinesq forcings, which the budgets `b₄`, `b₅`
carry. The rate estimate and `C_l(t) < δ` (Assumption 1') make the extra terms at most
`K (δ + ν^{-γ})`.

## Main results

* `SplitHistory.etaJetTendency`, `SplitHistory.omegaJetTendency` (definitions): the right sides
  of the two jet equations.
* `SplitHistory.IsSupportedHistory.scalarValue_jets`: `s₄ = θ_xyx(t, 0) - θ̄_xyx(0)` and
  `s₅ = ω_xy(t, 0) - ω̄_xy(0)` on `[0, T₀]` (all supported histories).
* `SplitHistory.IsBootstrapHistory.hasDerivAt_scalarValue_four`,
  `SplitHistory.IsSupportedHistory.hasDerivAt_scalarValue_five`: the jet equations of the two
  scalars at the times of `(0, T₀)` (all bootstrap histories, all supported histories).
* `SplitHistory.IsSupportedHistory.etaJetTendency_add_eq`,
  `SplitHistory.IsSupportedHistory.omegaJetTendency_add_eq`: the forcing with the Boussinesq
  damping is the Boussinesq forcing plus the rate defect terms (identities on `[0, T₀]`).
* `exists_isScalarBound_jets`: the bounds of `IsScalarBound` for `s₄` and `s₅` with the error
  `K (δ + ν^{-γ})`, for `0 < γ ≤ 1/3` (all profiles with `P.Spec`, all data and budgets with the
  bundle and the vorticity budgets of the modes, all bootstrap histories at the times of the
  bootstrap premise; `K` and `ν₁` are chosen before `ν`, `δ`, the history and the time).

## Relations

The scalars `SplitHistory.scalarValue` and the bound `SplitHistory.IsScalarBound` are in
`ScalarComponents.lean`; the time derivatives of the jets of the solution and the traces at the
origin are in `RemainderJets.lean`; the rate estimate is `exists_rateEstimate` (`Rate.lean`)
with `finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`); the Boussinesq
jet equations are in `BoussinesqBlowup/Boundary/Stability/ScalarComponents.lean`.
`StrainScalars.lean` uses the two jet equations for the evolution of the six scalars, and
`ScalarBounds.lean` uses `exists_isScalarBound_jets` for the scalar bounds of the inner
estimate.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis of
`exists_isScalarBound_jets`, with `P.Spec` and the bundle. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.79), (5.80), (6.69), (6.111) and
  Appendix D.1.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory)

/-- The right side `(c_θ - 3 c_l - s) θ_xyx(0) - 2 ω_x(0) θ_xx(0)` of the equation of the jet
`θ_xyx(0)` of the solution at the wall point, with the total strain `s = u_x(0)`. -/
def etaJetTendency (t : ℝ) : ℝ :=
  (S.cθ t - 3 * S.cl t - rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)) *
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
    2 * (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 *
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0

/-- The right side `(c_ω - 2 c_l) ω_xy(0) + θ_xyx(0) + 4 C_l θ_xx(0) - ω_x(0)²` of the equation of
the jet `ω_xy(0)` of the solution at the wall point. -/
def omegaJetTendency (t : ℝ) : ℝ :=
  (S.cω t - 2 * S.cl t) * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 +
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 +
      4 * S.scale t * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0 -
    (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 ^ 2

variable {S} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-- **The jet scalars through the solution**: on `[0, T₀]`, `s₄ = θ_xyx(t, 0) - θ̄_xyx(0)` and
`s₅ = ω_xy(t, 0) - ω̄_xy(0)`. -/
theorem IsSupportedHistory.scalarValue_jets (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.scalarValue P χ ν 4 t =
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
          mixedDerivAtOrigin P.state.eta ∧
      S.scalarValue P χ ν 5 t =
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 -
          mixedDerivAtOrigin P.vorticity := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  have htL := Icc_subset_lifeSpan hT ht
  have hk := hA.order
  have hω : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t :=
    ((hA.slices t htL).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t :=
    ((hA.slices t htL).2.1).of_le (by exact_mod_cast (by omega))
  obtain ⟨e0, e1, -⟩ := originJet_perturbation_eq (S := S) hP hA.cutoff hν hω hθ
  refine ⟨?_, ?_⟩
  · simpa [scalarValue, scalarFunctional, PerturbationState.originJet] using e1
  · simpa [scalarValue, scalarFunctional, PerturbationState.originJet] using e0

/-- **The equation of `s₄ = θ_xyx(0)`** along a bootstrap history, at the times of `(0, T₀)`. -/
theorem IsBootstrapHistory.hasDerivAt_scalarValue_four (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) :
    HasDerivAt (S.scalarValue P χ ν 4) (S.etaJetTendency t) t := by
  refine ((h.hasDerivAt_temperatureXYX hν ht).sub_const
    (mixedDerivAtOrigin P.state.eta)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  exact (h.toIsSupportedHistory.scalarValue_jets hP hν (Ioo_subset_Icc_self hτ)).1

/-- **The equation of `s₅ = ω_xy(0)`** along a supported history, at the times of `(0, T₀)`. -/
theorem IsSupportedHistory.hasDerivAt_scalarValue_five (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) :
    HasDerivAt (S.scalarValue P χ ν 5) (S.omegaJetTendency t) t := by
  refine ((h.hasDerivAt_vorticityXY ht).sub_const
    (mixedDerivAtOrigin P.vorticity)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  exact (h.scalarValue_jets hP hν (Ioo_subset_Icc_self hτ)).2

/-- The rates and traces at a time of the horizon: `c_l = c̄_l`, `c_ω = c̄_l/2 + s`,
`c_θ = c̄_l + 2 c_ω`, `ω_x(0) = ω̄_x(0)` and `θ_xx(0) = θ̄_xx(0)`. -/
private theorem IsSupportedHistory.rates_traces (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.cl t = P.spatialRate ∧
      S.cω t = P.spatialRate / 2 +
        rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t) ∧
      S.cθ t = P.spatialRate + 2 * S.cω t ∧
      (∂[(0 : Fin 2)] fun y ↦ S.sol.vorticity y t) 0 = xDerivAtOrigin P.vorticity ∧
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t)) 0 =
        xxDerivAtOrigin P.temperature := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have htL := Icc_subset_lifeSpan hT ht
  have hcl := h.cl_eq ht
  obtain ⟨-, -, hcω, hcθ⟩ := hA.solution.normalization t htL
  obtain ⟨hx, hxx⟩ := h.traces_eq hP hν ht
  refine ⟨hcl, ?_, ?_, hx, hxx⟩
  · rw [hcω, hcl]
    rfl
  · rw [hcθ, hcl]

/-- **The forcing of `s₄` with the Boussinesq damping**: on `[0, T₀]`,
`G₄ + d₄ s₄ = (s₂ θ̄_xyx(0) + a_nl,2(W)) + ε (θ̄_xyx(0) + s₄)` with the rate defect
`ε = c_ω - c̄_ω - c_ω(ω)` and `a_nl,2(W) = s₂ s₄ + ∂_xy F̄₂(0)`. -/
theorem IsSupportedHistory.etaJetTendency_add_eq (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (hν : 0 < ν) (lbar : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.etaJetTendency t + P.scalarDamping lbar 4 * S.scalarValue P χ ν 4 t =
      (S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.state.eta +
          P.nonlinearFunctional (S.perturbation P χ ν t) 1) +
        (S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega) *
          (mixedDerivAtOrigin P.state.eta + S.scalarValue P χ ν 4 t) := by
  obtain ⟨hcl, hcω, hcθ, hx, hxx⟩ := h.rates_traces hP hν ht
  have hs4 := (h.scalarValue_jets hP hν ht).1
  have hF := originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_eta
  have hnl : P.nonlinearFunctional (S.perturbation P χ ν t) 1 =
      S.scalarValue P χ ν 2 t * S.scalarValue P χ ν 4 t + mixedDerivAtOrigin P.residual.eta :=
    rfl
  have h2 : S.scalarValue P χ ν 2 t = strainAtOrigin (S.perturbation P χ ν t).omega := rfl
  have hvr : P.vorticityRate = P.spatialRate / 2 + originLimit (P.velocityDeriv 0 0) := rfl
  rw [hnl, h2]
  simp only [etaJetTendency, FrozenProfile.scalarDamping, Matrix.cons_val]
  rw [hcθ, hcl, hx, hxx, show mixedDerivAtOrigin P.residual.eta = originLimit
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.residual.eta)) from rfl, hF, hvr]
  linear_combination (mixedDerivAtOrigin P.state.eta + S.scalarValue P χ ν 4 t) * hcω -
    (2 * S.cω t - 2 * P.spatialRate -
      rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)) * hs4

/-- **The forcing of `s₅` with the Boussinesq damping**: on `[0, T₀]`,
`G₅ + d₅ s₅ = (s₄ + s₂ ω̄_xy(0) + a_nl,1(W)) + ε (ω̄_xy(0) + s₅) + 4 C_l θ̄_xx(0)` with the rate
defect `ε = c_ω - c̄_ω - c_ω(ω)` and `a_nl,1(W) = s₂ s₅ + ∂_xy F̄₁(0)`. -/
theorem IsSupportedHistory.omegaJetTendency_add_eq (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (hν : 0 < ν) (lbar : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.omegaJetTendency t + P.scalarDamping lbar 5 * S.scalarValue P χ ν 5 t =
      (S.scalarValue P χ ν 4 t + S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.vorticity +
          P.nonlinearFunctional (S.perturbation P χ ν t) 0) +
        (S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega) *
          (mixedDerivAtOrigin P.vorticity + S.scalarValue P χ ν 5 t) +
        4 * S.scale t * xxDerivAtOrigin P.temperature := by
  obtain ⟨hcl, -, -, hx, hxx⟩ := h.rates_traces hP hν ht
  obtain ⟨hs4, hs5⟩ := h.scalarValue_jets hP hν ht
  have hF := originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_omega
  have hnl : P.nonlinearFunctional (S.perturbation P χ ν t) 0 =
      S.scalarValue P χ ν 2 t * S.scalarValue P χ ν 5 t + mixedDerivAtOrigin P.residual.omega :=
    rfl
  have h2 : S.scalarValue P χ ν 2 t = strainAtOrigin (S.perturbation P χ ν t).omega := rfl
  rw [hnl, h2]
  simp only [omegaJetTendency, FrozenProfile.scalarDamping, Matrix.cons_val]
  rw [hcl, hx, hxx, show mixedDerivAtOrigin P.residual.omega = originLimit
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.residual.omega)) from rfl, hF]
  linear_combination -(S.cω t - 2 * P.spatialRate) * hs5 - hs4

end SplitHistory

/-! ### The bounds of the jet scalars -/

/-- **The bounds of the jet scalars** `s₄ = θ_xyx(0)` and `s₅ = ω_xy(0)`: from `P.Spec`, the
certificate bundle and the vorticity budgets of the modes, for `0 < γ ≤ 1/3` there are `K ≥ 0` and
`ν₁ ≥ 1` such that along every bootstrap history with `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, at every time of
`[0, T₀]` at which the bootstrap premise holds, the right sides `G₄`, `G₅` of the jet equations
satisfy the bounds of `IsScalarBound`, `|G_k + d_k s_k| / μ_k ≤ b_k + K (δ + ν^{-γ})` for
`k = 4, 5`. The Boussinesq forcings are within the budgets `b₄`, `b₅` by the scalar part of
`E_{4,m} ≤ E_*`; the rate defect is the rate estimate, and `C_l(t) < δ` by Assumption 1'. These
are two of the six scalar bounds of the inner estimate (`ScalarBounds.lean`). -/
theorem exists_isScalarBound_jets {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b)
    (χ : ℝ → ℝ) (ν₂ : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t →
        1 / (scalarScale 4 : ℝ) * |S.etaJetTendency t +
            P.scalarDamping B.strainDamping 4 * S.scalarValue P χ ν 4 t| ≤
          P.scalarBudget B.scalar 4 + K * (δ + ν ^ (-γ)) ∧
        1 / (scalarScale 5 : ℝ) * |S.omegaJetTendency t +
            P.scalarDamping B.strainDamping 5 * S.scalarValue P χ ν 5 t| ≤
          P.scalarBudget B.scalar 5 + K * (δ + ν ^ (-γ)) := by
  obtain ⟨CV, ν₁', hν₁', hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := 1) le_rfl
  obtain ⟨C₂, ν₁, hν₁, hR⟩ := exists_rateEstimate hP hν₁' hγ hγ3 hFV
  have hE0 := energyThreshold_pos
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  set C₂' := max C₂ 0
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hμ4 : (0 : ℝ) < scalarScale 4 := by norm_num [scalarScale]
  have hμ5 : (0 : ℝ) < scalarScale 5 := by norm_num [scalarScale]
  set K₄ := (|mixedDerivAtOrigin P.state.eta| + scalarScale 4 * E) * C₂' / scalarScale 4
  set K₅ := ((|mixedDerivAtOrigin P.vorticity| + scalarScale 5 * E) * C₂' +
    4 * |xxDerivAtOrigin P.temperature|) / scalarScale 5
  have hK₄ : 0 ≤ K₄ := by positivity
  have hK₅ : 0 ≤ K₅ := by positivity
  refine ⟨K₄ + K₅, ν₁, add_nonneg hK₄ hK₅, (le_refl 1).trans (hν₁'.trans hν₁),
    fun ν hν δ hδ S hS t ht hp ↦ ?_⟩
  have hν1 : 1 ≤ ν := (hν₁'.trans hν₁).trans hν
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hδ0 := hS.delta_pos
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  set e := δ + ν ^ (-γ) with he
  have he0 : 0 ≤ e := by positivity
  -- the common facts at a time of the premise
  have key : ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t →
      (∀ k, |S.scalarValue P χ ν k t| ≤ scalarScale k * E) ∧
        scalarEnergy (S.remainder t) (S.perturbation P χ ν t) ≤ ENNReal.ofReal E ∧
        |S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega| ≤ C₂' * e ∧
        S.scale t ≤ δ := by
    intro t ht hp
    have hEt : S.energy P χ ν t ≤ ENNReal.ofReal E :=
      (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans
        hp.1.le
    have hsc : scalarEnergy (S.remainder t) (S.perturbation P χ ν t) ≤ ENNReal.ofReal E :=
      (le_max_right _ _ |>.trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hEt
    have hmode : ∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k :=
      fun s hs k ↦ (hp.2 s hs k).trans_le (by
        have h := mul_le_mul_of_nonneg_right (C.scalar.nonlinearMode_le k) hE0.le
        simpa [nonlinearModeBound] using h)
    have hrate := hR ν hν δ hδ S hS t ht hp.1 hmode
    obtain ⟨_, _, _, _, _, T, hA, hT⟩ := hS.admissible
    have hc := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
    have hsupp := hS.support t ht
    have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
    refine ⟨fun k ↦ abs_scalarFunctional_le_of_modifiedEnergy₄ hE0.le hEt k, hsc,
      hrate.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he0), ?_⟩
    have : S.scale t * (1 + S.support t) < δ := hsupp.trans_le (min_le_left _ _)
    nlinarith
  refine ⟨?_, ?_⟩
  · obtain ⟨hs, hsc, hε, -⟩ := key t ht hp
    have hB := P.abs_scalarForcing_four_le B.scalar hsc
    have hid := hS.toIsSupportedHistory.etaJetTendency_add_eq hP hν0 B.strainDamping ht
    have hθs : |mixedDerivAtOrigin P.state.eta + S.scalarValue P χ ν 4 t| ≤
        |mixedDerivAtOrigin P.state.eta| + scalarScale 4 * E :=
      (abs_add_le _ _).trans (add_le_add le_rfl (hs 4))
    rw [hid]
    have hB' : 1 / (scalarScale 4 : ℝ) * |S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.state.eta +
        P.nonlinearFunctional (S.perturbation P χ ν t) 1| ≤ P.scalarBudget B.scalar 4 := hB
    calc 1 / (scalarScale 4 : ℝ) * |(S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.state.eta +
          P.nonlinearFunctional (S.perturbation P χ ν t) 1) +
          (S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega) *
            (mixedDerivAtOrigin P.state.eta + S.scalarValue P χ ν 4 t)|
        ≤ 1 / (scalarScale 4 : ℝ) * |S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.state.eta +
            P.nonlinearFunctional (S.perturbation P χ ν t) 1| +
          1 / (scalarScale 4 : ℝ) * ((C₂' * e) *
            (|mixedDerivAtOrigin P.state.eta| + scalarScale 4 * E)) := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
            (by positivity)
          rw [abs_mul]
          exact mul_le_mul hε hθs (abs_nonneg _) (by positivity)
      _ ≤ P.scalarBudget B.scalar 4 + (K₄ + K₅) * e := by
          refine add_le_add hB' ?_
          have : 1 / (scalarScale 4 : ℝ) * ((C₂' * e) *
              (|mixedDerivAtOrigin P.state.eta| + scalarScale 4 * E)) = K₄ * e := by
            simp only [K₄]; field_simp
          rw [this]
          nlinarith
  · obtain ⟨hs, hsc, hε, hcδ⟩ := key t ht hp
    have hB := P.abs_scalarForcing_five_le B.scalar hsc
    have hid := hS.toIsSupportedHistory.omegaJetTendency_add_eq hP hν0 B.strainDamping ht
    have hωs : |mixedDerivAtOrigin P.vorticity + S.scalarValue P χ ν 5 t| ≤
        |mixedDerivAtOrigin P.vorticity| + scalarScale 5 * E :=
      (abs_add_le _ _).trans (add_le_add le_rfl (hs 5))
    obtain ⟨_, _, _, _, _, T, hA, hT⟩ := hS.admissible
    have hc := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
    have hCl : |4 * S.scale t * xxDerivAtOrigin P.temperature| ≤
        4 * |xxDerivAtOrigin P.temperature| * e := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos hc]
      have : S.scale t ≤ e := hcδ.trans (le_add_of_nonneg_right hνγ)
      nlinarith [abs_nonneg (xxDerivAtOrigin P.temperature)]
    rw [hid]
    have hB' : 1 / (scalarScale 5 : ℝ) * |S.scalarValue P χ ν 4 t +
        S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.vorticity +
        P.nonlinearFunctional (S.perturbation P χ ν t) 0| ≤ P.scalarBudget B.scalar 5 := hB
    calc 1 / (scalarScale 5 : ℝ) * |(S.scalarValue P χ ν 4 t +
          S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.vorticity +
          P.nonlinearFunctional (S.perturbation P χ ν t) 0) +
          (S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega) *
            (mixedDerivAtOrigin P.vorticity + S.scalarValue P χ ν 5 t) +
          4 * S.scale t * xxDerivAtOrigin P.temperature|
        ≤ 1 / (scalarScale 5 : ℝ) * |S.scalarValue P χ ν 4 t +
            S.scalarValue P χ ν 2 t * mixedDerivAtOrigin P.vorticity +
            P.nonlinearFunctional (S.perturbation P χ ν t) 0| +
          1 / (scalarScale 5 : ℝ) * ((C₂' * e) *
            (|mixedDerivAtOrigin P.vorticity| + scalarScale 5 * E) +
            4 * |xxDerivAtOrigin P.temperature| * e) := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans ?_) (by positivity)
          have hεω : |(S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega) *
              (mixedDerivAtOrigin P.vorticity + S.scalarValue P χ ν 5 t)| ≤
              C₂' * e * (|mixedDerivAtOrigin P.vorticity| + scalarScale 5 * E) := by
            rw [abs_mul]
            exact mul_le_mul hε hωs (abs_nonneg _) (by positivity)
          linarith
      _ ≤ P.scalarBudget B.scalar 5 + (K₄ + K₅) * e := by
          refine add_le_add hB' ?_
          have : 1 / (scalarScale 5 : ℝ) * ((C₂' * e) *
              (|mixedDerivAtOrigin P.vorticity| + scalarScale 5 * E) +
              4 * |xxDerivAtOrigin P.temperature| * e) = K₅ * e := by
            simp only [K₅]; field_simp
          rw [this]
          nlinarith

end Euler.BoundaryBlowup
