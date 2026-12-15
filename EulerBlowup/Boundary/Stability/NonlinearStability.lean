/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Bootstrap
public import EulerBlowup.Boundary.Stability.SplitHistory
public import EulerBlowup.Boundary.Stability.HistoryRegularity
public import EulerBlowup.Boundary.Stability.Rate
public import EulerBlowup.Boundary.Stability.FarFieldCharacteristics
public import EulerBlowup.Boundary.Stability.FiniteRankVorticityBound
public import EulerBlowup.Boundary.Stability.NonlinearModes
public import EulerBlowup.Boundary.Stability.ResidualJets
public import EulerBlowup.Boundary.Stability.JetIdentity
public import EulerBlowup.Boundary.Stability.FiniteRankBounds
public import EulerBlowup.Boundary.Stability.EnergyRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Closing the nonlinear bootstrap in wall coordinates

## Motivation

The physical problem is the inviscid, unforced 3D axisymmetric Euler equations with swirl in a
periodic cylinder with a solid wall. Initially the swirl is even and the angular vorticity odd
in the axial coordinate. While Assumptions 1' and 2 hold, does the energy `E_{4,m}` of the
rescaled perturbation near the truncated profile stay below `E_*`, with its modes and rate under
control? This module puts the estimates of step 4 together and chooses `ν` and `δ` (step 4 of
the Euler outline, the improvement (6.115); questions `bb-steps` and `bb-euler`). It also
states the fact about the profile that the Euler theorems assume beyond the Boussinesq bundle
(`CylinderCertificates`, question `bb-assumed`).

## The idea

Chen and Hou, Part I, Section 6.5, close the bootstrap of `E_{4,m}` for 3D Euler as a
perturbation of the Boussinesq bootstrap: under Assumptions 1', 2 and 3 the energy estimates of
3D Euler are those of 2D Boussinesq up to errors
`|J| ≤ C₁*(C_l S + ν^{-γ})(1 + E_* + E_*²)`, `γ = α_{g,n} - 1/3`, the two norms of `ξ₁` beyond
`|x| = ν/2` are controlled by Proposition 6.15 with damping `κ = λ/2 > 0` and forcing
`C_G ν^{-1/32}`, and the smallness (6.113) of these errors against the margins `ε₀`, `ε₁` of the
Boussinesq bundle improves (6.115) and (6.91).

The continuity argument itself is `modifiedEnergy₄_lt_of_certificates` (Part I, Lemma A.2).
This module supplies its inputs for every bootstrap history (`SplitHistory.IsBootstrapHistory`)
with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹` (so that `C_l S < ν₁⁻¹`), with the constants fixed before `ν`:

* The inner components (`BootstrapEstimates`, the field `inner`): the sixteen components of
  `E_{4,m}` on their inner domains solve their equations along paths with dampings at least the
  Boussinesq dampings minus `J` and forcings within the Boussinesq budgets plus `J`,
  `J = C₁ (δ + ν^{-γ})(1 + E_* + E_*²)`, while the running maximum of `E_{4,m}` is below `E_*`
  and the coefficients of the nonlinear modes are below `γ_k E_*` with the coefficients `γ_k` of
  (5.84) on `[0, t]`. Only the bounds on the dampings and forcings are under these assumptions;
  the equations along paths hold for every history of their class. This is the statement of the
  estimates of Part I, Sections 6.4.4-6.4.9. It is a hypothesis in this module and a theorem of
  `InnerInputs.lean` (`exists_bootstrapEstimates`), for `0 < γ ≤ α_{g,n} - 1/3 = 10⁻⁸`.
* The outer components: they solve their equations along inflow paths through `|x| = ν/2`
  (`outerCharacteristics`, from the particle field of the history and the temperature
  equation), and the far-field estimate (6.93)-(6.101) follows
  (`outerEstimate_of_characteristics`). Its damping margin `λ` is positive by the bundle
  (`farDampingMargin_pos`).
* The nonlinear modes: the jets at the origin of `F̄ + (𝓛 - 𝓛_2D) Ŵ₂` differ from the Boussinesq
  residual jets by the strain differences times the jets of the profile and of `Ŵ₂`, plus the
  boundary term `4 C_l θ̄_xx(0)` in the first jet, for every supported history
  (`residualJetIdentity_of_certificates`). With the bundle there are `C₃` and a threshold
  `ν_J ≥ ν₁` such that the jet difference is at most `C₃ (δ + ν^{-γ})` from `ν_J` on
  (`residualJetEstimate_of_identity`), and from this estimate the nonlinear modes are compared
  (`exists_modesEstimate`). The condition (6.91) is `|a^E_nl,k| < γ_k E_*` with the coefficients
  `γ_k` of the budget, which is the premise of `inner`; the comparison of the modes and the gap
  `ε₁` of (5.84) keep it on the whole interval. Nothing depends on the values of `γ_k`.
* The continuity of `E_{4,m}` on `[0, T₀]` holds above a threshold of the profile
  (`exists_continuousOn_energy`: the jets of `W₁` through order two, as limits at the origin
  from the open upper half-plane, stay zero, `ξ₁` keeps vanishing on the axis inside
  `|x| = ν/2`, and the time differences of `W₁` are small in the weighted classes of the
  components).
* The rate comparison is `exists_rateEstimate`, and the regularity of the history (continuity
  of the coefficients and of `ξ₁` on the circle, `ξ_xx(0) = η_xy(0)`) follows from the split,
  the slices and the support of the modes.

`exists_bootstrap_parameters` then chooses `ν₀` and `δ₀` so that all errors are below the
margins: the smallness (6.113).

## Main results

* `exists_modifiedEnergy₄_lt_of_certificates`: the improvement (6.115). For `0 < γ ≤ 1/3` there
  are `C₂`, `C_M`, `C_G` and parameters `ν₀ ≥ ν₁`, `δ₀ ∈ (0, ν₀⁻¹]` satisfying the smallness
  (6.113) such that for `ν ≥ ν₀`, `δ ∈ (0, δ₀]` and every bootstrap history, on `[0, T₀]`:
  `E_{4,m} < E_*`, the bound (6.91) of the nonlinear modes, and the rate estimate
  `|c_ω + c̄_ω - c̄_ω,2D| ≤ μ₆ E_{4,m} + C₂ (δ + ν^{-γ})`, `μ₆ = 61`, a sharper form of (6.112),
  which prints `100 E_{4,m}(t) + C_{2,*} (ν^{-γ} + C_l S)` on the right (all profiles with `P.Spec`,
  all data and budgets with the bundle, all `χ`, `ν₂`, `C₁` and `ν₁ ≥ 1` with
  `BootstrapEstimates`).
* `BootstrapEstimates P D B χ ν₂ C₁ ν₁ γ` (definition): the estimate of the inner components
  described above, with `BootstrapEstimates.mono` for a larger threshold.
* `CylinderCertificates P` (definition): the numerical fact that the Euler theorems assume beyond
  the bundle, `0 < c̄_l` (`spatialRate_pos`).
* `farDampingMargin_pos`: `0 < -2 c̄_ω - α_{g,n} c̄_l - 2 μ₆ E_*`, Part I (6.98)-(6.99) (all
  profiles with `P.Spec`, all data and budgets with the bundle).
* `exists_bootstrap_parameters`: the choice (6.113) of `ν` and `δ` (all constants, all
  exponents `γ, β > 0`, all margins `ε > 0`).
* `perturbationBound` (definition): the size `J = C₁ (δ + ν^{-γ})(1 + E_* + E_*²)`.

## Relations

The continuity argument is `modifiedEnergy₄_lt_of_certificates` (`Bootstrap.lean`). The inputs
are `exists_rateEstimate` (`Rate.lean`), `outerCharacteristics` and
`outerEstimate_of_characteristics` (`FarFieldCharacteristics.lean`),
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticityBound.lean`),
`residualJetIdentity_of_certificates` (`JetIdentity.lean`), `residualJetEstimate_of_identity`
(`ResidualJets.lean`), `exists_modesEstimate` (`NonlinearModes.lean`),
`exists_continuousOn_energy` (`EnergyRegularity.lean`) and the regularity lemmas of
`HistoryRegularity.lean`. The margin uses the far-field inequality
`FarFieldCertificates.farField_grow` of the Boussinesq folder.

`exists_bootstrapEstimates` (`InnerInputs.lean`) proves `BootstrapEstimates`.
`exists_closing_of_certificates` (`Closing.lean`) uses
`exists_modifiedEnergy₄_lt_of_certificates` at every time of the closing argument, and
`Blowup/FiniteTime.lean` uses the two structures. `Statement.lean` and `Outline.lean` take
`CylinderCertificates` as the hypothesis of the Euler theorems beyond the bundle.
`InnerEstimate.lean` uses `perturbationBound`.

## What stays open

`CylinderCertificates P` is a hypothesis: no instance is proved; the paper prints
`c̄_l ≈ 3.00649798`. `BootstrapEstimates` is a hypothesis of
`exists_modifiedEnergy₄_lt_of_certificates`; `InnerInputs.lean` proves it. The constants `C₂`,
`C_M`, `C_G`, `ν₀` and `δ₀` are not computed: `ν₀` comes from limits `ν → ∞`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Sections 6.4-6.5, (6.91), (6.92),
  Proposition 6.15, (6.107), (6.111)-(6.115).
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- The size `C₁ (δ + ν^{-γ})(1 + E_* + E_*²)` of the differences between the Euler and the
Boussinesq estimates under Assumption 1' with `δ`, Part I Section 6.5. -/
def perturbationBound (C₁ γ δ ν : ℝ) : ℝ :=
  C₁ * (δ + ν ^ (-γ)) * (1 + energyThreshold + (energyThreshold : ℝ) ^ 2)

/-- **The estimate of the inner components of the Euler bootstrap**, Part I,
Sections 6.4.4-6.4.9, with the constants `C₁`, `ν₁`, `γ` fixed before `ν`: for every `ν ≥ ν₁`,
every `δ ≤ ν₁⁻¹` and every bootstrap history with Assumption 1' for `δ`, the bounds on the
dampings and forcings of `inner` under the bootstrap assumption `E_{4,m} < E_*` and the bounds
`|a^E_nl,k| < γ_k E_*` of the nonlinear modes with the coefficients `γ_k` of (5.84). It is a
hypothesis of `exists_modifiedEnergy₄_lt_of_certificates`, and `exists_bootstrapEstimates`
(`InnerInputs.lean`) proves it from `P.Spec` and the bundle.

The other inputs of the bootstrap are theorems, so they are not fields: the outer
characteristics of Proposition 6.15 (`outerCharacteristics`) and the far-field estimate from
them (`outerEstimate_of_characteristics`), the continuity of `E_{4,m}` on the horizon above a
threshold (`exists_continuousOn_energy`), the rate estimate behind (6.112)
(`exists_rateEstimate`), the continuity of the coefficients of the nonlinear modes
(`SplitHistory.IsSplit.continuousOn_coefficient`), the continuity of `ξ₁` on the circle
`|x| = ν/2` (`SplitHistory.continuousAt_remainder_xi`), the weighted bound of the vorticity of
`Ŵ₂` (`finiteRankVorticityBound_of_certificates`), the identity of
the residual jets (`residualJetIdentity_of_certificates`), their estimate
(`residualJetEstimate_of_identity`) and the comparison of the nonlinear modes from the residual
jets (`exists_modesEstimate`). -/
structure BootstrapEstimates (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ C₁ ν₁ γ : ℝ) : Prop where
  /-- The inner components solve their equations with dampings and forcings within `J` of the
  Boussinesq dampings and budgets, while the energy is below `E_*` and the coefficients of the
  nonlinear modes are below `γ_k E_*` with the coefficients `γ_k` of (5.84). -/
  inner : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∃ a F : (c : EnergyComponent) → c.Point → ℝ → ℝ,
      (∀ ε, 0 < ε → ε ≤ S.horizon → ∀ c, SolvesAlongPaths (innerDomain ν c) (a c) (F c)
        (fun p t ↦ c.value (S.remainder t) (S.perturbation P χ ν t) p) ε S.horizon) ∧
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| <
          B.scalar.nonlinearMode k * energyThreshold) →
        ∀ c, ∀ p ∈ innerDomain ν c,
          P.componentDamping D B c p t - perturbationBound C₁ γ δ ν ≤ a c p t ∧
            c.scale * |F c p t| ≤ P.componentBudget D B c p t + perturbationBound C₁ γ δ ν

/-- The bootstrap estimates for a larger threshold. -/
theorem BootstrapEstimates.mono {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    {χ : ℝ → ℝ} {ν₂ C₁ ν₁ ν₁' γ : ℝ} (H : BootstrapEstimates P D B χ ν₂ C₁ ν₁ γ)
    (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₁') : BootstrapEstimates P D B χ ν₂ C₁ ν₁' γ where
  inner ν hν δ hδ := H.inner ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))

/-- **The numerical bound of the 3D Euler argument beyond the Boussinesq bundle**, a fact about
the profile: the positivity of the rate `c̄_l`. The positivity of the far-field damping margin of
(6.99) is not a field: it follows from the Boussinesq bundle (`farDampingMargin_pos`), and so
does the weighted bound of the vorticity of `Ŵ₂` that Part I takes from (6.92)
(`finiteRankVorticityBound_of_certificates`). The structure is a hypothesis of the Euler
theorems; no instance is proved here. -/
structure CylinderCertificates (P : FrozenProfile) : Prop where
  /-- The rate `c̄_l` of the profile is positive. The paper prints `c̄_l ≈ 3.00649798`, Part I
  (2.14), and uses `c̄_l > 2` to control the support and the flow through `|x| = ν/2`, (6.116). -/
  spatialRate_pos : 0 < P.spatialRate

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The far-field damping margin is positive**: `0 < -2 c̄_ω - α_{g,n} c̄_l - 2 μ₆ E_*`, the
constant `λ` of the damping of `ξ₁` beyond `|x| = ν/2`, Part I (6.98)-(6.99). The paper obtains it
from (D.11), and so does this proof: the far-field form of the growing-weight inequality
(`FarFieldCertificates.farField_grow`) gives `λ ≤ -(c̄_l α_{g,n} + 2 c̄_ω^N) - 3 (μ₆ E_* + |s|)`
with `s = u_x(ε̄)(0)`, the stability rate `λ` is positive, and `c̄_ω = c̄_ω^N + s`. So the margin is
not a hypothesis of the Euler theorems. -/
theorem farDampingMargin_pos (hP : P.Spec) (C : Certificates P D B) : 0 < farDampingMargin P := by
  have h := C.farField.farField_grow (C.profileVelocity_bounds hP) C.forcing_nonneg fun x hx ↦
    (mul_nonneg (abs_nonneg _) (growWeight_pos 2 hx).le).trans (C.residual.grow 2 x hx)
  have hr := C.scalar.rate_pos
  have hs := hP.vorticityRate_eq_add_poissonStrain
  have hle := le_abs_self P.poissonStrain
  have ha := abs_nonneg P.poissonStrain
  have hE : (0 : ℝ) < scalarScale 2 * energyThreshold := by norm_num [scalarScale, energyThreshold]
  rw [farDampingMargin, hs]
  linarith

/-- **The choice (6.113) of `ν` and `δ`**: for constants `C₁`, `C₂`, `C_G`, exponents `γ, β > 0`
and a margin `ε > 0` there are `ν₀ ≥ ν₁` and `δ₀ ∈ (0, ν₀⁻¹]` such that
`(|C₁| + |C₂| + |C_G|)(ν^{-1/32} + ν^{-γ} + δ + δ^β) < ε` for all `ν ≥ ν₀` and `δ ∈ (0, δ₀]`.
Part I (6.113) takes `ε = min(ε₀, ε₁, 10⁻⁴, E_*)/100` with the margins `ε₀`, `ε₁` of the
Boussinesq bundle; `exists_modifiedEnergy₄_lt_of_certificates` uses the two consequences
`|C₁| (δ + ν^{-γ})(1 + E_* + E_*²) < τ` and `|C_G| ν^{-1/32} < κ E_*`. -/
theorem exists_bootstrap_parameters {C₁ C₂ CG ν₁ γ β ε : ℝ} (hν₁ : 1 ≤ ν₁) (hγ : 0 < γ)
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ ν₀ δ₀ : ℝ, ν₁ ≤ ν₀ ∧ 0 < δ₀ ∧ δ₀ ≤ ν₀⁻¹ ∧ ∀ ν, ν₀ ≤ ν → ∀ δ, 0 < δ → δ ≤ δ₀ →
      (|C₁| + |C₂| + |CG|) * (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ β) < ε := by
  set K := |C₁| + |C₂| + |CG| with hK
  have hK0 : 0 ≤ K := by positivity
  set q := ε / (4 * (K + 1)) with hq
  have hqpos : 0 < q := div_pos hε (by positivity)
  have hKq : K * q < ε / 4 := by
    rw [hq, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h₁ : ∀ᶠ ν : ℝ in atTop, ν ^ (-(1 / 32 : ℝ)) < q := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)
    exact h.eventually (gt_mem_nhds hqpos)
  have h₂ : ∀ᶠ ν : ℝ in atTop, ν ^ (-γ) < q :=
    (tendsto_rpow_neg_atTop hγ).eventually (gt_mem_nhds hqpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and h₂)
  have hν₀pos : 0 < max ν₁ N := lt_of_lt_of_le one_pos (hν₁.trans (le_max_left _ _))
  set δ₀ := min (max ν₁ N)⁻¹ (min q (q ^ β⁻¹)) with hδ₀
  have hδ₀pos : 0 < δ₀ :=
    lt_min (inv_pos.mpr hν₀pos) (lt_min hqpos (Real.rpow_pos_of_pos hqpos _))
  refine ⟨max ν₁ N, δ₀, le_max_left _ _, hδ₀pos, min_le_left _ _, fun ν hν δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨hA, hB⟩ := hN ν ((le_max_right _ _).trans hν)
  have hδq : δ ≤ q := hδδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδβ : δ ^ β ≤ q := by
    have h : δ ≤ q ^ β⁻¹ := hδδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc δ ^ β ≤ (q ^ β⁻¹) ^ β := Real.rpow_le_rpow hδ.le h hβ.le
      _ = q := by rw [← Real.rpow_mul hqpos.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hsum : ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ β ≤ 4 * q := by linarith
  calc K * (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ β) ≤ K * (4 * q) :=
        mul_le_mul_of_nonneg_left hsum hK0
    _ = 4 * (K * q) := by ring
    _ < ε := by linarith

/-- Once the outer inflow, continuity, mode comparison and smallness of (6.113) are known,
the inner equations close the cylinder energy and modes. This property does not prescribe
an unsigned or signed forcing decomposition. -/
def InnerBootstrapComparison (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ C₁ n γ : ℝ) : Prop :=
  ∀ ν, n ≤ ν → ∀ δ, δ ≤ n⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    perturbationBound C₁ γ δ ν + perturbationBound C₁ γ δ ν * energyThreshold <
      B.stabilityMargin →
    ∀ {Jm κ K : ℝ} {b G : Fin 2 → ℝ^2 → ℝ → ℝ},
    (∀ s, 0 < s → s ≤ S.horizon → ∀ j, SolvesAlongInflowPaths (outerDomain ν)
      (inflowSet ν) (b j) (G j) (fun x t ↦ (S.remainder t).xi x * farWeight j x) s S.horizon) →
    ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon) →
    (∀ t ∈ Icc 0 S.horizon, ∀ x ∈ inflowSet ν, ContinuousAt (S.remainder t).xi x) →
    (∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
      ∀ j, ∀ x ∈ outerDomain ν, κ ≤ b j x t ∧ outerScale j * |G j x t| ≤ K) →
    (∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
      ∀ k, |S.nonlinearCoefficient P χ ν k t -
        P.nonlinearFunctional (S.perturbation P χ ν t) k.castSucc| ≤ Jm) →
    Jm < P.nonlinearModeGap B.scalar → 0 < κ → K < κ * energyThreshold →
    ∀ t ∈ Icc 0 S.horizon, S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
      ∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k

/-- The original absolute inner bounds implement the comparison using the energy at zero,
their own characteristic equations and the common budget margin. -/
theorem BootstrapEstimates.innerComparison (C : Certificates P D B) (hP : P.Spec)
    {χ : ℝ → ℝ} {ν₂ C₁ n γ : ℝ} (H : BootstrapEstimates P D B χ ν₂ C₁ n γ) :
    InnerBootstrapComparison P D B χ ν₂ C₁ n γ := by
  intro ν hν δ hδ S hS hJ Jm κ K b G houter hE hξ hfar hmode hJm hκ hK
  obtain ⟨a, F, hpath, hforce⟩ := H.inner ν hν δ hδ S hS
  obtain ⟨_, _, _, _, _, _, hA, _⟩ := hS.admissible
  apply modifiedEnergy₄_lt_of_certificates C hP hpath houter hE
    (fun k ↦ hS.split.continuousOn_coefficient (.inr k)) _ hξ hforce hfar hmode hJ hJm hκ hK
  change S.energy P χ ν 0 < _
  rw [hS.split.energy_zero hS.horizon_nonneg]
  exact hA.energy_lt

/-- The parameter choice, outer characteristics and rate in (6.113)–(6.115) are independent
of the inner forcing decomposition. Apply the inner comparison only after obtaining the
same numerical error bounds, outer estimates and continuity facts. -/
theorem exists_modifiedEnergy₄_lt_of_innerComparison (C : Certificates P D B) (hP : P.Spec)
    {χ : ℝ → ℝ} {ν₂ C₁ ν₁ γ : ℝ}
    (hν₁ : 1 ≤ ν₁) (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3)
    (H : InnerBootstrapComparison P D B χ ν₂ C₁ ν₁ γ) :
    ∃ C₂ CM CG ν₀ δ₀ : ℝ, ν₁ ≤ ν₀ ∧ 0 < δ₀ ∧ δ₀ ≤ ν₀⁻¹ ∧ 0 ≤ CM ∧ 0 ≤ CG ∧
      RateEstimate P D B χ ν₂ C₂ ν₀ γ ∧ OuterEstimate P D B χ ν₂ CG (farDampingMargin P / 2) ν₀ ∧
      ∀ ν, ν₀ ≤ ν → ∀ δ, 0 < δ → δ ≤ δ₀ →
        (|C₁| + CM + |C₂| + |CG| / (farDampingMargin P / 2 * growScale 2)) *
            (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ (1 / 16 : ℝ)) <
            min (min B.stabilityMargin (P.nonlinearModeGap B.scalar))
              (min (1 / 10 ^ 4) energyThreshold) / 100 ∧
          ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
            S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
              (∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k) ∧
              |S.cω t - P.vorticityRate| ≤
                scalarScale 2 * (S.energy P χ ν t).toReal + C₂ * (δ + ν ^ (-γ)) := by
  have hmargin := farDampingMargin_pos hP C
  have hcl := C.farField.spatialRate_nonneg
  have hEs : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  obtain ⟨CV, νV, hνV, hFV⟩ := finiteRankVorticityBound_of_certificates (χ := χ) (ν₂ := ν₂)
    hP C hν₁
  have hνVpos : 0 < νV := hν₁pos.trans_le hνV
  obtain ⟨C₂, ν₁', hνV', hR⟩ := exists_rateEstimate hP (hν₁.trans hνV) hγ hγ3 hFV
  have hν₁' : ν₁ ≤ ν₁' := hνV.trans hνV'
  have hν₁'pos : 0 < ν₁' := hν₁pos.trans_le hν₁'
  -- the outer characteristics need the modes inside the circle `|x| = ν/2`
  set νC := max ν₁' (4 * B.spaceTime.support + 1) with hνCdef
  have hν₁'C : ν₁' ≤ νC := le_max_left _ _
  have hνC1 : 1 ≤ νC := (hν₁.trans hν₁').trans hν₁'C
  have hνVC : νV ≤ νC := hνV'.trans hν₁'C
  have hνCL : 4 * B.spaceTime.support + 1 ≤ νC := le_max_right _ _
  obtain ⟨CG, νO, hCG, hνCO, hO⟩ := outerEstimate_of_characteristics hP C.spaceTime hνC1 hγ
    (outerCharacteristics hP C.spaceTime (by linarith) (by linarith))
    (fun ν hν δ hδ ↦ hFV ν (hνVC.trans hν) δ (hδ.trans (inv_anti₀ hνVpos hνVC)))
    (hR.mono hν₁'pos hν₁'C) hmargin hcl
  have hνO : ν₁' ≤ νO := hν₁'C.trans hνCO
  obtain ⟨C₃, νJ, hνJ, hRJ⟩ :=
    residualJetEstimate_of_identity hP C hν₁ hγ3
      (residualJetIdentity_of_certificates hP C hν₁pos)
  obtain ⟨CM, νM, hCM, hνJM, hModes⟩ := exists_modesEstimate hP C (hν₁.trans hνJ) hRJ
  have hνM : ν₁ ≤ νM := hνJ.trans hνJM
  set κ := farDampingMargin P / 2 with hκdef
  have hκ : 0 < κ := half_pos hmargin
  obtain ⟨νE, hνE1, hEcont⟩ := exists_continuousOn_energy hP C χ ν₂
  set ν₁'' := max (max (max νO νM) νE) (4 * 10 ^ 16) with hν₁''
  have hν₁'O : ν₁' ≤ νO := hνO
  have hνO'' : νO ≤ ν₁'' :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hνM'' : νM ≤ ν₁'' :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hνE'' : νE ≤ ν₁'' := (le_max_right _ _).trans (le_max_left _ _)
  have hν₁₁'' : ν₁ ≤ ν₁'' := hν₁'.trans (hν₁'O.trans hνO'')
  have hν₁''1 : 1 ≤ ν₁'' := hν₁.trans hν₁₁''
  set τ := min (B.stabilityMargin / (1 + energyThreshold)) (P.nonlinearModeGap B.scalar) with hτ
  have hτpos : 0 < τ :=
    lt_min (div_pos C.stabilityMargin_pos (by norm_num [energyThreshold]))
      C.scalar.nonlinearModeGap_pos
  set K₀ : ℝ := 1 + energyThreshold + (energyThreshold : ℝ) ^ 2 with hK₀
  have hK₀pos : 0 < K₀ := by rw [hK₀]; positivity
  set ε₆ := min (min B.stabilityMargin (P.nonlinearModeGap B.scalar))
    (min (1 / 10 ^ 4) energyThreshold) / 100 with hε₆
  have hε₆pos : 0 < ε₆ := div_pos (lt_min (lt_min C.stabilityMargin_pos
    C.scalar.nonlinearModeGap_pos) (lt_min (by norm_num) hEs)) (by norm_num)
  have hε₆E : ε₆ < energyThreshold := by
    have h1 : min (min B.stabilityMargin (P.nonlinearModeGap B.scalar))
        (min (1 / 10 ^ 4) energyThreshold) ≤ energyThreshold :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [hε₆]
    linarith
  have hμ : (0 : ℝ) < growScale 2 := by norm_num [growScale]
  have hμ1 : (growScale 2 : ℝ) ≤ 1 := by norm_num [growScale]
  obtain ⟨ν₀, δ₀, hν₀, hδ₀, hδ₀le, hpar⟩ := exists_bootstrap_parameters (C₁ := |C₁| + CM)
    (C₂ := C₂)
    (CG := CG / (κ * growScale 2)) (β := 1 / 16) hν₁''1 hγ (by norm_num)
    (lt_min hε₆pos (div_pos hτpos hK₀pos))
  have habsCG : |CG / (κ * growScale 2)| = |CG| / (κ * growScale 2) := by
    rw [abs_div, abs_of_pos (mul_pos hκ hμ)]
  have hν₀pos : 0 < ν₀ := lt_of_lt_of_le one_pos (hν₁''1.trans hν₀)
  have hν₁''pos : 0 < ν₁'' := lt_of_lt_of_le one_pos hν₁''1
  have habsC₁ : |(|C₁| + CM)| = |C₁| + CM := abs_of_nonneg (by positivity)
  refine ⟨C₂, CM, CG, ν₀, δ₀, hν₁₁''.trans hν₀, hδ₀, hδ₀le, hCM, hCG,
    hR.mono hν₁'pos (hν₁'O.trans (hνO''.trans hν₀)),
    hO.mono (hν₁'pos.trans_le hν₁'O) (hνO''.trans hν₀), fun ν hν δ hδ hδδ₀ ↦ ?_⟩
  have hsmall := hpar ν hν δ hδ hδδ₀
  rw [habsC₁] at hsmall
  refine ⟨by rw [← habsCG]; exact hsmall.trans_le (min_le_left _ _),
    fun S hS t ht ↦ ?_⟩
  have hνν₁'' : ν₁'' ≤ ν := hν₀.trans hν
  have hνν₁ : ν₁ ≤ ν := hν₁₁''.trans hνν₁''
  have hνO' : νO ≤ ν := hνO''.trans hνν₁''
  have hνM' : νM ≤ ν := hνM''.trans hνν₁''
  have hνν₁' : ν₁' ≤ ν := hν₁'O.trans hνO'
  have hν16 : 4 * 10 ^ 16 ≤ ν := (le_max_right _ _).trans hνν₁''
  have hδν₁'' : δ ≤ ν₁''⁻¹ := (hδδ₀.trans hδ₀le).trans (inv_anti₀ hν₁''pos hν₀)
  have hδν₁ : δ ≤ ν₁⁻¹ := hδν₁''.trans (inv_anti₀ (lt_of_lt_of_le one_pos hν₁) hν₁₁'')
  have hδνO : δ ≤ νO⁻¹ := hδν₁''.trans (inv_anti₀ (hν₁'pos.trans_le hν₁'O) hνO'')
  have hδνM : δ ≤ νM⁻¹ := hδν₁''.trans (inv_anti₀ (hν₁pos.trans_le hνM) hνM'')
  have hδν₁' : δ ≤ ν₁'⁻¹ := hδνO.trans (inv_anti₀ hν₁'pos hν₁'O)
  have hδνE : δ ≤ νE⁻¹ := hδν₁''.trans (inv_anti₀ (lt_of_lt_of_le one_pos hνE1) hνE'')
  set J := perturbationBound C₁ γ δ ν with hJ
  have hνpos : 0 < ν := lt_of_lt_of_le one_pos (hν₁.trans hνν₁)
  have hν32 : 0 ≤ ν ^ (-(1 / 32 : ℝ)) := Real.rpow_nonneg hνpos.le _
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hνpos.le _
  have hδβ : 0 ≤ δ ^ (1 / 16 : ℝ) := Real.rpow_nonneg hδ.le _
  have hσ : 0 ≤ ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ (1 / 16 : ℝ) := by positivity
  have hK₁ : |C₁| ≤ |C₁| + CM + |C₂| + |CG / (κ * growScale 2)| := by
    linarith [abs_nonneg C₂, abs_nonneg (CG / (κ * growScale 2))]
  have hKM : CM ≤ |C₁| + CM + |C₂| + |CG / (κ * growScale 2)| := by
    linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg (CG / (κ * growScale 2))]
  have hKG : |CG / (κ * growScale 2)| ≤ |C₁| + CM + |C₂| + |CG / (κ * growScale 2)| := by
    linarith [abs_nonneg C₁, abs_nonneg C₂]
  have hC₁ : |C₁| * (δ + ν ^ (-γ)) ≤
      (|C₁| + CM + |C₂| + |CG / (κ * growScale 2)|) *
        (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ (1 / 16 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hK₁ hσ)
  have hCG' : |CG / (κ * growScale 2)| * ν ^ (-(1 / 32 : ℝ)) ≤
      (|C₁| + CM + |C₂| + |CG / (κ * growScale 2)|) *
        (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ (1 / 16 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hKG hσ)
  have hCMσ : CM * (δ + ν ^ (-γ)) ≤
      (|C₁| + CM + |C₂| + |CG / (κ * growScale 2)|) *
        (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ (1 / 16 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (by linarith) hCM).trans (mul_le_mul_of_nonneg_right hKM hσ)
  have hJm : CM * (δ + ν ^ (-γ)) < P.nonlinearModeGap B.scalar := by
    have h := hCMσ.trans_lt (hsmall.trans_le (min_le_left _ _))
    have hgap := C.scalar.nonlinearModeGap_pos
    have h1 : ε₆ ≤ P.nonlinearModeGap B.scalar / 100 := by
      rw [hε₆]
      exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
        (by norm_num)
    have h2 : P.nonlinearModeGap B.scalar / 100 < P.nonlinearModeGap B.scalar := by linarith
    exact h.trans_le h1 |>.trans h2
  have hJsmall : |C₁| * (δ + ν ^ (-γ)) * K₀ < τ := by
    have h := hC₁.trans_lt (hsmall.trans_le (min_le_right _ _))
    rwa [lt_div_iff₀ hK₀pos] at h
  have hK : |CG| * ν ^ (-(1 / 32 : ℝ)) < κ * energyThreshold := by
    have h := (hCG'.trans_lt (hsmall.trans_le (min_le_left _ _))).trans hε₆E
    rw [habsCG, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hκ hμ)] at h
    have : κ * growScale 2 * (energyThreshold : ℝ) ≤ κ * energyThreshold := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ1 hκ.le) hEs.le
      rwa [mul_one] at h2
    exact h.trans_le ((mul_comm _ _).trans_le this)
  have hJle : J ≤ |C₁| * (δ + ν ^ (-γ)) * K₀ := by
    have hpos : 0 ≤ δ + ν ^ (-γ) := add_nonneg hδ.le hνγ
    rw [hJ, perturbationBound]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hpos) hK₀pos.le
  have hJτ : J < τ := hJle.trans_lt hJsmall
  have hJ₀ : J + J * energyThreshold < B.stabilityMargin := by
    have h := hJτ.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by norm_num [energyThreshold])] at h
    linarith
  have hK' : CG * ν ^ (-(1 / 32 : ℝ)) < κ * energyThreshold :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) hν32) hK
  -- the regularity of the history
  obtain ⟨S₀, k, α, ω₀, θ₀, T, hA, hT⟩ := hS.admissible
  have hχ := hA.cutoff
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  have hθ : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 2 fun x ↦ S.sol.temperature x s := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  have hL : 2 * B.spaceTime.support < ν / 2 := by
    have := C.spaceTime.support.1
    linarith
  have hξ : ∀ s ∈ Icc 0 S.horizon, ∀ x ∈ inflowSet ν, ContinuousAt (S.remainder s).xi x :=
    fun s hs x hx ↦ S.continuousAt_remainder_xi hP hχ hS.split C.spaceTime hL hs (hθ s hs) hx
  have hEc := hEcont ν (hνE''.trans hνν₁'') δ hδνE S hS
  obtain ⟨b, G, hpath', hfar⟩ := hO ν hνO' δ hδνO S hS
  have hmain := H ν hνν₁ δ hδν₁ S hS hJ₀ hpath' hEc hξ hfar
    (hModes ν hνM' δ hδνM S hS) hJm hκ hK'
  obtain ⟨hE, hm⟩ := hmain t ht
  refine ⟨hE, hm, ?_⟩
  -- the rate (6.112)
  have hrun : runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold :=
    runningMax_lt ht.1 (hEc.mono (Icc_subset_Icc_right ht.2))
      fun s hs ↦ (hmain s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hrate := hR ν hνν₁' δ hδν₁' S hS t ht hrun
    fun s hs ↦ (hmain s ⟨hs.1, hs.2.trans ht.2⟩).2
  have htop : S.energy P χ ν t ≠ ⊤ := (hE.trans ENNReal.ofReal_lt_top).ne
  have hstrain := abs_scalarFunctional_le_of_modifiedEnergy₄ (k := 2) ENNReal.toReal_nonneg
    (show S.energy P χ ν t ≤ ENNReal.ofReal (S.energy P χ ν t).toReal from
      (ENNReal.ofReal_toReal htop).ge)
  simp only [scalarFunctional, Matrix.cons_val] at hstrain
  have := abs_sub_abs_le_abs_sub (S.cω t - P.vorticityRate)
    (strainAtOrigin (S.perturbation P χ ν t).omega)
  linarith

/-- **The improvement (6.115) for 3D Euler**, from the bundle of 2D Boussinesq, `P.Spec` and the
estimates of Part I, Sections 6.4.4-6.4.9 (`BootstrapEstimates`), for `0 < γ ≤ 1/3`. The input
(6.92) of the rate, the weighted bound of the vorticity of `Ŵ₂`, is
`finiteRankVorticityBound_of_certificates`. The far-field margin `λ = farDampingMargin P > 0` is
`farDampingMargin_pos`, `c̄_l ≥ 0` is a far-field hypothesis of the bundle, and Proposition 6.15
comes from `outerCharacteristics`. This is the statement that the closing argument applies at
every time. Proof: the inputs of the continuity argument are collected,
`exists_bootstrap_parameters` makes the errors smaller than the margins, and
`modifiedEnergy₄_lt_of_certificates` gives the bound of the energy and (6.91); the rate follows
from `exists_rateEstimate` and the scalar `c_ω(ω)` of the energy.

In detail: there are constants `C₂` (the rate estimate),
`C_M ≥ 0` (the comparison of the nonlinear modes, `exists_modesEstimate`) and `C_G ≥ 0` (the
far-field forcing of the scaled outer components, with the far-field damping `κ = λ/2`; the unscaled
far-field constant of (6.93) is `C_G/(κ μ_{g,3})`) and parameters `ν₀ ≥ ν₁`, `δ₀ ∈ (0, ν₀⁻¹]` such
that the rate estimate and the far-field estimate hold from `ν₀` on, the smallness (6.113) with
`C_{1,*} = |C₁| + C_M` (the inner errors and the errors of the modes)
`(C_{1,*} + |C₂| + |C_G|/(κ μ_{g,3}))(ν^{-1/32} + ν^{-γ} + δ + δ^{1/16})` below
`min(ε₀, ε₁, 10⁻⁴, E_*)/100` holds for all `ν ≥ ν₀`, `δ ∈ (0, δ₀]`
(`ε₀ = Budgets.stabilityMargin B`, `ε₁ = FrozenProfile.nonlinearModeGap P B.scalar`), and for
every such `ν`, `δ` and every bootstrap history with Assumptions 1' (for `δ`) and 2 on `[0, T₀]`,
at every time of `[0, T₀]`: `E_{4,m}(W₁, W) < E_*`; the coefficients of the nonlinear modes satisfy
(6.91), `|a^E_nl,k| < γ_k E_*` for the two modes with the coefficients `γ_k` of the budget
(Part I (6.91) prints `5 μ₆` and `10 μ₆`); and the rate obeys (6.112) in
the sharper form `|c_ω + c̄_ω - c̄_ω,2D| ≤ μ₆ E_{4,m} + C₂ (δ + ν^{-γ})` with `μ₆ = 61` (Part I
writes `100 E_{4,m}`). Since `ε₁ = min_k (γ_k E_* - nonlinearModeProduct k)`, the bound
`C_M (δ + ν^{-γ}) < ε₁` keeps the Euler coefficients below `γ_k E_*`, which is the premise of
`inner`. -/
theorem exists_modifiedEnergy₄_lt_of_certificates (C : Certificates P D B) (hP : P.Spec)
    {χ : ℝ → ℝ} {ν₂ C₁ ν₁ γ : ℝ}
    (hν₁ : 1 ≤ ν₁) (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) (H : BootstrapEstimates P D B χ ν₂ C₁ ν₁ γ) :
    ∃ C₂ CM CG ν₀ δ₀ : ℝ, ν₁ ≤ ν₀ ∧ 0 < δ₀ ∧ δ₀ ≤ ν₀⁻¹ ∧ 0 ≤ CM ∧ 0 ≤ CG ∧
      RateEstimate P D B χ ν₂ C₂ ν₀ γ ∧ OuterEstimate P D B χ ν₂ CG (farDampingMargin P / 2) ν₀ ∧
      ∀ ν, ν₀ ≤ ν → ∀ δ, 0 < δ → δ ≤ δ₀ →
        (|C₁| + CM + |C₂| + |CG| / (farDampingMargin P / 2 * growScale 2)) *
            (ν ^ (-(1 / 32 : ℝ)) + ν ^ (-γ) + δ + δ ^ (1 / 16 : ℝ)) <
            min (min B.stabilityMargin (P.nonlinearModeGap B.scalar))
              (min (1 / 10 ^ 4) energyThreshold) / 100 ∧
          ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
            S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
              (∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k) ∧
              |S.cω t - P.vorticityRate| ≤
                scalarScale 2 * (S.energy P χ ν t).toReal + C₂ * (δ + ν ^ (-γ)) :=
  exists_modifiedEnergy₄_lt_of_innerComparison C hP hν₁ hγ hγ3 (H.innerComparison C hP)

end Euler.BoundaryBlowup
