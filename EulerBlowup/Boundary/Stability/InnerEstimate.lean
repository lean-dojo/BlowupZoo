/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NonlinearStability

/-!
# The inner estimate of the Euler bootstrap from estimates of its components

## Motivation

The inner estimate of the Euler bootstrap asks for dampings and forcings of all sixteen
components of the energy at once, with one constant. Can it be proved one component at a time,
and with which bookkeeping of the constants? (step 4 of the Euler outline, the statement of the
inner estimate; question `bb-steps`)

## The idea

The field `BootstrapEstimates.inner` asks, for every bootstrap history with `ν ≥ ν₁` and
`δ ≤ ν₁⁻¹`, for dampings `a` and forcings `F` of the sixteen components of `E_{4,m}` on their
inner domains such that each component solves its equation along paths and, under the bootstrap
premise, `a ≥ a_B - J` and `c.scale |F| ≤ H_B + J` with the Boussinesq dampings `a_B` and budgets
`H_B` and `J = C₁ (δ + ν^{-γ})(1 + E_* + E_*²)`. Chen and Hou, Part I, Sections 6.4.4-6.4.9,
estimate the Euler-minus-Boussinesq differences of each component by
`C (C_l S + ν^{-1/32} + ν^{-γ₀})` with `γ₀ = α_{g,n} - 1/3 = 10⁻⁸` (the comparable far pairs of the
Hölder seminorms of `ξ₁`, Part I after (6.107)), and `C_l S < δ` by Assumption 1'.

This module states the field as a proposition, `InnerEstimate`, splits it into one estimate per
history and component (`SplitHistory.IsComponentEstimate`, with an explicit error `e`), and
proves the field from component estimates whose errors are `K (δ + ν^{-γ₀})` with one constant
`K` and one threshold for all histories: the constants `C₁` and `ν₁` are chosen after the
constants of the components, for every `γ ≤ γ₀`.

## Main results

* `InnerEstimate P D B χ ν₂ C₁ ν₁ γ` (definition): the statement of `BootstrapEstimates.inner`.
* `SplitHistory.IsInnerPremise` (definition): the bootstrap premise of the inner estimate at
  time `t`, the running maximum of `E_{4,m}` below `E_*` and the coefficients of the nonlinear
  modes below `γ_k E_*` on `[0, t]`.
* `SplitHistory.IsComponentEstimate` (a structure): the estimate of one component with error
  `e`; `SplitHistory.IsComponentEstimate.mono` in the error.
* `farPairExponent` (definition) and `farPairExponent_pos`: `γ₀ = α_{g,n} - 1/3 > 0`.
* `innerEstimate_of_componentEstimates`: the inner estimate from the component estimates, with
  `C₁ = K / (1 + E_* + E_*²)` and the threshold `ν₁`, for every `γ ≤ γ₀` (all profiles, data,
  budgets and cutoffs).

## Relations

`BootstrapEstimates` and `perturbationBound` are defined in `NonlinearStability.lean`; the inner
domains in `ModifiedEnergy.lean`. `OnePointComponents.lean`, `HolderComponents.lean` and
`ScalarComponents.lean` prove component estimates, `innerEstimate_of_forcingBounds`
(`InnerBootstrap.lean`) applies `innerEstimate_of_componentEstimates` to them, and
`exists_bootstrapEstimates` (`InnerInputs.lean`) concludes. `SplitHistory.IsInnerPremise` is the
premise of every forcing bound of this folder (`OnePointBounds.lean`, `TwoPointBounds.lean`,
`ScalarBounds.lean`), and `farPairExponent` is the exponent at which
`exists_stabilityAt_of_certificates` (`Closing.lean`) and the blowup theorem
(`Blowup/FiniteTime.lean`) apply the bootstrap.

## What stays open

The component estimates are hypotheses of `innerEstimate_of_componentEstimates`; this module
proves none of them.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Sections 6.4.4-6.4.9 and 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal

set_option linter.missingDocs true

/-- **The inner estimate**, the statement of `BootstrapEstimates.inner`: for every `ν ≥ ν₁`, every
`δ ≤ ν₁⁻¹` and every bootstrap history there are dampings and forcings of the sixteen components
on their inner domains such that the components solve their equations along paths on `[ε, T₀]`
for every `ε ∈ (0, T₀]`, and, while the running maximum of `E_{4,m}` is below `E_*` and the
coefficients of the nonlinear modes are below `γ_k E_*`, the dampings are at least the Boussinesq
dampings minus `J` and the scaled forcings at most the Boussinesq budgets plus `J`. -/
def InnerEstimate (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) (χ : ℝ → ℝ)
    (ν₂ C₁ ν₁ γ : ℝ) : Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∃ a F : (c : EnergyComponent) → c.Point → ℝ → ℝ,
      (∀ ε, 0 < ε → ε ≤ S.horizon → ∀ c, SolvesAlongPaths (innerDomain ν c) (a c) (F c)
        (fun p t ↦ c.value (S.remainder t) (S.perturbation P χ ν t) p) ε S.horizon) ∧
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| <
          B.scalar.nonlinearMode k * energyThreshold) →
        ∀ c, ∀ p ∈ innerDomain ν c,
          P.componentDamping D B c p t - perturbationBound C₁ γ δ ν ≤ a c p t ∧
            c.scale * |F c p t| ≤ P.componentBudget D B c p t + perturbationBound C₁ γ δ ν

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}

/-- The exponent `γ₀ = α_{g,n} - 1/3 = 10⁻⁸` of the comparable far pairs of the Hölder estimates of
`ξ₁`, Part I, Section 6.4.8 (the estimate after (6.107)); the inner estimate holds for
`0 < γ ≤ γ₀`. -/
def farPairExponent : ℝ :=
  (growExponent : ℝ) - 1 / 3

/-- The exponent `γ₀ = α_{g,n} - 1/3` is positive. -/
theorem farPairExponent_pos : 0 < farPairExponent := by
  norm_num [farPairExponent, growExponent]

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) {D : FiniteRankData} (B : Budgets D) (χ : ℝ → ℝ)
  (ν : ℝ)

/-- **The bootstrap premise of the inner estimate** at time `t`: the running maximum of `E_{4,m}`
is below `E_*` and the coefficients of the nonlinear modes are below `γ_k E_*` on `[0, t]`. -/
def IsInnerPremise (t : ℝ) : Prop :=
  runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold ∧
    ∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| <
      B.scalar.nonlinearMode k * energyThreshold

/-- **The estimate of one component** of the inner estimate with error `e`: the component `c`
solves its equation with damping `a` and forcing `F` along paths on its inner domain over
`[ε, T₀]` for every `ε ∈ (0, T₀]`, and at every time of `[0, T₀]` at which the bootstrap premise
holds, `a ≥ a_B - e` and `c.scale |F| ≤ H_B + e` on the inner domain, with the Boussinesq damping
`a_B` and budget `H_B` of the component. -/
structure IsComponentEstimate (c : EnergyComponent) (a F : c.Point → ℝ → ℝ) (e : ℝ) : Prop where
  /-- The equation along paths. -/
  solves : ∀ ε, 0 < ε → ε ≤ S.horizon → SolvesAlongPaths (innerDomain ν c) a F
    (fun p t ↦ c.value (S.remainder t) (S.perturbation P χ ν t) p) ε S.horizon
  /-- The damping is at least the Boussinesq damping minus `e`. -/
  damping : ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t →
    ∀ p ∈ innerDomain ν c, P.componentDamping D B c p t - e ≤ a p t
  /-- The scaled forcing is at most the Boussinesq budget plus `e`. -/
  forcing : ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t →
    ∀ p ∈ innerDomain ν c, c.scale * |F p t| ≤ P.componentBudget D B c p t + e

variable {S P B χ ν}

/-- A component estimate holds with every larger error. -/
theorem IsComponentEstimate.mono {c : EnergyComponent} {a F : c.Point → ℝ → ℝ} {e e' : ℝ}
    (h : S.IsComponentEstimate P B χ ν c a F e) (he : e ≤ e') :
    S.IsComponentEstimate P B χ ν c a F e' :=
  ⟨h.solves, fun t ht hp p hpD ↦ (sub_le_sub_left he _).trans (h.damping t ht hp p hpD),
    fun t ht hp p hpD ↦ (h.forcing t ht hp p hpD).trans (add_le_add_right he _)⟩

end SplitHistory

/-- **The inner estimate from the component estimates.** Let `γ ≤ γ₀`, `K ≥ 0` and `ν₁ ≥ 1`, and
let every component of every bootstrap history with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹` have an estimate with
the error `K (δ + ν^{-γ₀})`. Then the inner estimate holds with `C₁ = K / (1 + E_* + E_*²)` and the
threshold `ν₁`: the error is at most `K (δ + ν^{-γ})` because `ν ≥ 1`. -/
theorem innerEstimate_of_componentEstimates {ν₂ γ γ₀ K ν₁ : ℝ} (hγ : γ ≤ γ₀) (hK : 0 ≤ K)
    (hν₁ : 1 ≤ ν₁)
    (h : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      ∀ c, ∃ a F : c.Point → ℝ → ℝ, S.IsComponentEstimate P B χ ν c a F
        (K * (δ + ν ^ (-γ₀)))) :
    InnerEstimate P D B χ ν₂ (K / (1 + energyThreshold + (energyThreshold : ℝ) ^ 2)) ν₁ γ := by
  intro ν hν δ hδ S hS
  choose a F hc using h ν hν δ hδ S hS
  have hν1 : 1 ≤ ν := hν₁.trans hν
  have hE : (0 : ℝ) < 1 + energyThreshold + (energyThreshold : ℝ) ^ 2 := by
    norm_num [energyThreshold]
  have hJ : K * (δ + ν ^ (-γ₀)) ≤
      perturbationBound (K / (1 + energyThreshold + (energyThreshold : ℝ) ^ 2)) γ δ ν := by
    have hpow : ν ^ (-γ₀) ≤ ν ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hν1 (neg_le_neg hγ)
    have heq : perturbationBound (K / (1 + energyThreshold + (energyThreshold : ℝ) ^ 2)) γ δ ν =
        K * (δ + ν ^ (-γ)) := by
      unfold perturbationBound
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  refine ⟨a, F, fun ε hε hεT c ↦ (hc c).solves ε hε hεT, fun t ht hrun hm c p hp ↦ ?_⟩
  have hc' := (hc c).mono hJ
  exact ⟨hc'.damping t ht ⟨hrun, hm⟩ p hp, hc'.forcing t ht ⟨hrun, hm⟩ p hp⟩

end Euler.BoundaryBlowup
