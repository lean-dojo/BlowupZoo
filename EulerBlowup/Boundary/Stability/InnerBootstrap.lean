/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.HolderComponents
public import EulerBlowup.Boundary.Stability.ScalarComponents

/-!
# The inner estimate of the Euler bootstrap from the forcing bounds of its components

## Motivation

The inner estimate of the Euler bootstrap is a statement about the sixteen components of the
energy. Each component has its own equation along characteristics. What remains to be proved
about each component once these equations are known? (step 4 of the Euler outline, the assembly
of the inner estimate; question `bb-steps`)

## The idea

`BootstrapEstimates.inner` (the inner estimate of Chen and Hou, Part I, Sections 6.4.4-6.5) is
assembled from the sixteen components of `E_{4,m}` on their inner domains. Along every bootstrap
history the seven one-point components solve their equations along the particle field
(`OnePointComponents.lean`), the three Hölder components along the paired characteristics of a
cut-off particle field (`HolderComponents.lean`), and the six scalars along constant paths
(`ScalarComponents.lean`), all with the Boussinesq dampings; the regularity of the finite-rank
part in space and time comes from its separated representation
(`SplitHistory.IsSupportedHistory.hasFiniteRankEvolution`). What remains are the inputs:

* the right derivatives of the six scalars (`SplitHistory.HasScalarEvolution`);
* the forcing bounds under the bootstrap premise, with the error `K (δ + ν^{-γ₀})`: the active
  bounds of the one-point components on `|x| ≤ 2 S(t)` (`SplitHistory.IsActiveBound`; beyond
  `2 S(t)` the forcings vanish and the budgets are nonnegative), the two-point bounds of the
  Hölder components (`SplitHistory.IsTwoPointBound`) and the scalar bounds
  (`SplitHistory.IsScalarBound`). These are the analytic estimates of Part I, Sections
  6.4.4-6.4.9: the Boussinesq budgets at the Euler state plus the Euler-minus-Boussinesq
  differences, assembled from the comparisons `InnerComparisons`, `OnePointComparisons`,
  `TwoPointComparisons` and the strain forcing bounds in `exists_bootstrapEstimates`.

## Main results

* `innerEstimate_of_forcingBounds`: `BootstrapEstimates.inner` from these inputs, with
  `C₁ = K / (1 + E_* + E_*²)`, for every `γ ≤ γ₀` (Part I: `γ₀ = α_{g,n} - 1/3`,
  `farPairExponent`); the scope is all profiles with `P.Spec`, all data and budgets with the
  bundle, all ball cutoffs `ζ` between the radii `1/1024` and `1/512` and all Lipschitz far
  fields tangent to the faces of the quadrant.

## Relations

The statement `InnerEstimate` and the reduction to one estimate per component,
`innerEstimate_of_componentEstimates`, are in `InnerEstimate.lean`. The component estimates are
`SplitHistory.IsBootstrapHistory.isComponentEstimate_decay`, `..._axis`, `..._grow`
(`OnePointComponents.lean`), `SplitHistory.IsBootstrapHistory.isComponentEstimate_holder`
(`HolderComponents.lean`) and `SplitHistory.isComponentEstimate_scalar`
(`ScalarComponents.lean`). `exists_bootstrapEstimates` (`InnerInputs.lean`) applies
`innerEstimate_of_forcingBounds` with the forcing bounds proved from the comparisons. No other
module uses it.

## What stays open

The forcing bounds and the evolution of the scalars are hypotheses of
`innerEstimate_of_forcingBounds`; `InnerInputs.lean` proves them.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Sections 6.4.4-6.4.9 and 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport PDE.Analysis
open scoped NNReal

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}

/-- The seven one-point characteristic equations and the six scalar equations need no
two-point forcing comparison. -/
theorem SplitHistory.IsBootstrapHistory.nonHolderEstimate_of_forcings {S : SplitHistory}
    {ν ν₂ δ e : ℝ} (hS : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec)
    (C : Certificates P D B) (hνL : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) (he : 0 ≤ e)
    (hdecay : ∀ i, S.IsActiveBound P D B χ ν (decayWeight i) i 1
      (P.componentBudget D B (.decay i)) (innerDomain ν (.decay i)) e)
    (haxis : S.IsActiveBound P D B χ ν axisWeight 0 (√2 / holderCoupling)
      (P.componentBudget D B .axis) (innerDomain ν .axis) e)
    (hgrow : ∀ i, S.IsActiveBound P D B χ ν (growWeight i) i (growScale i)
      (P.componentBudget D B (.grow i)) (innerDomain ν (.grow i)) e)
    (hscalar : ∃ G : Fin 6 → ℝ → ℝ, S.HasScalarEvolution P χ ν G ∧
      ∀ k, S.IsScalarBound P B χ ν G k e) (c : EnergyComponent) (hc : ∀ j, c ≠ .holder j) :
    ∃ a F, S.IsComponentEstimate P B χ ν c a F e := by
  cases c with
  | decay i => exact ⟨_, _, hS.isComponentEstimate_decay hP C hνL hν0 i he (hdecay i)⟩
  | axis => exact ⟨_, _, hS.isComponentEstimate_axis hP C hνL hν0 he haxis⟩
  | grow i => exact ⟨_, _, hS.isComponentEstimate_grow hP C hνL hν0 i he (hgrow i)⟩
  | holder j => exact (hc j rfl).elim
  | scalar k =>
    obtain ⟨G, hG, hGb⟩ := hscalar
    exact ⟨_, _, SplitHistory.isComponentEstimate_scalar hG k he (hGb k)⟩

/-- **The inner estimate from the forcing bounds.** Let `γ ≤ γ₀`, `K ≥ 0`, `ν₁ ≥ 1` with
`4 L₂ < ν₁`, and `ζ` a ball cutoff equal to `1` on `|y| ≤ 1/1024` and `0` beyond `1/512`. For every
`ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and bootstrap history let the seven one-point components have their active
bounds, the three Hölder components the bounds of their two-point forcings (with the cut-off
transport field of `ζ` and the far field `w`) and the six scalars right derivatives `G` with the
bounds of their forcings, all with the error
`e = K (δ + ν^{-γ₀})`. Then `BootstrapEstimates.inner` holds with `C₁ = K / (1 + E_* + E_*²)` and
the threshold `ν₁`. It reduces the inner estimate to forcing bounds, which
`exists_bootstrapEstimates` proves. Proof: each component has its estimate along its
characteristics, and `innerEstimate_of_componentEstimates` puts the sixteen estimates
together. -/
theorem innerEstimate_of_forcingBounds {ν₂ γ γ₀ K ν₁ : ℝ} (hP : P.Spec) (C : Certificates P D B)
    (hγ : γ ≤ γ₀) (hK : 0 ≤ K) (hν₁ : 1 ≤ ν₁) (hν₁L : 4 * B.spaceTime.support < ν₁)
    {ζ : ℝ^2 → ℝ} (hζ : IsBallCutoff ζ (1 / 1024) (1 / 512)) {w : ℝ^2 → ℝ^2} {K₀ : ℝ≥0}
    (hwL : LipschitzWith K₀ w) (hw₀ : ∀ x : ℝ^2, 0 ≤ x 1 → x 0 = 0 → w x 0 = 0)
    (hw₁ : ∀ x : ℝ^2, x 1 = 0 → w x 1 = 0)
    (hdecay : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ i, S.IsActiveBound P D B χ ν (decayWeight i) i 1
        (P.componentBudget D B (.decay i)) (innerDomain ν (.decay i)) (K * (δ + ν ^ (-γ₀))))
    (haxis : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → S.IsActiveBound P D B χ ν axisWeight 0
        (√2 / holderCoupling) (P.componentBudget D B .axis) (innerDomain ν .axis)
        (K * (δ + ν ^ (-γ₀))))
    (hgrow : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ i, S.IsActiveBound P D B χ ν (growWeight i) i
        (growScale i) (P.componentBudget D B (.grow i)) (innerDomain ν (.grow i))
        (K * (δ + ν ^ (-γ₀))))
    (hholder : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ j,
        S.IsTwoPointBound P D B χ ν ζ w (fun _ _ ↦ 0) j (K * (δ + ν ^ (-γ₀))))
    (hscalar : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory,
      S.IsBootstrapHistory P D χ ν ν₂ δ → ∃ G : Fin 6 → ℝ → ℝ, S.HasScalarEvolution P χ ν G ∧
        ∀ k, S.IsScalarBound P B χ ν G k (K * (δ + ν ^ (-γ₀)))) :
    InnerEstimate P D B χ ν₂ (K / (1 + energyThreshold + (energyThreshold : ℝ) ^ 2)) ν₁ γ := by
  refine innerEstimate_of_componentEstimates hγ hK hν₁ fun ν hν δ hδ S hS c ↦ ?_
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos (hν₁.trans hν)
  have hνL : 4 * B.spaceTime.support < ν := hν₁L.trans_le hν
  have he : 0 ≤ K * (δ + ν ^ (-γ₀)) :=
    mul_nonneg hK (add_nonneg hS.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _))
  by_cases hh : ∃ j, c = .holder j
  · obtain ⟨j, rfl⟩ := hh
    exact ⟨_, _, hS.isComponentEstimate_holder hP C hνL hν0 hζ (by norm_num)
      (by norm_num) hwL hw₀ hw₁ (fun _ _ ↦ 0) j he (hholder ν hν δ hδ S hS j)⟩
  · exact hS.nonHolderEstimate_of_forcings hP C hνL hν0 he (hdecay ν hν δ hδ S hS)
      (haxis ν hν δ hδ S hS) (hgrow ν hν δ hδ S hS) (hscalar ν hν δ hδ S hS) c
      (fun j hj ↦ hh ⟨j, hj⟩)

end Euler.BoundaryBlowup
