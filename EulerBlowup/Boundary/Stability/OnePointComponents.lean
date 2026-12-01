/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.RemainderTendency
public import EulerBlowup.Boundary.Stability.InnerEstimate
public import BoussinesqBlowup.Boundary.Stability.BudgetNonneg
public import BoussinesqBlowup.Boundary.Stability.TransportComponents

/-!
# The one-point components of the inner estimate

## Motivation

The bootstrap needs, for each of the seven weighted sup norms of `E_{4,m}`, an equation along
paths with a damping and a forcing, and a bound of the forcing at every point of the inner
domain. The comparisons with Boussinesq give the bound only where the solution is supported.
Why is that enough? (step 4 of the Euler outline, Part I, Sections 6.4.4-6.4.9 and 6.5;
question `bb-steps`)

## The idea

The seven one-point components of `E_{4,m}` on their inner domains, `W₁ᵢ φᵢ`, `ω₁ φ₄` and
`W₁ᵢ φ_{g,i}` (with `ξ₁` only on `|x| < ν/2`), solve their equations along the particle field with
the Boussinesq dampings `-d^num_{i,L}(ρ)` and the explicit Euler forcing `weightedForcing`
(`SplitHistory.IsBootstrapHistory.solvesAlongPaths_weighted`). Beyond `2 S(t)` this forcing
vanishes at every time of `[0, T₀]`, and the Boussinesq budgets are nonnegative
(`Certificates.componentBudget_decay_nonneg` and its companions). So the component estimate of
the inner bootstrap holds with this forcing as soon as the scaled Euler forcing is within the
Boussinesq budget plus the error on the active region
`|x| ≤ 2 S(t)` under the bootstrap premise (`SplitHistory.IsActiveBound`): the analytic estimate of
Chen and Hou, Part I, Sections 6.4.4-6.4.9 for these components, where the comparisons of
`InnerComparisons` live.

## Main results

* `SplitHistory.IsActiveBound` (definition): the scaled forcing is within the budget plus `e` on
  the active region, at the times of the bootstrap premise.
* `SplitHistory.IsBootstrapHistory.isComponentEstimate_decay`,
  `SplitHistory.IsBootstrapHistory.isComponentEstimate_axis` and
  `SplitHistory.IsBootstrapHistory.isComponentEstimate_grow`: from the active bound with error
  `e ≥ 0`, the component has an estimate with error `e`, the Boussinesq damping and the Euler
  forcing (all profiles with `P.Spec`, all data and budgets with the bundle, all bootstrap
  histories with `ν > 4 L₂`, where `L₂` is the support size of the modes).

## Relations

The equation along paths and the vanishing of the forcing beyond `2 S(t)` are
`SplitHistory.IsBootstrapHistory.solvesAlongPaths_weighted` and
`SplitHistory.IsSupportedHistory.weightedForcing_eq_zero` (`RemainderTendency.lean`). The
component estimate `SplitHistory.IsComponentEstimate` and the premise
`SplitHistory.IsInnerPremise` are defined in `InnerEstimate.lean`. The signs of the budgets are
in `BoussinesqBlowup/Boundary/Stability/BudgetNonneg.lean`.

`InnerComparisons.activeBounds` (`OnePointBounds.lean`) proves the active bounds.
`InnerBootstrap.lean` uses the three theorems for seven of the sixteen components of the inner
estimate.

## What stays open

The active bound is a hypothesis of the three theorems; `OnePointBounds.lean` proves it from the
comparisons. Nothing else.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.4-6.4.9 and 6.5,
  Appendix D.1.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
  (χ : ℝ → ℝ) (ν : ℝ)

/-- **The active bound of a one-point component** with weight `ρ`, index `i`, coupling `μ`,
budget `H` and domain `Ω`: at every time of `[0, T₀]` at which the bootstrap premise holds, at
every point of `Ω` with `|x| ≤ 2 S(t)`, `μ |weightedForcing| ≤ H + e`. -/
def IsActiveBound (ρ : ℝ^2 → ℝ) (i : Fin 3) (μ : ℝ) (H : ℝ^2 → ℝ → ℝ) (Ω : Set (ℝ^2))
    (e : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t → ∀ x ∈ Ω, ‖x‖ ≤ 2 * S.support t →
    μ * |S.weightedForcing P D χ ν ρ i x t| ≤ H x t + e

variable {S P D B χ ν}

/-- The general one-point estimate: the equation along paths with the Boussinesq damping and
the Euler forcing, and the forcing bound from the active bound, the vanishing of the forcing
beyond `2 S(t)` and a nonnegative budget. -/
private theorem onePoint_estimate {ν₂ δ : ℝ} (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (C : Certificates P D B) (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    {ρ : ℝ^2 → ℝ}
    (hρ : ∀ x ∈ quadrant, DifferentiableAt ℝ ρ x) (i : Fin 3) (c : Prop) {μ : ℝ}
    {H : ℝ^2 → ℝ → ℝ} (hH : ∀ t, ∀ x ∈ quadrant, 0 ≤ H x t) {e : ℝ} (he : 0 ≤ e)
    (hbound : S.IsActiveBound P D B χ ν ρ i μ H {x | x ∈ quadrant ∧ (c → ‖x‖ < ν / 2)} e) :
    (∀ ε, 0 < ε → ε ≤ S.horizon → SolvesAlongPaths {x | x ∈ quadrant ∧ (c → ‖x‖ < ν / 2)}
      (fun x _ ↦ -P.dampingCoefficient i ρ x) (S.weightedForcing P D χ ν ρ i)
      (fun x t ↦ (S.remainder t).component i x * ρ x) ε S.horizon) ∧
    ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t →
      ∀ x ∈ {x | x ∈ quadrant ∧ (c → ‖x‖ < ν / 2)},
        μ * |S.weightedForcing P D χ ν ρ i x t| ≤ H x t + e := by
  refine ⟨fun ε hε _ ↦ h.solvesAlongPaths_weighted hP C hν hν0 hρ i c
    (fun _ _ _ _ ↦ rfl) hε, fun t ht hp x hx ↦ ?_⟩
  by_cases hxS : ‖x‖ ≤ 2 * S.support t
  · exact hbound t ht hp x hx hxS
  · rw [h.toIsSupportedHistory.weightedForcing_eq_zero C.spaceTime hν hν0 ρ i ht hx.1.2
      (lt_of_not_ge hxS), abs_zero, mul_zero]
    linarith [hH t x hx.1]

/-- **The decaying-weight components of the inner estimate**: from the active bound of
`W₁ᵢ φᵢ` with error `e ≥ 0`, the component `EnergyComponent.decay i` has an estimate with error
`e`, the Boussinesq damping and the Euler forcing. This is the form in which the inner bootstrap
takes a component. Proof: the equation along the particle field holds for every bootstrap
history; on the active region the bound of the forcing is the hypothesis, and beyond `2 S(t)`
the forcing is zero and the budget is nonnegative. -/
theorem IsBootstrapHistory.isComponentEstimate_decay {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    (i : Fin 3) {e : ℝ} (he : 0 ≤ e)
    (hbound : S.IsActiveBound P D B χ ν (decayWeight i) i 1
      (P.componentBudget D B (.decay i)) (innerDomain ν (.decay i)) e) :
    S.IsComponentEstimate P B χ ν (.decay i) (P.componentDamping D B (.decay i))
      (S.weightedForcing P D χ ν (decayWeight i) i) e := by
  obtain ⟨hs, hb⟩ := onePoint_estimate h hP C hν hν0
    (fun x hx ↦ differentiableAt_decayWeight i hx) i (i = 2)
    (fun t x hx ↦ C.componentBudget_decay_nonneg i hx t) he hbound
  refine ⟨hs, fun t _ _ p _ ↦ sub_le_self _ he, fun t ht hp x hx ↦ ?_⟩
  simpa [EnergyComponent.scale] using hb t ht hp x hx

/-- **The axis component of the inner estimate**: from the active bound of `ω₁ φ₄` with the
coupling `√2/τ₁` and error `e ≥ 0`, the component `EnergyComponent.axis` has an estimate with
error `e`. Proof: as for `isComponentEstimate_decay`, on the whole quadrant. -/
theorem IsBootstrapHistory.isComponentEstimate_axis {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    {e : ℝ} (he : 0 ≤ e)
    (hbound : S.IsActiveBound P D B χ ν axisWeight 0 (√2 / holderCoupling)
      (P.componentBudget D B .axis) (innerDomain ν .axis) e) :
    S.IsComponentEstimate P B χ ν .axis (P.componentDamping D B .axis)
      (S.weightedForcing P D χ ν axisWeight 0) e := by
  have hdom : innerDomain ν .axis = {x | x ∈ quadrant ∧ (False → ‖x‖ < ν / 2)} := by
    ext x
    simp [innerDomain]
  rw [hdom] at hbound
  obtain ⟨hs, hb⟩ := onePoint_estimate h hP C hν hν0
    (fun x hx ↦ differentiableAt_axisWeight hx) 0 False
    (fun t x hx ↦ C.componentBudget_axis_nonneg hx t) he hbound
  refine ⟨fun ε hε hεT ↦ hdom ▸ hs ε hε hεT, fun t _ _ p _ ↦ sub_le_self _ he,
    fun t ht hp x hx ↦ ?_⟩
  exact hb t ht hp x (hdom ▸ hx)

/-- **The growing-weight components of the inner estimate**: from the active bound of
`W₁ᵢ φ_{g,i}` with the coupling `μ_{g,i}` and error `e ≥ 0`, the component
`EnergyComponent.grow i` has an estimate with error `e`. Proof: as for
`isComponentEstimate_decay`. -/
theorem IsBootstrapHistory.isComponentEstimate_grow {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    (i : Fin 3) {e : ℝ} (he : 0 ≤ e)
    (hbound : S.IsActiveBound P D B χ ν (growWeight i) i (growScale i)
      (P.componentBudget D B (.grow i)) (innerDomain ν (.grow i)) e) :
    S.IsComponentEstimate P B χ ν (.grow i) (P.componentDamping D B (.grow i))
      (S.weightedForcing P D χ ν (growWeight i) i) e := by
  obtain ⟨hs, hb⟩ := onePoint_estimate h hP C hν hν0
    (fun x hx ↦ differentiableAt_growWeight i hx) i (i = 2)
    (fun t x hx ↦ C.componentBudget_grow_nonneg i hx t) he hbound
  exact ⟨hs, fun t _ _ p _ ↦ sub_le_self _ he, fun t ht hp x hx ↦ hb t ht hp x hx⟩

end SplitHistory

end Euler.BoundaryBlowup
