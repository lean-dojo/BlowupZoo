/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerEstimate

/-!
# The scalar components of the inner estimate

## Motivation

Six components of the energy are numbers that depend on time only. In which form do they enter
the bootstrap, which is written for quantities that solve equations along paths with a damping
and a forcing? (step 4 of the Euler outline, the scalars of Part I (5.80); question `bb-steps`)

## The idea

The six scalar components of `E_{4,m}`, the four strain pairings `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`,
`c_ω(ω)`, `c_ω(η₁)` and the two jets `η_xy(0)`, `ω_xy(0)` of the perturbation (Part I (5.80)),
have no transport: they solve their ODEs along constant paths as soon as they are continuous on
`[0, T₀]` and have right time derivatives `G_k` at the times of `(0, T₀)`
(`SplitHistory.HasScalarEvolution`). With the Boussinesq dampings `d_k` the forcing is
`G_k + d_k s_k`, and the component estimate holds as soon as it is within the Boussinesq budget
plus the error under the bootstrap premise (`SplitHistory.IsScalarBound`). For 3D Euler the right
derivatives come from differentiating the pairings under the integral with the Euler tendency of
`W₁` and from the jet equations at the origin, with the 3D corrections (the divergence
`(C_l/r) φ_x` of the rescaled velocity in the integration by parts, the `r⁻⁴` term, the strain
response of the modes with the Euler coefficients); these are the analytic inputs of the scalars.

## Main results

* `SplitHistory.scalarValue` (definition): the `k`-th scalar of `E_{4,m}` along the history.
* `SplitHistory.HasScalarEvolution` (definition): continuity on `[0, T₀]` and right derivatives
  `G_k` at the times of `(0, T₀)`.
* `SplitHistory.IsScalarBound` (definition): the forcing `G_k + d_k s_k` is within the budget
  plus `e` at the times of the bootstrap premise; `SplitHistory.IsScalarBound.mono` for a
  larger error.
* `SplitHistory.isComponentEstimate_scalar`: from the evolution and the bound with error
  `e ≥ 0`, the component `EnergyComponent.scalar k` has an estimate with error `e`, the
  Boussinesq damping `d_k` and the forcing `G_k + d_k s_k` (all split histories with the two
  hypotheses).

## Relations

The component estimate `SplitHistory.IsComponentEstimate` and the premise
`SplitHistory.IsInnerPremise` are defined in `InnerEstimate.lean`; the dampings and budgets of
the scalars are those of the Boussinesq folder.

`StrainScalars.lean` and `JetScalars.lean` prove `SplitHistory.HasScalarEvolution`, and
`exists_hasScalarEvolution_isScalarBound` (`ScalarBounds.lean`) proves both predicates for
every bootstrap history above a threshold. `InnerBootstrap.lean` uses
`SplitHistory.isComponentEstimate_scalar` for six of the sixteen components.

## What stays open

Nothing is estimated in this module: the two predicates are hypotheses of
`SplitHistory.isComponentEstimate_scalar`, and `ScalarBounds.lean` proves them.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.78), (5.79), (5.80),
  Section 6.4.8 ("ODE estimates for η") and Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) {D : FiniteRankData} (B : Budgets D)
  (χ : ℝ → ℝ) (ν : ℝ)

/-- The `k`-th scalar of `E_{4,m}` along the history, `scalarFunctional (W₁(t), W(t)) k`. -/
def scalarValue (k : Fin 6) (t : ℝ) : ℝ :=
  scalarFunctional (S.remainder t) (S.perturbation P χ ν t) k

/-- **The evolution of the scalars**: each scalar of `E_{4,m}` is continuous on `[0, T₀]` and has
the right time derivative `G k t` at every `t ∈ (0, T₀)`. The values of `G` at `t = 0` and
`t = T₀` are not constrained: the equations along paths start at `ε > 0` and need no derivative at
the end of the horizon, and no endpoint ODE is claimed. -/
structure HasScalarEvolution (G : Fin 6 → ℝ → ℝ) : Prop where
  /-- Continuity on the horizon. -/
  continuousOn : ∀ k, ContinuousOn (S.scalarValue P χ ν k) (Icc 0 S.horizon)
  /-- Right derivatives at the interior times. -/
  hasDerivWithinAt : ∀ k, ∀ t ∈ Ioo 0 S.horizon,
    HasDerivWithinAt (S.scalarValue P χ ν k) (G k t) (Ici t) t

/-- **The bound of a scalar forcing** with error `e`: at every time of `[0, T₀]` at which the
bootstrap premise holds, `|G_k + d_k s_k| / μ_k ≤ b_k + e` with the Boussinesq damping `d_k` and
budget `b_k`. -/
def IsScalarBound (G : Fin 6 → ℝ → ℝ) (k : Fin 6) (e : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t →
    1 / scalarScale k * |G k t + P.scalarDamping B.strainDamping k * S.scalarValue P χ ν k t| ≤
      P.scalarBudget B.scalar k + e

variable {S P B χ ν}

/-- A scalar bound with error `e` holds with every larger error. -/
theorem IsScalarBound.mono {G : Fin 6 → ℝ → ℝ} {k : Fin 6} {e e' : ℝ}
    (h : S.IsScalarBound P B χ ν G k e) (he : e ≤ e') : S.IsScalarBound P B χ ν G k e' :=
  fun t ht hp ↦ (h t ht hp).trans (add_le_add le_rfl he)

/-- **The scalar components of the inner estimate**: from the evolution of the scalars and the
bound of their forcings with error `e ≥ 0`, the component `EnergyComponent.scalar k` has an
estimate with error `e`, the Boussinesq damping `d_k` and the forcing `G_k + d_k s_k`. This is
the form in which the inner bootstrap takes a scalar. Proof: a scalar solves its equation along
constant paths, since it has no transport. -/
theorem isComponentEstimate_scalar {G : Fin 6 → ℝ → ℝ} (hG : S.HasScalarEvolution P χ ν G)
    (k : Fin 6) {e : ℝ} (he : 0 ≤ e) (hbound : S.IsScalarBound P B χ ν G k e) :
    S.IsComponentEstimate P B χ ν (.scalar k) (P.componentDamping D B (.scalar k))
      (fun _ t ↦ G k t + P.scalarDamping B.strainDamping k * S.scalarValue P χ ν k t) e := by
  refine ⟨fun ε hε hεT ↦ ?_, fun t _ _ p _ ↦ sub_le_self _ he, fun t ht hp _ _ ↦ ?_⟩
  · refine SolvesAlongPaths.of_hasDerivWithinAt (fun _ _ ↦ (hG.continuousOn k).mono
      (Icc_subset_Icc_left hε.le)) fun _ _ s hs ↦ ?_
    have h := hG.hasDerivWithinAt k s ⟨hε.trans_le hs.1, hs.2⟩
    refine h.congr_deriv ?_
    simp only [FrozenProfile.componentDamping, EnergyComponent.value, scalarValue]
    ring
  · simpa [EnergyComponent.scale, FrozenProfile.componentBudget] using hbound t ht hp

end SplitHistory

end Euler.BoundaryBlowup
