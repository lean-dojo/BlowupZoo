/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.TransportComponents
public import BoussinesqBlowup.Boundary.Stability.StrainComponents
public import BoussinesqBlowup.Boundary.Stability.Characteristics

/-!
# The sixteen components of `E₄` along their characteristics

## Motivation

Does each of the sixteen components of the energy `E₄` solve an equation along characteristics,
with a damping and a forcing, as Lemma A.2 asks? This module puts the three groups of components
together, for every split of an admissible history (step 3 of the outline, the energy; question
`bb-steps`).

## The idea

Lemma A.2 for `E₄` (Part I, (5.121)-(5.122)) needs every component of the energy in
characteristic form on `[ε, T₀]` for every `ε ∈ (0, T₀]`, along every split of an admissible
history. The components are of three kinds. The ten transported components (seven weighted
norms, three Hölder seminorms) follow from the transport field and the modified system
(`SplitHistory.IsSplit.solvesAlongPaths_transport`). The four strain scalars follow from the
right derivatives of their pairings (`SplitHistory.IsSplit.solvesAlongPaths_strainRemainder`,
`SplitHistory.IsSplit.solvesAlongPaths_strainPerturbation`). The two Taylor scalars follow from
the jet equations at the origin (`SplitHistory.solvesAlongPaths_taylor`). A scalar does not
depend on a point, so its characteristics are constant paths and its equation is an ordinary
differential equation in time. This module is the distinction of the sixteen cases.

## Main results

* `SplitHistory.IsSplit.solvesAlongPaths`: every component of `E₄` solves its equation along the
  characteristics on `[ε, T₀]`, with the dampings `FrozenProfile.componentDamping` and the
  forcings `SplitHistory.componentForcing` of the bootstrap (all profiles with `P.Spec`, all
  finite-rank data and budgets with `Certificates P D B`, all splits of admissible histories,
  all horizons `T₀` in the life span and all `ε ∈ (0, T₀]`).

## Relations

The three groups are proved in `Stability/TransportComponents.lean`,
`Stability/StrainComponents.lean` and `Stability/Characteristics.lean`. The components are
`EnergyComponent` (`Analysis/EnergyBootstrap.lean`), the dampings are
`FrozenProfile.componentDamping` (`Stability/Bootstrap.lean`) and the forcings are
`SplitHistory.componentForcing` (`Stability/SplitHistory.lean`). The bootstrap
`SplitHistory.IsSplit.energy_lt` (`Stability/FiniteRankStability.lean`) uses the theorem as the
first hypothesis of `FrozenProfile.Spec.energy₄_lt_of_isBootstrapState`.

## What stays open

Nothing in this module. The equations take the hypotheses of the three groups: the bundle
`Certificates P D B` for the transported components and the strain scalars, and `P.Spec`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.78), (5.79),
  (5.103)-(5.106), Lemma 2.4 and Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped NNReal ENNReal

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {k : ℕ} {α : ℝ≥0}
  {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}

/-- **Every component of `E₄` solves its equation along the characteristics** on `[ε, T₀]`,
`ε ∈ (0, T₀]`, for every split of an admissible history, with the dampings
`FrozenProfile.componentDamping` and the forcings `SplitHistory.componentForcing` of the
bootstrap. This is the hypothesis of Lemma A.2 on the equations of the components; the
bootstrap `SplitHistory.IsSplit.energy_lt` uses it. Proof: by cases. The ten transported
components are `solvesAlongPaths_transport`, the scalars of index `0`, `1`, `3` are
`solvesAlongPaths_strainRemainder`, the scalar of index `2` is
`solvesAlongPaths_strainPerturbation`, and the two Taylor scalars are
`SplitHistory.solvesAlongPaths_taylor`. -/
theorem SplitHistory.IsSplit.solvesAlongPaths {S : SplitHistory P D} (hS : S.IsSplit)
    (hP : P.Spec) (C : Certificates P D B) (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ)
    (hT₀ : S.horizon ∈ lifeSpan T) {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ S.horizon)
    (c : EnergyComponent) :
    SolvesAlongPaths c.domain (P.componentDamping D B c) (S.componentForcing B c)
      (fun p t ↦ c.value (S.remainder t) (S.perturbation t) p) ε S.horizon := by
  cases c with
  | scalar l =>
    fin_cases l
    · exact hS.solvesAlongPaths_strainRemainder hP C h hT₀ hε 0 (Or.inl rfl)
    · exact hS.solvesAlongPaths_strainRemainder hP C h hT₀ hε 1 (Or.inr (Or.inl rfl))
    · exact hS.solvesAlongPaths_strainPerturbation hP C h hT₀ hε
    · exact hS.solvesAlongPaths_strainRemainder hP C h hT₀ hε 3 (Or.inr (Or.inr rfl))
    · exact S.solvesAlongPaths_taylor hP h hT₀ hε 4 (by decide)
    · exact S.solvesAlongPaths_taylor hP h hT₀ hε 5 (by decide)
  | decay i => exact hS.solvesAlongPaths_transport hP C h hT₀ hε hεT _ fun _ ↦ nofun
  | axis => exact hS.solvesAlongPaths_transport hP C h hT₀ hε hεT _ fun _ ↦ nofun
  | holder i => exact hS.solvesAlongPaths_transport hP C h hT₀ hε hεT _ fun _ ↦ nofun
  | grow i => exact hS.solvesAlongPaths_transport hP C h hT₀ hε hεT _ fun _ ↦ nofun

end Boussinesq.BoundaryBlowup
