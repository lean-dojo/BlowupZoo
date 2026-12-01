/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.Linearization
import BoussinesqBlowup.Boundary.FiniteRank.Operator

/-!
# Second-order vanishing of the perturbation along well-posed solutions

## Motivation

Why does the perturbation of the profile vanish to second order at the origin at every time,
and not only at the initial time? (step 1 of the outline, the local theory: the traces at the
origin are conserved; question `bb-steps`)

## The idea

The solutions of `WellPosedness.exists_solution` keep the traces `ω_x(0)` and `θ_xx(0)` of their
data: this is what the normalization (2.9) is chosen for. If the data have the traces of the
profile, the perturbation `W(t) = (ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)` therefore has no linear part at
the origin at any time, and it vanishes to second order there at every time of the life span,
Part I (2.22). The order of vanishing at one time, from equal traces and the symmetry, is
`FrozenProfile.Spec.vanishesToOrder_perturbation`.

## Main results

* `FrozenProfile.Spec.vanishesToOrder_perturbation_of_traces`: every component of the
  perturbation is `O(|x|²)` at the origin at every time of `[0, T)` (all solutions that are
  admissible of order `k ≥ 2` at every time, keep the traces of their data, and whose data have
  the traces of the profile).

## Relations

The statement at one time is `FrozenProfile.Spec.vanishesToOrder_perturbation` of
`Stability/Linearization.lean`. The perturbation `perturbation` and `IsAdmissibleAt` are defined
in `Interfaces/Statements.lean`, the order of vanishing `VanishesToOrder` in
`Interfaces/Perturbation.lean`; `originLimit_eq` and `contDiff_partialDeriv` are from
`FiniteRank/Operator.lean`.

`Stability/StrainRegularity.lean` uses the theorem for the solutions of the local theory.

## What stays open

The conservation of the traces and the equality of the traces of the data with those of the
profile are hypotheses of the theorem. The first is part of `WellPosedness.exists_solution`.
-/

@[expose] public section

noncomputable section

open Set
open scoped NNReal ENNReal

namespace Boussinesq.BoundaryBlowup

open HalfPlane (lifeSpan)

set_option linter.missingDocs true

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- **Part I (2.22) along a solution with conserved traces**: if a solution is admissible of
order `k ≥ 2` at every time of `[0, T)`, keeps the traces `ω_x(0)`, `θ_xx(0)` of its data, and the
data have the traces of the profile, then every component of the perturbation is `O(|x|²)` at the
origin at every time of `[0, T)`. The estimates near the origin of the later steps start from
it. Proof: at each time the traces of the solution are those of the profile, and
`vanishesToOrder_perturbation` applies to the slice, which is regular and symmetric because it
is admissible. -/
theorem vanishesToOrder_perturbation_of_traces {k : ℕ} {α : ℝ≥0} {sol : VorticityStreamFields}
    {T : ℝ≥0∞} {ω₀ θ₀ : ℝ^2 → ℝ} (hk : 2 ≤ k)
    (hadm : ∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t)
    (htrace : ∀ t ∈ lifeSpan T, vorticityXAtOrigin sol t = (∂[(0 : Fin 2)] ω₀) 0 ∧
      temperatureXXAtOrigin sol t = (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] θ₀) x)) 0)
    (hω₀ : (∂[(0 : Fin 2)] ω₀) 0 = xDerivAtOrigin P.vorticity)
    (hθ₀ : (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] θ₀) x)) 0 = xxDerivAtOrigin P.temperature) :
    ∀ t ∈ lifeSpan T, ∀ j : Fin 3, VanishesToOrder 2 ((perturbation P sol t).component j) := by
  intro t ht j
  have hadmt := hadm t ht
  have hω : ContDiff ℝ k (fun y ↦ sol.vorticity y t) := hadmt.vorticity_holder.1
  have hθ : ContDiff ℝ (k + 1) (fun y ↦ sol.temperature y t) := hadmt.temperature_holder.1
  have hω1 : ContDiff ℝ (0 + 1) (fun y ↦ sol.vorticity y t) :=
    hω.of_le (by exact_mod_cast (show 0 + 1 ≤ k by omega))
  have hθ2 : ContDiff ℝ (0 + 1) (∂[(0 : Fin 2)] (fun y ↦ sol.temperature y t)) :=
    contDiff_partialDeriv (hθ.of_le (by exact_mod_cast (show 0 + 1 + 1 ≤ k + 1 by omega))) 0
  refine hP.vanishesToOrder_perturbation
    (hω.of_le (by exact_mod_cast hk)).contDiffOn
    (hθ.of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))).contDiffOn hadmt.symmetric ?_ ?_ j
  · rw [xDerivAtOrigin, originLimit_eq (contDiff_partialDeriv hω1 0).continuous.continuousAt,
      ← hω₀, ← (htrace t ht).1]
    rfl
  · rw [xxDerivAtOrigin, originLimit_eq (contDiff_partialDeriv hθ2 0).continuous.continuousAt,
      ← hθ₀, ← (htrace t ht).2]
    rfl

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
