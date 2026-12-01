/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.Boussinesq.HalfPlane.LifeSpan
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetEvolution

/-!
# The well-posedness interface

## Motivation

Which form of local existence, uniqueness and continuation does the stability argument use?
The statement of this module is not a hypothesis of the theorems: it is proved (step 1 of the
outline, the local theory; question `bb-steps`).

## The idea

Chen and Hou cite local well-posedness of the Boussinesq system (Part I, Section 4.4.1, the
footnote to (4.47), citing Chae, Kim and Nam) and use it in the form of Part I, Lemma 4.7: for
admissible total data with `∂_x ω₀(0) ≠ 0` the normalized rescaled equations have a unique
classical solution, the symmetry, the compact support and the Hölder regularity of the total
fields propagate, and the solution continues as long as `∫₀ᵗ ‖∇u‖_∞ + ‖∇θ‖_∞` stays finite.
`WellPosedness` states this, together with the regularity in time that the energy estimates use:
the spatial derivatives of orders at most three and four are continuous in space and time
(`HasContinuousSpatialJetsOn`), the origin jets evolve by the jet equations
(`HasOriginJetEvolutionAt`), and the traces `ω_x(0)` and `θ_xx(0)` keep their initial values, so
that the dilation rate `c_l` is constant (the footnote to (2.10)). The life span
`lifeSpan T = [0, T)` and the continuation quantity are those of the half-plane system of
PDEAtlas (`Boussinesq.HalfPlane`).

The statement is separated from its proof: the stability theorems are proved from this
statement and from the bundle, and `wellPosedness` proves the statement from the local
well-posedness of the half-plane system.

## Main results

* `HasContinuousSpatialJetsOn`: the spatial derivatives of order at most three of the vorticity
  and at most four of the temperature are continuous in `(x, t)` (definition).
* `WellPosedness`: existence with the continuation criterion (`exists_solution`) and uniqueness
  among admissible solutions of the normalized class (`unique`) (definition).
* `exists_gt_mem_lifeSpan`: a time of a life span `[0, T)` has a later time in it (all `T`).

## Relations

`IsAdmissibleData`, `IsAdmissibleAt`, `IsNormalizedRescaledSolutionOn` and `HasInitialData` are
defined in `Interfaces/Statements.lean`; the jets at the origin and their evolution are of
PDEAtlas.

`WellPosedness/Existence.lean` proves the field `exists_solution` (`exists_normalizedSolution`)
and `WellPosedness/Uniqueness.lean` the field `unique` and the theorem `wellPosedness`.
`Stability/FiniteRankStability.lean` starts from `wellPosedness` (`exists_admissibleHistory`).

## What stays open

Nothing is assumed: `WellPosedness` is proved in `WellPosedness/Uniqueness.lean`. The interface
does not state continuous dependence on the data, nor that the life span is maximal.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set
open HalfPlane (lifeSpan continuationIntegral)
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- **Continuity in time of the spatial derivatives** on `ℝ² × I`: the spatial derivatives of
order at most three of the vorticity and at most four of the temperature are continuous in
`(x, t)`. Local well-posedness in `C^{k,α} × C^{k+1,α}`, `k ≥ 5`, gives this, and the continuity
of `E₄` (Part I, Lemmas A.1 and A.2) and of the functionals of `AdmitsSplitOn` need it. Mathlib's
derivatives are total, so this condition says nothing about existence of the derivatives; the
theorems that use it also assume that the slices are `C³` and `C⁴`. -/
structure HasContinuousSpatialJetsOn (sol : VorticityStreamFields) (I : Set ℝ) : Prop where
  /-- The spatial derivatives of the vorticity up to order three are continuous. -/
  vorticity : ∀ j ≤ 3, ContinuousOn
    (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ sol.vorticity y p.2) p.1) (univ ×ˢ I)
  /-- The spatial derivatives of the temperature up to order four are continuous. -/
  temperature : ∀ j ≤ 4, ContinuousOn
    (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ sol.temperature y p.2) p.1) (univ ×ˢ I)

/-- Local well-posedness and continuation of the normalized rescaled Boussinesq system in the
class of Part I, Lemma 4.7.

* Existence: admissible data with `k ≥ 5`, `α ∈ (0, 1)` and `∂_x ω₀(0) ≠ 0` have a solution on a
  life span `T ∈ (0, ∞]` in the normalized class (continuous rates, supports bounded uniformly on
  compact intervals of times) that stays admissible, whose spatial derivatives of orders at most
  three and four are continuous in space and time, whose origin jets evolve by the jet equations at
  positive times, and whose traces `ω_x(0, t)`, `θ_xx(0, t)` keep their initial values; if
  `T < ∞`, the continuation integral is infinite.
* Uniqueness: two admissible solutions in the normalized class from the same data agree on the
  closed upper half-plane at every common time. The supports bounded uniformly on compact time
  intervals are part of the class: the Lagrangian uniqueness argument needs uniform bounds of the
  vorticity, its gradient and its mass on compact time intervals, which joint regularity and
  compact support at each time alone do not give.

The interface does not state continuous dependence on the data, nor maximality of the life span:
it gives the continuation criterion (if `T < ∞` the continuation integral diverges), not that no
solution of the class exists on a longer interval. -/
structure WellPosedness : Prop where
  /-- Existence of an admissible solution with the continuation criterion. -/
  exists_solution : ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
    IsAdmissibleData k α ω₀ θ₀ → (∂[(0 : Fin 2)] ω₀) 0 ≠ 0 →
    ∃ (T : ℝ≥0∞) (sol : VorticityStreamFields) (cl cω cθ : ℝ → ℝ), 0 < T ∧
      IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T) ∧ HasInitialData sol ω₀ θ₀ ∧
      (∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t) ∧
      HasContinuousSpatialJetsOn sol (lifeSpan T) ∧
      (∀ t ∈ lifeSpan T, 0 < t → HasOriginJetEvolutionAt sol cl cω cθ t) ∧
      (∀ t ∈ lifeSpan T, vorticityXAtOrigin sol t = (∂[(0 : Fin 2)] ω₀) 0 ∧
        temperatureXXAtOrigin sol t =
          (∂[(0 : Fin 2)] (fun x ↦ (∂[(0 : Fin 2)] θ₀) x)) 0) ∧
      (T ≠ ⊤ → continuationIntegral sol T = ⊤)
  /-- Uniqueness among admissible solutions of the normalized class. -/
  unique : ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (T T' : ℝ≥0∞)
    (sol sol' : VorticityStreamFields) (cl cω cθ cl' cω' cθ' : ℝ → ℝ),
    5 ≤ k → 0 < α → α < 1 →
    IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan T) → HasInitialData sol ω₀ θ₀ →
    (∀ t ∈ lifeSpan T, IsAdmissibleAt k α sol t) →
    IsNormalizedRescaledSolutionOn sol' cl' cω' cθ' (lifeSpan T') → HasInitialData sol' ω₀ θ₀ →
    (∀ t ∈ lifeSpan T', IsAdmissibleAt k α sol' t) →
    ∀ t ∈ lifeSpan (min T T'), ∀ x : ℝ^2, 0 ≤ x 1 →
      sol.vorticity x t = sol'.vorticity x t ∧ sol.temperature x t = sol'.temperature x t

/-- A time of a life span `[0, T)` has a later time in the life span. Proof: there is a real number
between `t` and the end `T` of the life span. -/
theorem exists_gt_mem_lifeSpan {T : ℝ≥0∞} {t : ℝ} (ht : t ∈ lifeSpan T) :
    ∃ t' ∈ lifeSpan T, t < t' := by
  obtain ⟨ht0, htT⟩ := ht
  obtain ⟨r, -, htr, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.1 htT
  have htr' : t < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).1 htr
  exact ⟨r, ⟨ht0.trans htr'.le, hrT⟩, htr'⟩

end Boussinesq.BoundaryBlowup
