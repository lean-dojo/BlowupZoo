/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldLimitParts
public import NavierStokes.Unforced.FracCert.StFree

/-!
# Statements of the parts of the weak limit of held solutions

## Motivation

The weak limit of held solutions along a sequence of parameters is proved in several
steps: uniform bounds, extraction of weak limits, and the passage of each defining
property of a state to the limit. This module states each step as a proposition. It
serves the analogue with fractional dissipation of the step "a certificate gives a weak
profile" (question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

Throughout, `pₙ → q` in the box, the held solutions `(uₙ, Gₙ, Hₙ, Pₙ, κₙ)` have size at
most `R`, and "weakly" means convergence of the pairing with every field in `L²`. The
fields `uₙ` are in `L⁶` only, so their weak limit is taken in the form `|y|⁻¹ uₙ → w₀`,
which Hardy's inequality bounds in `L²`; the limit field is `|y| w₀`. The limit statements
say that the weak limits of the gradients, of the second derivatives, of the fractional
powers and of the drift fields are the corresponding objects of `|y| w₀`, and that the
residual of the limit state is orthogonal to solenoidal fields.

## Main results

The module has only definitions: eight propositions.

* **definition** `Breakdown.SteadyCert.HeldUniformBoundStatement`: for a certificate and
  every `R` there is `B` with `l2Norm P ≤ B` and `l2Norm (driftField …) ≤ B` for all held
  solutions of size at most `R` at parameters of the box.
* **definition** `Breakdown.SteadyCert.SecondOrderWeakLimitStatement`: if second order
  fields have `∫ |Gₙ|²` and `∫ |Hₙ|²` bounded and `Gₙ`, `Hₙ`, `|y|⁻¹ uₙ` converge weakly to
  `G₀`, `H₀`, `w₀` in `L²`, then `(|y| w₀, G₀, H₀)` is a second order field.
* **definition** `Breakdown.SteadyCert.WeakPowerLimitStatement`: if `Pₙ` is a weak
  fractional power of `uₙ` and `|y|⁻¹ uₙ`, `Pₙ` converge weakly to `w₀`, `P₀` in `L²`, then
  `P₀` is a weak fractional power of `|y| w₀`.
* **definition** `Breakdown.SteadyCert.DriftWeakLimitStatement`: if moreover the rotation
  rates converge and the drift fields converge weakly to some `D₀` in `L²`, then the drift
  field of the limit is in `L²`.
* **definition** `Breakdown.SteadyCert.HeldResidualLimitStatement`: if the limit is a
  state of the linear problem at `q` and all these weak convergences hold with
  `κₙ → κ₀`, then the residual of the limit with `κ₀` is orthogonal to every solenoidal
  `L²` field.
* **definition** `Breakdown.SteadyCert.HeldLimitClosureStatement`: under the same weak
  convergences, with limits in `L²`, the tuple `(|y| w₀, G₀, H₀, P₀)` is a state of the
  linear problem at `q` and its residual with `κ₀` is orthogonal to every solenoidal `L²`
  field.
* **definition** `Breakdown.SteadyCert.HeldLimitIdentifyStatement`: with the bounds
  `‖Pₙ‖ ≤ B`, `‖driftField …‖ ≤ B` and `κₙ → κ₀` there are a subsequence and a state at `q`
  such that the columns of `Gₙ` and the fields `Δuₙ` converge weakly and the residual of
  the limit is orthogonal to solenoidal fields.
* **definition** `Breakdown.SteadyCert.HeldBoundedLimitStatement`: the same with the
  conclusions of `HeldStateLimitStatement`: lower semicontinuous energy and weak
  convergence of the gradients against square integrable fields of matrices.

## Relations

The module imports `NavierStokes.Unforced.FracCert.HeldLimitParts`
(`Breakdown.SteadyCert.FracCertData.heldResidual`) and
`NavierStokes.Unforced.FracCert.StFree`. The propositions are proved in
`NavierStokes.Unforced.FracCert.HeldStateLimitBBound`,
`NavierStokes.Unforced.FracCert.SecondOrderWeakLimit`,
`NavierStokes.Unforced.FracCert.WeakPowerLimit`,
`NavierStokes.Unforced.FracCert.DriftWeakLimit`,
`NavierStokes.Unforced.FracCert.HeldResidualLimit`,
`NavierStokes.Unforced.FracCert.HeldStateLimitBExtract` and
`NavierStokes.Unforced.FracCert.HeldStateLimitB`, and composed in
`NavierStokes.Unforced.FracCert.HeldStateLimitBExports`.

## What stays open

Nothing is proved here: the module has definitions only. The folder proves all eight
propositions.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

def HeldUniformBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d → ∀ R : ℝ, ∃ B : ℝ,
    ∀ p ∈ box d.radius, ∀ u G H P κ, d.IsHeldSolution α p u G H P κ → d.size G H κ ≤ R →
      l2Norm P ≤ B ∧ l2Norm (driftField α (d.rotationRate p) u G) ≤ B

def HeldBoundedLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℕ → Space → Space) (κ : ℕ → Fin k → ℝ)
        (R B : ℝ) (κ₀ : Fin k → ℝ), (∀ n, d.IsHeldSolution α (p n) (u n) (G n) (H n) (P n) (κ n)) →
        (∀ n, d.size (G n) (H n) (κ n) ≤ R) →
        (∀ n, l2Norm (P n) ≤ B ∧ l2Norm (driftField α (d.rotationRate (p n)) (u n) (G n)) ≤ B) →
        Filter.Tendsto κ Filter.atTop (nhds κ₀) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ G₀ H₀ P₀, d.IsLinearState α q u₀ G₀ H₀ P₀ ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, d.energy G₀ H₀ ≤ d.energy (G (φ n)) (H (φ n)) + ε) ∧
          (∀ E : Space → (Space →L[ℝ] Space), AEStronglyMeasurable E volume →
            Integrable (fun y => entrySq (E y)) →
            Filter.Tendsto (fun n => ∫ y, entryInner (G (φ n) y) (E y)) Filter.atTop
              (nhds (∫ y, entryInner (G₀ y) (E y)))) ∧
          ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
            ∫ y, inner ℝ (d.heldResidual α q u₀ G₀ H₀ P₀ κ₀ y) (ζ y) = 0

def HeldLimitIdentifyStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℕ → Space → Space) (κ : ℕ → Fin k → ℝ)
        (R B : ℝ) (κ₀ : Fin k → ℝ), (∀ n, d.IsHeldSolution α (p n) (u n) (G n) (H n) (P n) (κ n)) →
        (∀ n, d.size (G n) (H n) (κ n) ≤ R) →
        (∀ n, l2Norm (P n) ≤ B ∧ l2Norm (driftField α (d.rotationRate (p n)) (u n) (G n)) ≤ B) →
        Filter.Tendsto κ Filter.atTop (nhds κ₀) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ G₀ H₀ P₀, d.IsLinearState α q u₀ G₀ H₀ P₀ ∧
          (∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
            Filter.Tendsto (fun n => ∫ y, inner ℝ (G (φ n) y (unitVector i)) (g y)) Filter.atTop
              (nhds (∫ y, inner ℝ (G₀ y (unitVector i)) (g y)))) ∧
          (∀ g : Space → Space, MemLp g 2 volume →
            Filter.Tendsto (fun n => ∫ y, inner ℝ (secondTrace (H (φ n) y)) (g y)) Filter.atTop
              (nhds (∫ y, inner ℝ (secondTrace (H₀ y)) (g y)))) ∧
          ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
            ∫ y, inner ℝ (d.heldResidual α q u₀ G₀ H₀ P₀ κ₀ y) (ζ y) = 0

def HeldLimitClosureStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℕ → Space → Space) (κ : ℕ → Fin k → ℝ)
        (R B : ℝ) (κ₀ : Fin k → ℝ), (∀ n, d.IsHeldSolution α (p n) (u n) (G n) (H n) (P n) (κ n)) →
        (∀ n, d.size (G n) (H n) (κ n) ≤ R) →
        (∀ n, l2Norm (P n) ≤ B ∧ l2Norm (driftField α (d.rotationRate (p n)) (u n) (G n)) ≤ B) →
        Filter.Tendsto κ Filter.atTop (nhds κ₀) →
      ∀ (w₀ : Space → Space) (G₀ : Space → (Space →L[ℝ] Space))
        (H₀ : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P₀ D₀ : Space → Space),
        AEStronglyMeasurable G₀ volume → AEStronglyMeasurable H₀ volume →
        (∀ i : Fin 3, MemLp (fun y => G₀ y (unitVector i)) 2 volume) →
        (∀ i j : Fin 3, MemLp (fun y => H₀ y (unitVector i) (unitVector j)) 2 volume) →
        MemLp w₀ 2 volume → MemLp P₀ 2 volume → MemLp D₀ 2 volume →
        (∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (G n y (unitVector i)) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (G₀ y (unitVector i)) (g y)))) →
        (∀ i j : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (H n y (unitVector i) (unitVector j)) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (H₀ y (unitVector i) (unitVector j)) (g y)))) →
        (∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (w₀ y) (g y)))) →
        (∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (P n y) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (P₀ y) (g y)))) →
        (∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (driftField α (d.rotationRate (p n)) (u n) (G n) y) (g y))
            Filter.atTop (nhds (∫ y, inner ℝ (D₀ y) (g y)))) →
        d.IsLinearState α q (fun y => ‖y‖ • w₀ y) G₀ H₀ P₀ ∧
          ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
            ∫ y, inner ℝ (d.heldResidual α q (fun y => ‖y‖ • w₀ y) G₀ H₀ P₀ κ₀ y) (ζ y) = 0

def SecondOrderWeakLimitStatement : Prop :=
  ∀ (m : ℕ) (K : ℝ) (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
    (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (w₀ : Space → Space) (G₀ : Space → (Space →L[ℝ] Space))
    (H₀ : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    (∀ n, IsSecondOrderField m (u n) (G n) (H n)) → (∀ n, ∫ y, entrySq (G n y) ≤ K) →
    (∀ n, ∫ y, fullSecondSq (H n y) ≤ K) → AEStronglyMeasurable G₀ volume → AEStronglyMeasurable H₀ volume →
    MemLp w₀ 2 volume → (∀ i : Fin 3, MemLp (fun y => G₀ y (unitVector i)) 2 volume) →
    (∀ i j : Fin 3, MemLp (fun y => H₀ y (unitVector i) (unitVector j)) 2 volume) →
    (∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (G n y (unitVector i)) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (G₀ y (unitVector i)) (g y)))) →
    (∀ i j : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (H n y (unitVector i) (unitVector j)) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (H₀ y (unitVector i) (unitVector j)) (g y)))) →
    (∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (w₀ y) (g y)))) →
    IsSecondOrderField m (fun y => ‖y‖ • w₀ y) G₀ H₀

def WeakPowerLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (u P : ℕ → Space → Space) (w₀ P₀ : Space → Space),
    (∀ n, IsWeakFractionalPower α (u n) (P n)) → (∀ n, MemLp (fun y => ‖y‖⁻¹ • u n y) 2 volume) →
    MemLp w₀ 2 volume → MemLp P₀ 2 volume →
    (∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (w₀ y) (g y)))) →
    (∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (P n y) (g y)) Filter.atTop (nhds (∫ y, inner ℝ (P₀ y) (g y)))) →
    IsWeakFractionalPower α (fun y => ‖y‖ • w₀ y) P₀

def DriftWeakLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (m : ℕ) (a : ℕ → ℝ) (a₀ : ℝ) (u : ℕ → Space → Space)
    (G : ℕ → Space → (Space →L[ℝ] Space)) (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (w₀ : Space → Space) (G₀ : Space → (Space →L[ℝ] Space)) (H₀ : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (D₀ : Space → Space), Filter.Tendsto a Filter.atTop (nhds a₀) →
    (∀ n, IsSecondOrderField m (u n) (G n) (H n)) → IsSecondOrderField m (fun y => ‖y‖ • w₀ y) G₀ H₀ →
    (∀ n, MemLp (driftField α (a n) (u n) (G n)) 2 volume) → (∀ n, MemLp (fun y => ‖y‖⁻¹ • u n y) 2 volume) →
    MemLp D₀ 2 volume →
    (∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (G n y (unitVector i)) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (G₀ y (unitVector i)) (g y)))) →
    (∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (w₀ y) (g y)))) →
    (∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (driftField α (a n) (u n) (G n) y) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (D₀ y) (g y)))) →
    MemLp (driftField α a₀ (fun y => ‖y‖ • w₀ y) G₀) 2 volume

def HeldResidualLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℕ → Space → Space) (κ : ℕ → Fin k → ℝ)
        (R B : ℝ) (κ₀ : Fin k → ℝ), (∀ n, d.IsHeldSolution α (p n) (u n) (G n) (H n) (P n) (κ n)) →
        (∀ n, d.size (G n) (H n) (κ n) ≤ R) →
        (∀ n, l2Norm (P n) ≤ B ∧ l2Norm (driftField α (d.rotationRate (p n)) (u n) (G n)) ≤ B) →
        Filter.Tendsto κ Filter.atTop (nhds κ₀) →
      ∀ (w₀ : Space → Space) (G₀ : Space → (Space →L[ℝ] Space))
        (H₀ : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P₀ D₀ : Space → Space),
        d.IsLinearState α q (fun y => ‖y‖ • w₀ y) G₀ H₀ P₀ → MemLp D₀ 2 volume →
        (∀ i : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (G n y (unitVector i)) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (G₀ y (unitVector i)) (g y)))) →
        (∀ i j : Fin 3, ∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (H n y (unitVector i) (unitVector j)) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (H₀ y (unitVector i) (unitVector j)) (g y)))) →
        (∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (w₀ y) (g y)))) →
        (∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (P n y) (g y)) Filter.atTop
            (nhds (∫ y, inner ℝ (P₀ y) (g y)))) →
        (∀ g : Space → Space, MemLp g 2 volume →
          Filter.Tendsto (fun n => ∫ y, inner ℝ (driftField α (d.rotationRate (p n)) (u n) (G n) y) (g y))
            Filter.atTop (nhds (∫ y, inner ℝ (D₀ y) (g y)))) →
        ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
          ∫ y, inner ℝ (d.heldResidual α q (fun y => ‖y‖ • w₀ y) G₀ H₀ P₀ κ₀ y) (ζ y) = 0

end SteadyCert

end Breakdown
