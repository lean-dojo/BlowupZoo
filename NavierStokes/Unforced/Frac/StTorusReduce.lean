/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusBasic
public import NavierStokes.Unforced.Frac.StTorusCoef
public import NavierStokes.Unforced.Torus.StatementsSmooth
public import PDE.Analysis.Complex.Definitions

/-!
# Three statements that reduce the fractional breakdown on the torus to an unbounded mild solution

## Motivation

The statement on the torus says that no global smooth solution with periodic velocity
exists. The construction gives a mild solution in the space `V` whose norm is unbounded.
Which statements connect the two? This module states them. It serves the analogue with
fractional dissipation of the last step of the torus chain (question `unforced`).

## The idea

A global smooth solution would be bounded in `V` on every compact time interval, if it were a
mild solution. Two statements make it one. A smooth solution with periodic velocity can be
replaced by one with the same datum whose pressure is periodic too. A smooth solution with
periodic velocity and pressure is a mild solution in `V` on every `[0, T]`. The third
statement is the goal of the construction: smooth, periodic, divergence-free data and a mild
solution on `[0, T)` from these data whose norm in `V` is unbounded. With the uniqueness of
mild solutions the two solutions would agree on `[0, T)`, which is impossible.

## Main results

The module has only definitions: three propositions with a parameter `α`.

* **definition** `Breakdown.Periodic.FracTorusSmoothIsMild`: if `(u, p)` is a global smooth
  solution of the fractional equation with viscosity one and `u(t)`, `p(t)` are periodic for
  `t ≥ 0`, then `t ↦ toV (u t)` is a mild solution on `[0, T]` for every `T > 0`.
* **definition** `Breakdown.Periodic.FracTorusDrift`: if `(u, p)` is such a solution from
  `u₀` with `u(t)` periodic for `t ≥ 0`, there is a solution `(u', p')` from `u₀` with
  `u'(t)` and `p'(t)` periodic for `t ≥ 0`.
* **definition** `Breakdown.Periodic.FracTorusBlowup`: there are a smooth, periodic,
  divergence-free `u₀`, a time `T > 0` and a mild solution `u` on `[0, T)` with
  `u(0) = toV u₀` such that `‖u(t)‖` is not bounded on `[0, T)`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StTorusBasic`,
`NavierStokes.Unforced.Frac.StTorusCoef` and `NavierStokes.Unforced.Torus.StatementsSmooth`.
The first two propositions are the goals of `NavierStokes.Unforced.Frac.TorusMildForm` and
`NavierStokes.Unforced.Frac.TorusDrift`; the third is the conclusion of
`Breakdown.Periodic.fracTorusBlowup_of_parts` in `NavierStokes.Unforced.Frac.TorusAssembly`.
`NavierStokes.Unforced.Frac.TorusFinal` combines the three with
`Breakdown.Periodic.FracTorusMildUniqueness`.

## What stays open

Nothing is proved here. `FracTorusBlowup` has no hypothesis in its statement, but the library
derives it only from a rotating profile, which Lean does not prove to exist.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def FracTorusSmoothIsMild (α : ℝ) : Prop :=
  ∀ (u₀ : Space → Space) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
    IsFractionalSolution α 1 u₀ u p → (∀ t ≥ 0, IsPeriodic (u t)) → (∀ t ≥ 0, IsPeriodic (p t)) →
      ∀ T : ℝ, 0 < T → IsFracTorusMildOnIcc α (fun t => toV (u t)) 0 T

def FracTorusDrift (α : ℝ) : Prop :=
  ∀ (u₀ : Space → Space) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
    IsFractionalSolution α 1 u₀ u p → (∀ t ≥ 0, IsPeriodic (u t)) →
      ∃ (u' : ℝ → Space → Space) (p' : ℝ → Space → ℝ), IsFractionalSolution α 1 u₀ u' p' ∧
        (∀ t ≥ 0, IsPeriodic (u' t)) ∧ ∀ t ≥ 0, IsPeriodic (p' t)

def FracTorusBlowup (α : ℝ) : Prop :=
  ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ IsPeriodic u₀ ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → V, u 0 = toV u₀ ∧ IsFracTorusMildOn α u 0 T ∧
      ¬ BddAbove ((fun t => ‖u t‖) '' Ico 0 T)

end Breakdown.Periodic
