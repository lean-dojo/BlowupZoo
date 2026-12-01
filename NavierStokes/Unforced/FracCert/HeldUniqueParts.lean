/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeldParts
public import NavierStokes.Unforced.FracCert.StFree

/-!
# Statements used for the uniqueness of held solutions

## Motivation

The uniqueness of held solutions and the linear solve work with differences of states.
This module states three facts about products and differences as propositions. It serves
the analogue with fractional dissipation of the step "a certificate gives a weak profile"
(question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

The difference of the quadratic terms of two fields is a sum of symmetric products
`symProduct u ∇u w ∇w = ½ ((∇w)u + (∇u)w)`, which must be in `L²` for the a priori bound
to apply. The equations hold up to gradient fields and the fractional power enters weakly,
so both notions must be stable under differences.

## Main results

The module has only definitions: three propositions.

* **definition** `Breakdown.SteadyCert.ProductSquareStatement`: for two second order
  fields `(u, Gu, Hu)` and `(w, Gw, Hw)` of the same class, `symProduct u Gu w Gw` is in
  `L²`.
* **definition** `Breakdown.SteadyCert.GradientDifferenceStatement`: if `Q` and `Q'` are
  gradient fields, so is `Q - Q'`.
* **definition** `Breakdown.SteadyCert.WeakPowerDifferenceStatement`: for `1 < α < 5/4`
  and second order fields `v`, `u` with weak fractional powers `P`, `R`, the field `P - R`
  is a weak fractional power of `v - u`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.StHeldParts` and
`NavierStokes.Unforced.FracCert.StFree`. The propositions are proved by
`Breakdown.SteadyCert.productSquare`, `Breakdown.SteadyCert.gradientDifference` and
`Breakdown.SteadyCert.weakPowerDifference`. `Breakdown.SteadyCert.heldUnique` and the
modules `NavierStokes.Unforced.FracCert.LinearSolve` and
`NavierStokes.Unforced.FracCert.LinearSolveCore` use them.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

def ProductSquareStatement : Prop :=
  ∀ (m : ℕ) (u : Space → Space) (Gu : Space → (Space →L[ℝ] Space))
    (Hu : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (w : Space → Space) (Gw : Space → (Space →L[ℝ] Space))
    (Hw : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m u Gu Hu →
    IsSecondOrderField m w Gw Hw → MemLp (symProduct u Gu w Gw) 2 volume

def GradientDifferenceStatement : Prop :=
  ∀ Q Q' : Space → Space, IsGradientField Q → IsGradientField Q' → IsGradientField (fun y => Q y - Q' y)

def WeakPowerDifferenceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P u : Space → Space) (K : Space → (Space →L[ℝ] Space))
    (L : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (R : Space → Space),
    IsSecondOrderField m v G H → IsSecondOrderField m u K L → IsWeakFractionalPower α v P →
    IsWeakFractionalPower α u R → IsWeakFractionalPower α (fun y => v y - u y) (fun y => P y - R y)

end SteadyCert

end Breakdown
