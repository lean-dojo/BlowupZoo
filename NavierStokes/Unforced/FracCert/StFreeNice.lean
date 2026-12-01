/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StFree
public import NavierStokes.Unforced.Frac.StRealize
public import PDE.Analysis.Complex.Definitions

/-!
# Statements: the free problem for nice right sides, and their density

## Motivation

The free linear problem of the steady certificate is solved in two steps: for right sides
that are nice fields, and then for all right sides by density. This module states the two
steps. It serves the step "a certificate gives a weak rotating profile" of the analogue with
fractional dissipation (question `unforced`); the cell chain reaches the module too.

## The idea

A nice field is the inverse Fourier transform of a nice symbol: smooth, with compact support,
zero near the origin, with the symmetry of a real field and orthogonal to `ξ`. For such a
right side the free equation can be solved on the Fourier side by an explicit symbol. Nice
fields of the symmetry class approximate every divergence-free field of `L²` of that class.

## Main results

The module has definitions only.

* **definition** `Breakdown.SteadyCert.FreeExistsNiceStatement`: for `1 < α < 5/4`, every rate
  `a`, every `m` and every nice symbol `s` whose field is of the symmetry class, there are a
  field of second order `(v, G, H)` and a weak fractional power `P` of `v`, with the drift in
  `L²`, such that `drift v + P = niceField s` almost everywhere.
* **definition** `Breakdown.SteadyCert.NiceClassDenseStatement`: for every divergence-free `F`
  in `L²` of the symmetry class and every `ε > 0` there is a nice symbol `s` whose field is of
  the symmetry class with `∫ |F - niceField s|² < ε`.

## Relations

The module uses `NavierStokes.Unforced.FracCert.StFree` and the nice symbols of
`NavierStokes.Unforced.Frac.StRealize`. The propositions are proved in
`NavierStokes.Unforced.FracCert.FreeNice` and `NavierStokes.Unforced.FracCert.NiceClassDense`,
and `Breakdown.SteadyCert.freeExists_of` of `NavierStokes.Unforced.FracCert.FreeExists` uses
both.

## What stays open

Nothing is claimed here: the module only states two propositions.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def FreeExistsNiceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (s : Space → Coef), Freq.IsNiceSymbol s →
    IsClassField m (Freq.niceField s) →
    ∃ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
      (P : Space → Space), IsSecondOrderField m v G H ∧ IsWeakFractionalPower α v P ∧
      MemLp (driftField α a v G) 2 volume ∧ ∀ᵐ y ∂volume, driftField α a v G y + P y = Freq.niceField s y

def NiceClassDenseStatement : Prop :=
  ∀ (m : ℕ) (F : Space → Space), IsSolenoidalL2 F → IsClassField m F → ∀ ε : ℝ, 0 < ε →
    ∃ s : Space → Coef, Freq.IsNiceSymbol s ∧ IsClassField m (Freq.niceField s) ∧
      ∫ y, ‖F y - Freq.niceField s y‖ ^ 2 < ε

end SteadyCert

end Breakdown
