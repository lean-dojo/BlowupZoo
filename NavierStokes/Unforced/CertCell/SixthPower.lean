/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TripleSlice
public import NavierStokes.Unforced.CertCell.LineGradient
public import NavierStokes.Unforced.CertCell.ThreeHalves
public import NavierStokes.Unforced.CertCell.SmoothSixthPower
public import NavierStokes.Unforced.CertCell.SixthPowerWeak

/-!
# The Sobolev inequality for the sixth power in three dimensions, with the constant 4/3

The Sobolev inequality `‖w‖_{L⁶}² ≤ C ‖∇w‖_{L²}²` on `ℝ³` holds with `C = 4/3` for fields that have
only a weak gradient. `Breakdown.sixthPowerGradientBound_four_thirds` is
`SixthPowerGradientBound (4 / 3)`: if `IsWeakGradient w G` and `∫ ‖w‖⁶`, `∫ matSq G` are finite,
then `(∫ ‖w‖⁶)^(1/3) ≤ (4/3) ∫ matSq G`. It closes a chain of five steps, from the line bound and
the slice inequality to smooth fields and then to weak gradients.
`Breakdown.CertCell.velocitySixthIntegral_closed` and eight further modules use it.

## Motivation

Several steps of the cell layer need the sixth power of the velocity of a perturbation to be
integrable, with a bound by the energy of its gradient. This is the Sobolev inequality
`‖w‖_{L⁶}² ≤ C ‖∇w‖_{L²}²` on `ℝ³`, with an explicit constant, for fields that have only a
weak gradient. This module closes the chain of lemmas that proves it with `C = 4/3`. It
serves the cell layer (question `unforced`).

## The idea

The proof follows the classical route of Gagliardo and Nirenberg. A compactly supported
function is bounded at each point by half the integral of its derivative along each
coordinate line (`LineGradientBound`). The inequality of Loomis and Whitney for three
functions of two variables each (`TripleSliceBound`) turns the three line bounds into
`‖u‖_{L^{3/2}} ≤ ‖∇u‖_{L¹} / (2 √3)` (`ThreeHalvesGradientBound`). Applied to `u = |w|⁴`, with
the Cauchy-Schwarz inequality, this gives the sixth power bound with the constant `4/3` for
continuously differentiable fields with compact support (`SmoothSixthPowerBound`). A cutoff
and a mollification extend it to fields with a weak gradient (`SixthPowerGradientBound`).

## Main results

* **general lemma** `Breakdown.sixthPowerGradientBound_four_thirds`: the proposition
  `SixthPowerGradientBound (4 / 3)`. For every field `w` on `ℝ³` with a weak gradient `G`
  (`IsWeakGradient w G`) such that `∫ ‖w‖⁶` and `∫ matSq G` are finite,
  `(∫ ‖w‖⁶)^(1/3) ≤ (4/3) ∫ matSq G`, where `matSq G` is the sum of the squares of the nine
  entries of `G`.

## Relations

The five propositions are defined in `NavierStokes.Unforced.CertCell.SixthPowerStatements`.
The steps are `Breakdown.tripleSliceBound` (`NavierStokes.Unforced.CertCell.TripleSlice`),
`Breakdown.lineGradientBound` (`NavierStokes.Unforced.CertCell.LineGradient`),
`Breakdown.threeHalvesGradientBound_of` (`NavierStokes.Unforced.CertCell.ThreeHalves`),
`Breakdown.smoothSixthPowerBound_of` (`NavierStokes.Unforced.CertCell.SmoothSixthPower`) and
`Breakdown.sixthPowerGradientBound_of` (`NavierStokes.Unforced.CertCell.SixthPowerWeak`). The
theorem is used by `Breakdown.CertCell.velocitySixthIntegral_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and by nine further modules, among them
`NavierStokes.Unforced.CertCell.AssemblyBandIntegrable`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` and
`NavierStokes.Unforced.CellReduction.CubicWeightProduct`.

## What stays open

Nothing: the inequality is proved without hypotheses. The constant `4/3` is the one that this
proof gives; the module does not claim that it is optimal.
-/

@[expose] public section

namespace Breakdown

/-- The Sobolev inequality for the sixth power on `ℝ³` holds with the constant `4/3`. For every
field `w` with a weak gradient `G` such that `∫ ‖w‖⁶` and `∫ matSq G` are finite,
`(∫ ‖w‖⁶)^(1/3) ≤ (4/3) ∫ matSq G`. The proof composes the five steps: `sixthPowerGradientBound_of`
applied to `smoothSixthPowerBound_of`, which is applied to `threeHalvesGradientBound_of
tripleSliceBound lineGradientBound`. -/
theorem sixthPowerGradientBound_four_thirds : SixthPowerGradientBound (4 / 3) :=
  sixthPowerGradientBound_of (by norm_num)
    (smoothSixthPowerBound_of (threeHalvesGradientBound_of tripleSliceBound lineGradientBound))

end Breakdown
