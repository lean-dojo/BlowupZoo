/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.CouplingStatements
public import PDE.Analysis.Scalar.Inequalities

/-!
# The inequality behind the global leaf of the tree

In the finite problem of the cell layer, free variables `ζ` replace the pairings of the pin fields
with the perturbation, at the price of one inequality. `Breakdown.CertCell.Coupling.globalLeaf`
proves it from `2ab − a²/t ≤ t b²`: for `tw > 0` and real vectors `ℓ`, `h`, `κ`, `ζ`, `Σ (κᵢ ℓᵢ + 2
ζᵢ hᵢ) − Σ ζᵢ²/tw − cw Σ κᵢ² ≤ Σ κᵢ ℓᵢ + tw Σ hᵢ² − cw Σ κᵢ²`.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` passes it to
`Breakdown.CertCell.Assembly.initialStateHolds_of_split`.

## Motivation

The form of the cell layer contains the pairings of the pin fields with the gradient of the
perturbation, with a weight. In the finite problem these pairings are replaced by free
variables `ζ`. The price is one elementary inequality between the two expressions. This
module proves it. It serves the initial state bound of the cell layer (question `unforced`).

## The idea

For `t > 0` and real `a`, `b`: `2ab − a²/t ≤ t b²`, since the difference is `(tb − a)²/t`. Apply
this with `a = ζᵢ`, `b = hᵢ` and sum over `i`. The terms `κᵢ ℓᵢ` and `cw Σ κᵢ²` are the same on
both sides.

## Main results

* **general lemma** `Breakdown.CertCell.Coupling.globalLeaf`: the proposition `GlobalLeafHolds`: for
  `tw > 0` and real vectors `ℓ`, `h`, `κ`, `ζ` of length `k`,
  `Σ (κᵢ ℓᵢ + 2 ζᵢ hᵢ) − Σ ζᵢ²/tw − cw Σ κᵢ² ≤ Σ κᵢ ℓᵢ + tw Σ hᵢ² − cw Σ κᵢ²`.

The module has one private lemma, the inequality for one pair `a`, `b`.

## Relations

`Breakdown.CertCell.Coupling.GlobalLeafHolds` is defined in
`NavierStokes.Unforced.CertCell.CouplingStatements`. `Breakdown.CertCell.initialState_closed`
(`NavierStokes.Unforced.CertCell.CellLayerPartStages`) passes `globalLeaf` to
`Breakdown.CertCell.Assembly.initialStateHolds_of_split`
(`NavierStokes.Unforced.CertCell.AssemblyLinkInitial`), where `h` is the vector of the pin
values and `tw` the pin weight.

## What stays open

Nothing: the inequality is proved for all real numbers as stated.
-/

open PDE.Analysis

@[expose] public section

namespace Breakdown

namespace CertCell

namespace Coupling

/-- The proposition `GlobalLeafHolds`. For `tw > 0` and real vectors `ℓ`, `h`, `κ`, `ζ` of length
`k`, `Σ (κᵢ ℓᵢ + 2 ζᵢ hᵢ) − Σ ζᵢ²/tw − cw Σ κᵢ² ≤ Σ κᵢ ℓᵢ + tw Σ hᵢ² − cw Σ κᵢ²`. -/
theorem globalLeaf : GlobalLeafHolds := by
  intro k tw cw ℓ h κ ζ htw
  have hs : ∑ i, (2 * ζ i * h i - ζ i ^ 2 / tw) ≤ ∑ i, tw * h i ^ 2 :=
    Finset.sum_le_sum fun i _ => two_mul_sub_sq_div_le htw
  rw [Finset.sum_sub_distrib] at hs
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum] at hs
  linarith

end Coupling

end CertCell

end Breakdown
