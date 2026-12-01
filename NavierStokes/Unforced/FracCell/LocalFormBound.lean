/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StEnergyProof

/-!
# The local form of a cell against its matrix in the data: assembly of four identities

## Motivation

The bound for one cell compares a quadratic form in finitely many data with an integral
expression of the field. This module assembles the comparison for the local part of the cell
form: the energy, class, pair and linear terms. It serves the analogue with fractional
dissipation (question `unforced`), in the cell calculus.

## The idea

The matrix `localForm` has the block `energyForm - classForm + pairForm` on the data of the
field, and the rows of the actuators and of the pins off the diagonal. `CrossFormStatement`
evaluates it on a vector `(u, κ, ζ)`: the value of the diagonal block at `u` plus `linearTerm`.
The three other statements identify the values of `energyForm`, `classForm` and `pairForm` at
`u` with `energyTerm`, `classTerm` and `localPairForm` of the field that `u` represents. Their
sum is `localCellForm` by definition, so the inequality of `LocalFormBoundStatement` holds, with
equality.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.localFormBound_of`: if `EnergyFormStatement`,
  `ClassFormStatement`, `PairFormStatement` and `CrossFormStatement` hold, then
  `LocalFormBoundStatement` holds: for every cell box with bases, scalars and regular classes,
  every field of second order `(v, G, H)`, every data vector `u` that represents it and all
  `κ`, `ζ`, the value of `localForm` at `(u, κ, ζ)` is at most
  `localCellForm c K S Cl κ ζ v G H`.

The one private lemma splits the value of a quadratic form at `A - B + C`.

## Relations

The five statements are defined in `NavierStokes.Unforced.FracCell.StEnergyProof`, and
`Breakdown.CellCert.CellEnergy.Represents` in `NavierStokes.Unforced.FracCell.EnergyDefs`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` applies the theorem to the proofs of the
four hypotheses.

## What stays open

The four identities are hypotheses of this module; other modules prove them.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

private lemma quadFormValue_add_sub_add {D : Type} [Fintype D] (A B C : Matrix D D ℂ) (u : D → ℂ) :
    quadFormValue (A - B + C) u = quadFormValue A u - quadFormValue B u + quadFormValue C u := by
  unfold quadFormValue
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re]

theorem localFormBound_of (hE : EnergyFormStatement) (hC : ClassFormStatement) (hP : PairFormStatement)
    (hX : CrossFormStatement) : LocalFormBoundStatement := by
  intro α D _ _ k N c K B S Cl modes Q q I hm hQ hq hK hB hS hD hCl v G H hF u hR κ ζ
  have hset : EnergySetting α c K B S I v G H u :=
    ⟨hm, hQ, hq, hK, hB, hS, hF, hR, hD⟩
  rw [hX α c K B S Cl I v G H u hset κ ζ, quadFormValue_add_sub_add, hE α c K B S I v G H u hset,
    hC α c K B S Cl I v G H u hset hCl, hP α c K B S I v G H u hset]
  unfold CellScalars.localCellForm
  exact le_refl _

end Breakdown.CellCert.CellEnergy
