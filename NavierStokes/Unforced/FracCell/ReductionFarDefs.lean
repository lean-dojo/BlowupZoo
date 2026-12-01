/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshDefs
public import NavierStokes.Unforced.FracCell.ReductionPointwiseDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Statements: three conditions of the far majorant of a cell

## Motivation

The bound of one cell of the fractional cell system treats the coefficients of high polynomial
degree of a perturbation, the far part, through a majorant (`IsFarMajorant`). Three of the
conditions of the majorant follow from simpler tests on the numbers of the cell. This module
states the three implications. It serves the analogue with fractional dissipation, in the far
part of the bound of one cell (question `unforced`).

## The idea

A cell is a box `[r₁, r₂] × [z₁, z₂]` of the half plane with orthonormal polynomial bases in
`r` and in `z`. A field on the cell is expanded in angular modes `n` and in products of the
basis polynomials of degrees `j` and `l`; the far part consists of the coefficients with
`max(j, l)` above a fixed degree. The first statement is about the weights of the far
coefficients. They are given by formulas that increase with `j` and `l`, so lower bounds at
the lowest far degrees give lower bounds (floors) for all of them. The second statement bounds
the norm of the map `turnAdjInv k` of `ℂ³` for the angular wave numbers `k = n m` of the band
modes, `m` being the order of the rotational symmetry. The third statement turns a bound for
the tails of the columns of a family of multipliers into the bound for all vectors that the
majorant asks for.

## Main results

The module has three definitions, all propositions, and no theorem.

* **definition** `Breakdown.CellCert.Reduction.FarFloorStatement`: for cell data `c`, a box
  `K`, scalars `S`, weight data `W` and far data `F` with `IsCellBox K`, `IsWeightForm c K S W`,
  `IsWeightTests α c K S W`, `S.degHigh + 1 ≤ S.degNear` and `IsFarFloorTests c K S W F`, and
  for all `n`, `j`, `l` with `S.degNear < max j l`: if `n` is a resolved or a band mode, then
  `F.strainFloor ≤ S.symWeight n j l` and `F.strainFloor ≤ S.antiWeight n j l`; if `n` is a
  resolved mode, then `F.velocityFloor ≤ S.velWeight n j l`.
* **definition** `Breakdown.CellCert.Reduction.TurnBoundStatement`: if `3 ≤ c.order`, the band
  `S.band` is the set of the `n` with `W.J < |n| ≤ W.J + W.JB`, and
  `1/((W.J + 1) · c.order - 1) ≤ F.turnBound`, then
  `vecSq (turnAdjInv (n · c.order) w) ≤ F.turnBound² · vecSq w` for every band mode `n` and
  every `w` in `ℂ³`.
* **definition** `Breakdown.CellCert.Reduction.TailColumnBoundStatement`: for a box `K` with
  bases `B` (`IsCellBox K`, `IsCellBases K B`), every degree `D` and every tail family `T` that
  is regular on `K` (`IsTailRegular K T`), `IsTailColumnBound K B D T` implies
  `IsTailBounds K B D T`.

## Relations

Uses the cell data of `NavierStokes.Unforced.FracCell.StatementDefs`, among them
`Breakdown.CellCert.Reduction.IsWeightForm`, `Breakdown.CellCert.Reduction.IsWeightTests`,
`Breakdown.CellCert.Reduction.IsFarFloorTests` and
`Breakdown.CellCert.Reduction.IsTailColumnBound`, and
`Breakdown.CellCert.CellAnalysis.IsTailBounds` of `NavierStokes.Unforced.FracCell.MeshDefs`.
The statements are proved in `NavierStokes.Unforced.FracCell.ReductionFarFarFloor_of`,
`NavierStokes.Unforced.FracCell.ReductionFarTurnBound_of` and
`NavierStokes.Unforced.FracCell.ReductionFarTailBounds_of_columns`.
`NavierStokes.Unforced.FracCell.FinalChain` uses them to build
`Breakdown.CellCert.CellAnalysis.IsFarMajorant` in
`Breakdown.CellCert.FinalCellSystem.cellDataFar_of_form`.
`NavierStokes.Unforced.FracCell.CellSystemDefs` also imports the module.

## What stays open

Nothing is proved here: the module only states the three propositions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

def FarFloorStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData)
    (F : FarMajorantData),
    IsCellBox K → IsWeightForm c K S W → IsWeightTests α c K S W → S.degHigh + 1 ≤ S.degNear →
    IsFarFloorTests c K S W F →
      ∀ n j l, S.degNear < max j l →
        (n ∈ S.resolved ∪ S.band → F.strainFloor ≤ S.symWeight n j l ∧ F.strainFloor ≤ S.antiWeight n j l) ∧
        (n ∈ S.resolved → F.velocityFloor ≤ S.velWeight n j l)

def TurnBoundStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (S : CellScalars) (W : WeightData) (F : FarMajorantData),
    3 ≤ c.order →
    S.band = Finset.Icc (-((W.J + W.JB : ℕ) : ℤ)) ((W.J + W.JB : ℕ) : ℤ) \ Finset.Icc (-(W.J : ℤ)) W.J →
    1 / ((((W.J + 1 : ℕ) : ℝ) * c.order) - 1) ≤ F.turnBound →
      ∀ n ∈ S.band, ∀ w : Fin 3 → ℂ,
        vecSq (turnAdjInv (azimuth c.order n) w) ≤ F.turnBound ^ 2 * vecSq w

def TailColumnBoundStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (D : ℕ)
    {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O), IsTailRegular K T →
      IsTailColumnBound K B D T → IsTailBounds K B D T

end Reduction

end CellCert

end Breakdown
