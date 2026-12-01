/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyTopBoundCore

/-!
# The top bound: the velocity tail of a resolved mode against the top block of the cell

A cell stores the gradient of a resolved mode up to the degree `degCoef` and the velocity only up to
`degCoef - 1`, so the tail stage needs a bound of the velocity tail.
`Breakdown.CertCell.Assembly.topBound_of` gives it: if `VelocitySixthIntegralHolds`, then
`TopBoundHolds`, where `tailVelSq ι` is at most the form of `topBlock ι` at the cell state plus
`tailStrainSq ι / velTailGain`. `Breakdown.CertCell.cellResidualFromConditions_of` applies it to
`Breakdown.CertCell.velocitySixthIntegral_closed`.

## Motivation

The tail stage needs a bound of the tail of the velocity of a resolved mode. The cell stores
the gradient of the mode up to the degree `degCoef` and the velocity only up to
`degCoef - 1`. This module bounds the velocity tail by the highest stored coefficients of the
gradient, which form the top block of the cell, and by the tail of the gradient. It serves the
cell calculus of the chain from a cell system (question `unforced`): the tail stage of the
assembly of the form of one cell.

## The idea

For a perturbation the modes form a periodic field of second order, so the general bound of
the next module applies on the cell: the velocity tail of degree `Q - 1` is at most the top
coefficients of the radial and height derivatives divided by the eigenvalues of index `Q`,
plus the gradient tail divided by `velTailGain`. The coefficients of the gradient modes up to
the degree `Q = degCoef` are entries of the cell state (`label_lowStrain_data`), and the
condition on the top block identifies its form at the cell state with `topValue`, the weighted
sum of the squares of these entries.

## Main results

* **all** `Breakdown.CertCell.Assembly.topBound_of`: if `VelocitySixthIntegralHolds`, then
  the proposition `TopBoundHolds`. Its hypotheses are `AssemblyRegular`, `TrueFieldRegular`,
  `CellCalculusConditions`, `CellStatesIn` for a set of states and the identity of the top
  block with `topValue` on these states. For every cell tuple and resolved mode `ι`,
  `tailVelSq ι` is at most the form of `topBlock ι` at the cell state plus
  `tailStrainSq ι / velTailGain`.

This is the only declaration of the module.

## Relations

`Breakdown.CertCell.Assembly.TopBoundHolds` and `Breakdown.CertCell.Assembly.TopBound` are
stated in `NavierStokes.Unforced.CertCell.AssemblyStatements`. The proof applies
`Breakdown.CertCell.Assembly.TopBound.Internal.label_tail_bound` and
`Breakdown.CertCell.Assembly.TopBound.Internal.label_lowStrain_data` of
`NavierStokes.Unforced.CertCell.AssemblyTopBoundCore`.
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` uses `topBound_of`; the result enters
the tail stage through `Breakdown.CertCell.Assembly.residualParts_of_holds`.

## What stays open

`VelocitySixthIntegralHolds` is a hypothesis of the theorem; another module of the folder
proves it. The identity of the top block with `topValue` is a condition on the entries of a
cell system.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.Assembly

open CellCert CellCert.CellAnalysis CellCert.CellFormula CellCalculus

/-- The velocity tail of a resolved mode is bounded by the top block, if
`VelocitySixthIntegralHolds`. The conclusion is `TopBoundHolds`: under `CellCalculusConditions`, for
cell states in a set on which the form of `topBlock ι` equals `topValue`, for every cell tuple and
resolved mode `ι`, `tailVelSq ι` is at most the form of `topBlock ι` at the cell state plus
`tailStrainSq ι / velTailGain`. The proof identifies the stored gradient coefficients with entries
of the cell state (`label_lowStrain_data`) and applies the bound `label_tail_bound` for a periodic
field of second order. -/
theorem topBound_of (hV : Bridge.VelocitySixthIntegralHolds) : TopBoundHolds := by
  intro k C nE nM D R A _ _ states hCC hstates htop K q v G H g κ F Pg ht ζ η ι hι
  have hP : IsPeriodicSecondOrder v G H :=
    periodicSecondOrder_of_perturbation hV Bridge.secondDerivEnergyIdentity _ _ v G H g ht.perturbation
  obtain ⟨c0, S0, hord, hres, hLc⟩ := (hCC.layouts_valid K).layout_valid ι hι
  have hK : IsCellBox (D.mesh.box K) := hLc.box_valid
  have hB : IsCellBases (D.mesh.box K) (R.layouts K).bases := hLc.bases_valid
  have hQ : 2 ≤ ((R.layouts K).layout ι).degCoef := by
    have := hLc.degSide_pos
    have := hLc.degSide_le
    omega
  have hmodes : ((R.layouts K).layout ι).modes = {ι.1} := hLc.modes_eq.trans hres
  have hordL : ((R.layouts K).layout ι).order = D.azimuthOrder := hLc.order_eq.trans hord
  have hKL : IsCellBox ((R.layouts K).layout ι).box := by
    rw [hLc.box_eq]
    exact hK
  have hdata : ∀ (n : ((R.layouts K).layout ι).modes) (a b : Fin 3) (j l : Fin (((R.layouts K).layout ι).degCoef + 1)),
      restrictData D R K ⟨ι, hι⟩ (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) (CellDatum.lowStrain n a b j l)
        = (R.layouts K).bases.coef (D.mesh.box K) (fun p => gradAt D.azimuthOrder ι G a b p) j l := by
    intro n a b j l
    have h := TopBound.Internal.label_lowStrain_data hP Pg ι ((R.layouts K).layout ι) hKL hordL hmodes n a b j l
    rw [hLc.box_eq, hLc.bases_eq] at h
    exact h
  have hone : ∀ f : ℝ, (∑ _n : ((R.layouts K).layout ι).modes, f) = f := by
    intro f
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hmodes, Finset.card_singleton, one_smul]
  have htop1 := htop K ⟨ι, hι⟩ (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) (hstates K q v G H g κ F Pg ht ζ η)
  dsimp only at htop1
  rw [htop1]
  simp only [topValue, tailVelSq, tailStrainSq, TailBand.velTailGain, hdata, hone]
  exact TopBound.Internal.label_tail_bound hP ι hK hB hQ

end Breakdown.CertCell.Assembly
