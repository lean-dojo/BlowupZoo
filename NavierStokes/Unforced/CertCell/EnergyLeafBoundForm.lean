/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs

/-!
# Statement: the energy form of a layout at the harmonic data of a label

The bound of the energy leaf needs the value of the energy form of a harmonic layout with one
angular mode at the data of a time harmonic of a periodic field.
`Breakdown.CertCell.CellCalculus.HarmonicEnergyFormValueStatement` states it: at
`harmonicData L (labelTime ι) v G H Pg`, the form with weights `e`, `eω` is `e` times the strain
energy of the label `ι` plus `eω` times its vorticity energy.
`NavierStokes.Unforced.CertCell.HarmonicEnergyValue` derives the statement from the lift of time
harmonics and four local statements, and `NavierStokes.Unforced.CertCell.EnergyLeafBound` uses it.

## Motivation

The energy form of a cell layout is a matrix on the data of the layout. For the bound of the
energy leaf one needs its value at the data of a time harmonic of a perturbation, in terms of
energies of the label mode. This module states that identity. It serves the cell form
assembly of the cell layer (question `unforced`).

## The idea

The fractional cell folder defines, for a cell box and bases, the form `energyForm` with a
weight `e` on the strain part and a weight `eω` on the vorticity part, and it proves its value
at the data of a steady field. The statement here is the same identity for a field that is
periodic in time: the data are the harmonic data of the label `ι`, and the energies are the
strain energy and the vorticity energy of the label mode on the cell.

## Main results

The module has one definition.

* **definition** `Breakdown.CertCell.CellCalculus.HarmonicEnergyFormValueStatement`: for a
  harmonic layout `L` of a cell box `K` with the single angular mode `ι₁` (and `ι₁ = 0` if `K`
  touches the axis), a periodic field of second order, a periodic pressure and real `e`, `eω`:
  the value of `energyForm K B (layoutIndex L) m e eω 0` at `harmonicData L (labelTime ι) v G H Pg`
  is `e · labelStrainEnergy K m ι L.degCoef L.degSide G H +
  eω · labelVorticityEnergy K m ι L.degCoef L.degSide G H`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.RowProfileDefs`; the energies of a label
are defined in `NavierStokes.Unforced.CertCell.CellCalculusStatements`, and
`Breakdown.CellCert.CellEnergy.energyForm` in the fractional cell folder.
`NavierStokes.Unforced.CertCell.HarmonicEnergyValue` proves the statement from the lift of
time harmonics, and `NavierStokes.Unforced.CertCell.EnergyLeafBound` uses it.

## What stays open

Nothing is proved here: the module states one proposition for all layouts and all periodic
fields.
-/

@[expose] public section

open MeasureTheory Matrix

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

/-- The proposition that gives the value of the energy form of a harmonic layout at the harmonic
data of a label, for real weights `e`, `eω`. The value of `energyForm K B (layoutIndex L) m e eω 0`
at `harmonicData L (labelTime ι) v G H Pg` is `e * labelStrainEnergy K m ι L.degCoef L.degSide G H`
plus `eω * labelVorticityEnergy K m ι L.degCoef L.degSide G H`. Here `L` is a harmonic layout of a
cell box `K` with the single angular mode `ι₁` (and `ι₁ = 0` if `K` touches the axis), `(v, G, H)` a
periodic field of second order and `Pg` a periodic pressure. -/
def HarmonicEnergyFormValueStatement : Prop :=
  ∀ (m : ℕ) (K : CellBox) (B : CellBases) (ι : ℤ × ℤ) (L : CellLayout), IsHarmonicLayout m K B {ι.1} L →
    (K.IsAxis → ι.1 = 0) →
    ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space),
      IsPeriodicSecondOrder v G H → IsPeriodicPressure Pg → ∀ e eω : ℝ,
        quadFormValue (energyForm K B (layoutIndex L) m (fun _ => e) (fun _ => eω) (fun _ => 0))
            (harmonicData L (labelTime ι) v G H Pg)
          = e * labelStrainEnergy K m ι L.degCoef L.degSide G H
            + eω * labelVorticityEnergy K m ι L.degCoef L.degSide G H

end CellCalculus

end CertCell

end Breakdown
