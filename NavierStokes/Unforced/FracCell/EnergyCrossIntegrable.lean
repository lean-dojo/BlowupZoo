/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.EnergyCross
public import NavierStokes.Unforced.FracCell.LowEntry
public import NavierStokes.Unforced.FracCell.FormulaYLinear

/-!
# The integrability behind the linear terms of a cell, and the closed statement

## Motivation

The identity for the form of a cell with multipliers assumes that the weighted gradient modes
and `r` times the modes of the model actuator gradients and model pin fields are integrable
on the rectangle. Does this follow from the standing assumptions on a cell? This module
proves it and states the identity without the extra hypothesis. It serves the analogue with
fractional dissipation, in the bound of one cell (question `unforced`).

## The idea

The gradient of a field of second order is square integrable, which gives the weighted
integrability of its modes. A model actuator gradient or a model pin field is measurable,
square integrable and vanishes outside the bounded cell region, so it is integrable on `ℝ³`.
Its angular mode at `(r, z)` is a mean over a circle of a function on `ℝ³` that is bounded by
the norm of the field. The formula for integrals in cylinder coordinates shows that `r` times
the mode is integrable on the rectangle.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.crossIntegrable_of_setting`: an energy setting
  implies `CrossIntegrable c K G`.
* **all** `Breakdown.CellCert.CellEnergy.crossForm_closed`: the proposition
  `CrossFormStatement`: in an energy setting, for all real `κ`, `ζ`, the value of the local
  matrix at `(u, κ, ζ)` is the value at `u` of the energy matrix minus the class matrix plus
  the pair matrix, plus the linear term.

## Relations

The proof combines `Breakdown.CellCert.CellEnergy.crossForm_holds` with
`Breakdown.CellCert.CellFormula.FormulaYLinearInternal.mode_int` and
`Breakdown.CellCert.CellFormula.FormulaYLinearInternal.act_int` of
`NavierStokes.Unforced.FracCell.FormulaYLinear` and with the integrability of the gradient
modes from `NavierStokes.Unforced.FracCell.LowEntry`. The proposition is defined in
`NavierStokes.Unforced.FracCell.StEnergyProof` and is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

Nothing: the proposition is proved as stated. The energy setting, which includes the form
data and a vector `u` that represents the field, is its hypothesis.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

theorem crossIntegrable_of_setting (α : ℝ) {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ}
    (c : FracCellData k N) (K : CellBox) (B : CellBases) (S : CellScalars) {modes : Finset ℤ} {Q q : ℕ}
    (I : LowIndex D modes Q q) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ) (hs : EnergySetting α c K B S I v G H u) :
    CrossIntegrable c K G := by
  have hK := hs.box
  have hf := hs.field
  have hc := hs.form
  intro n a b
  refine ⟨LowEntry.Internal.gradMode_int K hK c.order n hf.measurable_gradient hf.gradient_two a b,
    fun i => ⟨?_, ?_⟩⟩
  · exact FormulaYLinearInternal.mode_int K hK.r_order.1 c.order n (c.modelActuatorGrad i) a b
      (FormulaYLinearInternal.act_int (hc.modelActuatorGrad_data i).1 (hc.modelActuatorGrad_data i).2.1
        (hc.modelActuatorGrad_data i).2.2 hc.cellRegion_bounded c.order n a b) (fun _ _ _ _ _ => rfl)
  · exact FormulaYLinearInternal.mode_int K hK.r_order.1 c.order n (c.modelPinField i) a b
      (FormulaYLinearInternal.act_int (hc.modelPin_data i).1 (hc.modelPin_data i).2.1
        (hc.modelPin_data i).2.2 hc.cellRegion_bounded c.order n a b) (fun _ _ _ _ _ => rfl)

theorem crossForm_closed : CrossFormStatement :=
  fun α _ _ _ _ _ c K B S Cl _ _ _ I v G H u hs =>
    crossForm_holds α c K B S Cl I v G H u hs (crossIntegrable_of_setting α c K B S I v G H u hs)

end Breakdown.CellCert.CellEnergy
