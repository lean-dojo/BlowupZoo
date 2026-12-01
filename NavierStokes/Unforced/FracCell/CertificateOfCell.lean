/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Assembly
public import NavierStokes.Unforced.FracCell.ChosenAgree
public import NavierStokes.Unforced.FracCell.ClassAverageRows
public import NavierStokes.Unforced.FracCell.CrossIdentity
public import NavierStokes.Unforced.FracCell.SecondIdentity
public import NavierStokes.Unforced.FracCell.SmoothingLower
public import NavierStokes.Unforced.FracCell.ModelRegular
public import NavierStokes.Unforced.FracCell.ModelLower
public import NavierStokes.Unforced.FracCell.ModelPin
public import NavierStokes.Unforced.FracCell.ModelField
public import NavierStokes.Unforced.FracCell.ModelForm
public import NavierStokes.Unforced.FracCell.CentrePairing
public import NavierStokes.Unforced.FracCell.SplitRows
public import NavierStokes.Unforced.FracCert.DriftEnergy
public import NavierStokes.Unforced.FracCert.Main

/-!
# A fractional cell certificate gives a steady fractional certificate

## Motivation

The fractional chain has the steps: a cell system gives a cell certificate, a cell certificate
gives a steady certificate, and a steady certificate gives a rotating profile. This module
closes the second step. It supplies the six clauses that the module `Assembly` takes as
hypotheses, and states the step for the existence statements. It serves the analogue with
fractional dissipation (question `unforced`).

## The idea

The six clauses of `IsFracCert` that are not copied from the cell certificate are proved in
the `Model` modules and in `SplitRows`, each from a few general statements: the chosen weak
derivatives of a field agree with any other weak derivatives (`chosenAgree`), the rows do not
change when a gradient is replaced by its class average, two identities for second
derivatives and for cross products, a lower bound of the smoothing form, the energy identity
of the drift, and the two pairing identities at the centre field. This module inserts these
proofs. The result holds for `1 < α < 5/4`.

## Main results

* **all** `Breakdown.CellCert.isFracCert_of_cell`: for `1 < α < 5/4` and cell data `c` with
  `IsFracCell α c`, the data `c.toCertData α` satisfy `IsFracCert α`.
* **all** `Breakdown.CellCert.fracCertificateHypothesis_of_cell`: for `1 < α < 5/4`,
  `FracCellCertificateHypothesis α` implies `FracCertificateHypothesis α`: if a cell certificate
  exists, a steady certificate exists.
* **all** `Breakdown.CellCert.modelRegular_holds`, `Breakdown.CellCert.modelLower_holds`,
  `Breakdown.CellCert.modelField_holds`, `Breakdown.CellCert.modelPin_holds`,
  `Breakdown.CellCert.splitRows_holds`: the clauses `ModelRegularStatement`,
  `ModelLowerStatement`, `ModelFieldStatement`, `ModelPinStatement` and `SplitRowsStatement`,
  without hypotheses.
* **all** `Breakdown.CellCert.modelForm_of_pairing`,
  `Breakdown.CellCert.isFracCert_of_cell_of_pairing`: `ModelFormStatement`, and the conclusion of
  the first item, from `CentrePairingStatement`.

One further theorem, with the centre identity as its hypothesis, is not listed.

## Relations

The module uses `Breakdown.CellCert.isFracCert_of_clauses` of
`NavierStokes.Unforced.FracCell.Assembly`, `Breakdown.CellCert.chosenAgree`,
`Breakdown.CellCert.centrePairing`, and the proof modules
`NavierStokes.Unforced.FracCell.ModelRegular`, `NavierStokes.Unforced.FracCell.ModelLower`,
`NavierStokes.Unforced.FracCell.ModelField`, `NavierStokes.Unforced.FracCell.ModelPin`,
`NavierStokes.Unforced.FracCell.ModelForm` and `NavierStokes.Unforced.FracCell.SplitRows`. It
takes two statements from `NavierStokes.Unforced.FracCert.Main`. The theorem on the existence
statements is used by `NavierStokes.Unforced.FracCell.FinalChain`.

## What stays open

The hypothesis `IsFracCell α c`. It contains the clause `form_nonneg`, an inequality for every
field of second order; the rest of the folder derives it from a cell system, for
`α = 501/500` only. The library does not construct a cell certificate.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

theorem modelRegular_holds : ModelRegularStatement := modelRegular_of chosenAgree

theorem modelLower_holds : ModelLowerStatement := modelLower_of chosenAgree classAverageRows modelRegular_holds

theorem modelField_holds : ModelFieldStatement := modelField_of chosenAgree crossIdentity secondIdentity

theorem modelPin_holds : ModelPinStatement := modelPin_of chosenAgree

theorem splitRows_holds : SplitRowsStatement :=
  splitRows_of smoothingLower Breakdown.SteadyCert.secondSymbolEnergy ChainInternal.weakPowerSymbol_holds

theorem modelForm_of_pairing (hcp : CentrePairingStatement) : ModelFormStatement :=
  modelForm_of chosenAgree secondIdentity driftEnergy hcp

theorem isFracCert_of_cell_of_pairing (hcp : CentrePairingStatement) (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (c : FracCellData k N) (h : IsFracCell α c) : IsFracCert α (c.toCertData α) :=
  isFracCert_of_clauses modelRegular_holds modelLower_holds (modelForm_of_pairing hcp) modelField_holds modelPin_holds
    splitRows_holds α hα₁ hα₂ c h

theorem isFracCert_of_cell (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) {k N : ℕ} (c : FracCellData k N)
    (h : IsFracCell α c) : IsFracCert α (c.toCertData α) :=
  isFracCert_of_cell_of_pairing centrePairing α hα₁ hα₂ c h

theorem fracCertificateHypothesis_of_cell (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : FracCellCertificateHypothesis α) : FracCertificateHypothesis α := by
  obtain ⟨k, N, c, hc⟩ := h
  exact ⟨k, N, c.toCertData α, isFracCert_of_cell α hα₁ hα₂ c hc⟩

end CellCert

end Breakdown
