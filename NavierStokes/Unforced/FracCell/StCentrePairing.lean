/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Defs

/-!
# Statement: the convection at the centre profile, paired with the Laplacian, as a form

## Motivation

The step from a cell certificate to a steady certificate compares the linearized convection
term, paired with `-Δv`, with the coupling form of the cell certificate. For the centre
profile of the cell certificate this is an identity. This module states it. It serves the
analogue with fractional dissipation, in the clause `model_form` of the steady certificate
(question `unforced`).

## The idea

Let `W` be the centre profile of a cell certificate, with gradient `DW` and weak second
derivative. For a field `v` with gradient `G`, the linearized convection is
`(W · ∇)v + (v · ∇)W = G W + DW v`, which is twice `symProduct W DW v G`. Its `L²` pairing
with `-Δv` is rewritten, by integration by parts, as the integral of the form
`jForm S Γ G v`, where `S` is the strain of `W` and `Γ` is the gradient of its curl. The form
is `-⟨ω, S ω⟩`, with `ω` the curl of `v`, plus terms that are linear in `Γ`, in `v` and in `G`.

## Main results

The module has one definition.

* **definition** `Breakdown.CellCert.CentreIdentityStatement`: for a cell certificate
  `IsFracCell α c` and every field of second order `(v, G, H)` of the order of `c`, the `L²`
  pairing of `2 · symProduct c.centre c.centreGrad v G` with `negSecondTrace H` equals
  `∫ jForm (c.centreStrain y) (c.centreCurlGrad y) (G y) (v y) dy`.

## Relations

The form `jForm` and the centre fields are defined in `NavierStokes.Unforced.FracCell.Defs` and
`NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.CentrePairingCentre` proves the statement;
`NavierStokes.Unforced.FracCell.CentrePairing` derives from it the pairing statement that the
model form uses. `NavierStokes.Unforced.FracCell.CertificateOfCell` has a version of
`Breakdown.CellCert.isFracCert_of_cell` with the pairing statement as a hypothesis.

## What stays open

The module states the proposition and does not prove it.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

def CentreIdentityStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N), IsFracCell α c →
    ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField c.order v G H →
      l2Pair (fun y => (2 : ℝ) • symProduct c.centre c.centreGrad v G y) (negSecondTrace H)
          = ∫ y, jForm (c.centreStrain y) (c.centreCurlGrad y) (G y) (v y)

end CellCert

end Breakdown
