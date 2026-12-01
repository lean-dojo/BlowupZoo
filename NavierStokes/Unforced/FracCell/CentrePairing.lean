/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ModelForm
public import NavierStokes.Unforced.FracCell.StCentrePairing
public import NavierStokes.Unforced.FracCell.CentrePairingCentre
public import NavierStokes.Unforced.FracCell.CentrePairingActuator

/-!
# The two pairing identities of a cell certificate

## Motivation

The clause `model_form` of the steady certificate compares the model form of a cell certificate
with the pairing of the linearized equation with `-Δv`. Its proof needs two identities for a
perturbation `v`: one for the convection term at the centre field, one for the actuators
(`CentrePairingStatement`). This module joins the two. It serves the analogue with fractional
dissipation (question `unforced`).

## The idea

Let `W` be the centre field of a cell certificate and `(v, G, H)` a field of second order. The
first identity is
`∫ ⟨(W·∇)v + (v·∇)W, -Δv⟩ = ∫ jForm (strain of W) (gradient of the curl of W) G v`, where `-Δv`
is `negSecondTrace H`. It is `CentreIdentityStatement`, proved in the module
`CentrePairingCentre`. The second is, for each actuator `a_i` with weak gradient `∇a_i`,
`∫ ⟨a_i, -Δv⟩ = ∫ ⟨G, ∇a_i⟩`, proved in the module `CentrePairingActuator`.

## Main results

* **all** `Breakdown.CellCert.centrePairing`: `CentrePairingStatement` holds: for every cell
  certificate `IsFracCell α c` and every field of second order of class `c.order`,
  `l2Pair (2 • symProduct c.centre c.centreGrad v G) (negSecondTrace H)` equals
  `∫ jForm (c.centreStrain y) (c.centreCurlGrad y) (G y) (v y)`, and for each `i`
  `l2Pair (c.actuator i) (negSecondTrace H) = ∫ entryInner (G y) (c.actuatorGrad i y)`.
* **all** `Breakdown.CellCert.centrePairing_of`: `CentreIdentityStatement` implies
  `CentrePairingStatement`.

## Relations

The module composes `Breakdown.CellCert.centreIdentity` of
`NavierStokes.Unforced.FracCell.CentrePairingCentre` with `Breakdown.CellCert.actuatorPairing`
of `NavierStokes.Unforced.FracCell.CentrePairingActuator`. The statements are in
`NavierStokes.Unforced.FracCell.StCentrePairing` (`Breakdown.CellCert.CentreIdentityStatement`)
and `NavierStokes.Unforced.FracCell.ModelForm` (`Breakdown.CellCert.CentrePairingStatement`).
Both theorems are used by `NavierStokes.Unforced.FracCell.CertificateOfCell`.

## What stays open

Nothing: the statement is proved for every cell certificate. That a cell certificate exists is
not part of it.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellCert

theorem centrePairing_of (h : CentreIdentityStatement) : CentrePairingStatement :=
  fun α _ _ c hc v G H hs => ⟨h α c hc v G H hs, fun i => actuatorPairing α c hc hs i⟩

theorem centrePairing : CentrePairingStatement := centrePairing_of centreIdentity

end CellCert

end Breakdown
