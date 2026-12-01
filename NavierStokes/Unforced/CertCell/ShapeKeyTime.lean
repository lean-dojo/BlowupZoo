/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements

/-!
# The key fields under a shift of the time

The time `σ` enters a key field only through the phase `exp(i (2π T σ + k θ + j Φ(‖y‖²)))`, where
`T = labelTime κ.label` is an integer. `Breakdown.CertCell.GivenShape.keyTimeShift_holds` proves
`KeyTimeShift`: for all shape parameters `P`, keys `κ` and amplitudes `A`,
`keyVector P κ A (σ + τ) y` is `exp(2π i T τ)` times `keyVector P κ A σ y`. Seven modules use the
theorem, among them `NavierStokes.Unforced.CertCell.ShapeFieldModes` and
`NavierStokes.Unforced.CertCell.ShapeFieldDecay`, and
`NavierStokes.Unforced.CertCell.ShapeFieldSmooth` uses
`Breakdown.CertCell.GivenShape.keyPhase_add_time`.

## Motivation

The modes of the cell layer are Fourier coefficients in the time `σ` of period one. For a field
given by shape data one needs the dependence of each key field on `σ`. It is a pure phase, and
this module records that. It serves the shape step of the cell layer (question `unforced`).

## The idea

The time `σ` enters a key field only through the phase
`keyPhase = exp(i (2π T σ + k θ + j Φ(‖y‖²)))`, where `T = labelTime κ.label` is an integer. A
shift of `σ` by `τ` multiplies the phase, and so the field, by `exp(2π i T τ)`. In particular
each key field has period one in `σ`.

## Main results

* **all** `Breakdown.CertCell.GivenShape.keyPhase_add_time`: for all shape parameters and
  keys, `keyPhase P κ (σ + τ) y = exp(2π i T τ) · keyPhase P κ σ y` with
  `T = labelTime κ.label`.
* **all** `Breakdown.CertCell.GivenShape.keyTimeShift_holds`: the proposition `KeyTimeShift`.
  For all shape parameters `P`, keys `κ` and amplitudes `A`,
  `keyVector P κ A (σ + τ) y` is `exp(2π i T τ)` times `keyVector P κ A σ y`.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.CertCell.ShapeStatements`. The
theorem `keyTimeShift_holds` is the field `key_time` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. Seven modules use it, among them
`NavierStokes.Unforced.CertCell.ShapeFieldModes`,
`NavierStokes.Unforced.CertCell.ShapeFieldDecay` and
`NavierStokes.Unforced.CellReduction.InstMovedDecay`;
`NavierStokes.Unforced.CertCell.ShapeFieldSmooth` uses `keyPhase_add_time`.

## What stays open

Nothing: the identities hold for all keys and amplitudes, without conditions on the data.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- A shift of the time by `τ` multiplies the key phase by a factor of modulus one. That is,
`keyPhase P κ (σ + τ) y = Complex.exp ((2 * Real.pi * labelTime κ.label * τ) * Complex.I) * keyPhase
P κ σ y` for all shape parameters `P` and keys `κ`. -/
theorem keyPhase_add_time (P : ShapeParams) (κ : FieldKey) (σ τ : ℝ) (y : Space) :
    keyPhase P κ (σ + τ) y =
      Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * τ : ℝ) : ℂ) * Complex.I) * keyPhase P κ σ y := by
  unfold keyPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A shift of the time by `τ` multiplies a key vector by a factor of modulus one. That is,
`keyVector P κ A (σ + τ) y i = Complex.exp ((2 * Real.pi * labelTime κ.label * τ) * Complex.I) *
keyVector P κ A σ y i` for all shape parameters `P`, keys `κ` and amplitudes `A`. This is the
proposition `KeyTimeShift`. -/
theorem keyTimeShift_holds : KeyTimeShift := by
  intro P κ A σ τ y
  funext i
  simp only [keyVector]
  rw [keyPhase_add_time, mul_assoc]

end GivenShape

end CertCell

end Breakdown
