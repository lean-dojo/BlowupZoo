/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.BridgeTraceStatements

/-!
# Statements: corner data of harmonics, odd stream data, and the flip of the chosen pressure

The pressure gradient chosen for an admissible tuple has to commute with `flipPoint`, the flip
`y ↦ (y₀, -y₁, -y₂)`. `Breakdown.CertCell.Assembly.ChosenPressureFlipHolds` says that
`chosenPressure D x σ (flipPoint y) = flipPoint (chosenPressure D x σ y)` for almost every `(σ, y)`,
for data `D` with `PressureFacts D` and every admissible tuple `x` at a parameter of the
certificate. Nothing is proved here: `Breakdown.CertCell.Assembly.chosenPressureFlip_holds` of
`NavierStokes.Unforced.CertCell.AssemblyPressureFlip` proves the proposition.

## Motivation

Three facts tie the fields of a perturbation to the data of the cell layouts and to the
symmetries. This module states them as propositions for the proof modules. It serves the cell
calculus of the chain from a cell system (question `unforced`): the recovery of the pressure
and the data of the tree.

## The idea

The first statement says how the harmonic data of a layout at the corners of a cell are
moments of the velocity and gradient modes. The second says that the stream data at the
corners vanish for odd time harmonics of a perturbation in the mode class. The third says
that the pressure gradient chosen for an admissible tuple commutes with the flip
`y ↦ (y₀, -y₁, -y₂)`: for cell layer data with `PressureFacts`, every parameter of the
certificate and every admissible tuple `x`,
`chosenPressure D x σ (flip y) = flip (chosenPressure D x σ y)` for almost every `(σ, y)`.

## Main results

* **definition** `Breakdown.CertCell.Assembly.ChosenPressureFlipHolds`: the third proposition
  above.

The module has three definitions, all of them propositions, and no theorem.

## Relations

The module imports `NavierStokes.Unforced.CertCell.AssemblyStatements` and
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`.
`Breakdown.CertCell.Assembly.chosenPressureFlip_holds` of
`NavierStokes.Unforced.CertCell.AssemblyPressureFlip` proves the third proposition.
`NavierStokes.Unforced.CertCell.HarmonicCornerData` and
`NavierStokes.Unforced.CertCell.CellLayerClosed` import the module for the first two.

## What stays open

The module states propositions and proves nothing.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

/-- The proposition that the pressure gradient chosen for an admissible tuple commutes with the flip
`y ↦ (y₀, -y₁, -y₂)`. That is, for cell layer data `D` with `PressureFacts`, every parameter of the
certificate and every admissible tuple `x`, `chosenPressure D x σ (flipPoint y) = flipPoint
(chosenPressure D x σ y)` for almost every `(σ, y)`. -/
def ChosenPressureFlipHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM), PressureFacts D →
    ∀ q ∈ D.cert.params, ∀ x : AdmissibleTuple D D.coercivity q,
      ∀ᵐ z : ℝ × Space, chosenPressure D x z.1 (flipPoint z.2) = flipPoint (chosenPressure D x z.1 z.2)

end Assembly

end CertCell

end Breakdown
