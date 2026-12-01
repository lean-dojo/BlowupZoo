/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs

/-!
# Statements: an inverse square inequality with weights that depend on the angular mode

The reduction of the adjoint clauses bounds a pairing `∫ ⟨v, F⟩` by `(∫ |∇v|²)^(1/2)` times a
weighted norm of `F`, mode by mode in the angle. Its main step,
`Breakdown.CellCert.Reduction.ModeInverseSquareStatement`, says that `modeEnergy v ≤ ∫ |G|²` for
every field of second order `(v, G, H)`, where `modeEnergy v` integrates a weighted sum of squared
angular modes of `v`, divided by `ρ² + z²`. The propositions are only stated here.
`NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare` proves three of them and
derives the main one from the frame inequality, which
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquare` proves.

## Motivation

The reduction of the adjoint clauses of a certificate bounds the pairing `∫ ⟨v, F⟩` of a
perturbation with a field `F` by `(∫ |∇v|²)^(1/2)` times a weighted norm of `F`. The weight is
`|y|²` divided by a constant that grows with the angular mode. The proof goes mode by mode.
This module states its parts. It serves the analogue with fractional dissipation, in the loss
constants of the adjoint fields (question `unforced`); the cell layer of the unforced
equations uses the definitions too.

## The idea

Write a field in the horizontal part `F₀ + i F₁` and the vertical part `F₂`, and take the
Fourier coefficients in the angle about the axis, `angularMode u k ρ z`. `modeEnergy v` is the
sum over `k` of `∫ 2π ρ ((|k| + ½)² |vₖʰ|² + (|k| + 3/2)² |vₖᵛ|²)/(ρ² + z²)` over the half
plane. The first step bounds, for each `k`, this integral by the integral of the squared modes
of the gradient in the moving frame (`FrameInverseSquareStatement`); these add up to at most
`∫ |∇v|²` (`GradientModeSumStatement`). So `modeEnergy v ≤ ∫ |∇v|²`. The second step bounds
`|∫ ⟨v, F⟩|` by the sum over the modes of the products of the absolute values of the modes
(`ModePairingStatement`). The inequality of Cauchy and Schwarz with the weights then gives
the bound with the weighted norm of `F`.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.Reduction.modeEnergy`,
  `Breakdown.CellCert.Reduction.modePairing`: the weighted sum of the squared modes of `v`
  above, and the sum over `k` of `∫ 2π ρ (|vₖʰ| |Fₖʰ| + |vₖᵛ| |Fₖᵛ|)`, with values in `[0, ∞]`.
* **definition** `Breakdown.CellCert.Reduction.ModeInverseSquareStatement`: for every field of
  second order `(v, G, H)`, `modeEnergy v ≤ ∫ |G|²`.
* **definition** `Breakdown.CellCert.Reduction.ModePairingStatement`: for every field of
  second order and every measurable `F` with `|y| F` in `L²`, `|∫ ⟨v, F⟩| ≤ modePairing v F`.
* **definition** `Breakdown.CellCert.Reduction.ModeMeasurableStatement`: the angular modes of
  a measurable complex function are measurable functions of `(ρ, z)` on the half plane.
* **definition** `Breakdown.CellCert.Reduction.ringRadius`,
  `Breakdown.CellCert.Reduction.ringFrame`, `Breakdown.CellCert.Reduction.frameModeSq`: the
  distance to the axis, the moving frame at a point, and the sum of the squared modes of the
  columns of a matrix field in the moving frame.
* **definition** `Breakdown.CellCert.Reduction.GradientModeSumStatement`,
  `Breakdown.CellCert.Reduction.FrameInverseSquareStatement`: the two steps above, for every
  field of second order.

## Relations

The angular modes and the two parts of a field are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`; the target of the argument is
`Breakdown.CellCert.Reduction.WeightedInverseSquareStatement` of
`NavierStokes.Unforced.FracCell.ReductionAdjointDefs`.
`NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare` proves the statements
on measurability, on the sum of the gradient modes and on the pairing, and derives the target
from the frame inequality; `NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquare`
proves the frame inequality.
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalGradientTotal` uses the frame
and `frameModeSq`.

## What stays open

The module states the propositions and proves none.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

def modeEnergy (v : Space → Space) : ENNReal :=
  ∑' k : ℤ, ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
    ENNReal.ofReal (2 * Real.pi * q.1 *
      ((((|k| : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖angularMode (horizontalPart v) k q.1 q.2‖ ^ 2
        + (((|k| : ℤ) : ℝ) + 3 / 2) ^ 2 * ‖angularMode (verticalPart v) k q.1 q.2‖ ^ 2) / (q.1 ^ 2 + q.2 ^ 2))

def modePairing (v F : Space → Space) : ENNReal :=
  ∑' k : ℤ, ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
    ENNReal.ofReal (2 * Real.pi * q.1 *
      (‖angularMode (horizontalPart v) k q.1 q.2‖ * ‖angularMode (horizontalPart F) k q.1 q.2‖
        + ‖angularMode (verticalPart v) k q.1 q.2‖ * ‖angularMode (verticalPart F) k q.1 q.2‖))

def ModeInverseSquareStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H → modeEnergy v ≤ ENNReal.ofReal (∫ y, entrySq (G y))

def ModePairingStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H → ∀ F : Space → Space, AEStronglyMeasurable F volume →
      MemLp (fun y => ‖y‖ • F y) 2 volume →
      ENNReal.ofReal |∫ y, inner ℝ (v y) (F y)| ≤ modePairing v F

/-- The proposition that the angular modes of an almost everywhere strongly measurable `u : ℝ³ → ℂ`
are almost everywhere strongly measurable on the half plane. That is, `(ρ, z) ↦ angularMode u k ρ z`
is so on the set `ρ > 0`, for every integer `k`. -/
def ModeMeasurableStatement : Prop :=
  ∀ u : Space → ℂ, AEStronglyMeasurable u volume → ∀ k : ℤ,
    AEStronglyMeasurable (fun q : ℝ × ℝ => angularMode u k q.1 q.2)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))

def ringRadius (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

def ringFrame (c : Fin 3) (y : Space) : Space :=
  match c with
  | 0 => EuclideanSpace.single 0 (y 0 / ringRadius y) + EuclideanSpace.single 1 (y 1 / ringRadius y)
  | 1 => EuclideanSpace.single 0 (-(y 1 / ringRadius y)) + EuclideanSpace.single 1 (y 0 / ringRadius y)
  | 2 => EuclideanSpace.single 2 1

def frameModeSq (G : Space → (Space →L[ℝ] Space)) (k : ℤ) (ρ z : ℝ) : ℝ :=
  ∑ c : Fin 3, (‖angularMode (horizontalPart fun y => G y (ringFrame c y)) k ρ z‖ ^ 2
    + ‖angularMode (verticalPart fun y => G y (ringFrame c y)) k ρ z‖ ^ 2)

def GradientModeSumStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H →
      ∑' k : ℤ, ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq G k q.1 q.2) ≤ ENNReal.ofReal (∫ y, entrySq (G y))

def FrameInverseSquareStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H → ∀ k : ℤ,
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        ENNReal.ofReal (2 * Real.pi * q.1 *
          ((((|k| : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖angularMode (horizontalPart v) k q.1 q.2‖ ^ 2
            + (((|k| : ℤ) : ℝ) + 3 / 2) ^ 2 * ‖angularMode (verticalPart v) k q.1 q.2‖ ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) ≤
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq G k q.1 q.2)

end Reduction

end CellCert

end Breakdown
