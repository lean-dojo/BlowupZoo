/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs

/-!
# Statements on the angular modes of a field on a cell: square integrability, radial lines

## Motivation

The estimates on a cell work with the angular modes of the velocity and of its gradient as
functions on the rectangle of the cell. They need that these modes are square integrable
there with the line weight, and that on almost every horizontal line a velocity mode is a
primitive of the radial gradient mode. This module states these facts as propositions. Other
modules prove them and use them. It serves the analogue with fractional dissipation, in the
bound for one cell (question `unforced`). The cell layer of the unforced equations imports
the module.

## The idea

The statements are about a field of second order `(v, G, H)` and a cell box `K`. The line
weight is `r` on a cell that touches the axis and `1` on the other cells, so one formulation
covers both kinds of cells. Two statements say that each component of a gradient mode, and
of a velocity mode, is measurable on the rectangle and square integrable there with the line
weight. The third is a form of the fundamental theorem of calculus on the lines
`z = const`: for almost every `z` the velocity mode agrees, for almost every `r`, with a
function that is continuous on `(r₁, r₂]` and whose increments are the integrals of the
radial gradient mode.

## Main results

The module has definitions only.

* **definition** `Breakdown.CellCert.CellAnalysis.ModeGradSquareStatement`: for every cell
  box `K`, every field of second order `(v, G, H)` of order `m`, every `n` and all `a`, `b`,
  the function `gradMode m n G a b` is almost everywhere strongly measurable on `K.rect`,
  and `lineWeight r · ‖gradMode m n G a b‖²` is integrable on `K.rect`.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeVelSquareStatement`: the same for the
  components `modeVec m n v r z a` of the velocity modes.
* **definition** `Breakdown.CellCert.CellAnalysis.ModeRadialLineStatement`: for every cell
  box, field of second order, `n` and `a`, and for almost every `z ∈ [z₁, z₂]`, there is
  `f : ℝ → ℂ` with `f y = f x + ∫_x^y gradMode m n G a 0 (t, z) dt` for `x, y ∈ (r₁, r₂]`,
  continuous on `(r₁, r₂]`, such that the gradient mode is measurable on `[r₁, r₂]`,
  `lineWeight · ‖gradMode m n G a 0 (·, z)‖²` and `lineWeight · ‖f‖²` are integrable on
  `[r₁, r₂]`, and `r ↦ modeVec m n v r z a` equals `f` almost everywhere on `[r₁, r₂]`.

One further definition, a weighted projection of a function on an interval to the
polynomials of a bounded degree, is not listed.

## Relations

The module imports `NavierStokes.Unforced.FracCell.CellDataDefs`. The first two statements
are proved in `NavierStokes.Unforced.FracCell.ModeGradSquare`
(`Breakdown.CellCert.CellAnalysis.modeGradSquare`) and in
`NavierStokes.Unforced.FracCell.ModeVelSquare`
(`Breakdown.CellCert.CellAnalysis.modeVelSquare`). The third is derived from them and from
the weak identity in `r` by `Breakdown.CellCert.CellAnalysis.modeRadialLine_of` in
`NavierStokes.Unforced.FracCell.ModeRadialLine`, and it is used in
`NavierStokes.Unforced.FracCell.RadialAxisCross`. The module
`NavierStokes.Unforced.CertCell.LocalFieldDefs` of the cell layer imports this one.

## What stays open

Nothing is proved here; the first two statements are proved outright in the modules named
above. The third is derived from them and from `ModeRadialWeakStatement`, which
`Breakdown.CellCert.CellAnalysis.modeRadialWeak` proves.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def ModeRadialLineStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField m v G H → ∀ (n : ℤ) (a : Fin 3),
        ∀ᵐ z ∂(volume.restrict (Set.Icc K.z₁ K.z₂)), ∃ f : ℝ → ℂ,
          (∀ x ∈ Set.Ioc K.r₁ K.r₂, ∀ y ∈ Set.Ioc K.r₁ K.r₂,
            f y = f x + ∫ t in x..y, gradMode m n G a 0 (t, z)) ∧
          ContinuousOn f (Set.Ioc K.r₁ K.r₂) ∧
          AEStronglyMeasurable (fun r => gradMode m n G a 0 (r, z)) (volume.restrict (Set.Icc K.r₁ K.r₂)) ∧
          IntegrableOn (fun r => K.lineWeight r * ‖gradMode m n G a 0 (r, z)‖ ^ 2) (Set.Icc K.r₁ K.r₂) ∧
          IntegrableOn (fun r => K.lineWeight r * ‖f r‖ ^ 2) (Set.Icc K.r₁ K.r₂) ∧
          (fun r => modeVec m n v r z a) =ᵐ[volume.restrict (Set.Icc K.r₁ K.r₂)] f

def ModeGradSquareStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField m v G H → ∀ (n : ℤ) (a b : Fin 3),
        AEStronglyMeasurable (gradMode m n G a b) (volume.restrict K.rect) ∧
        IntegrableOn (fun p => K.lineWeight p.1 * ‖gradMode m n G a b p‖ ^ 2) K.rect

def ModeVelSquareStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField m v G H → ∀ (n : ℤ) (a : Fin 3),
        AEStronglyMeasurable (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) (volume.restrict K.rect) ∧
        IntegrableOn (fun p : ℝ × ℝ => K.lineWeight p.1 * ‖modeVec m n v p.1 p.2 a‖ ^ 2) K.rect

end CellAnalysis

end CellCert

end Breakdown
