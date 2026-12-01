/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeDefs

/-!
# A radial amplitude field and two propositions for the curl potential of the stream keys

The modules that build the curl potential of the keys with azimuthal label zero share three
definitions. `Breakdown.CellReduction.Instantiation.radialAmpField` is the complex field
`y ↦ exp(i j Φ(|y|²)) t (1 - t)^e f(t, x) V y`, with the radial phase `Φ`, the chart coordinate `t`,
the height ratio `x` and a linear map `V`. `RadialAmpFieldRegular` says that it is `C¹` and decays
like `1/(1 + |y|)²` if `e ≥ 3`, `f` is `C¹` and `‖V‖ ≤ 1`; `PrimitiveSmoothHolds` says that
primitives in `x` of `C¹` functions of `(t, x)` are `C¹`.

## Motivation

The curl potential of the keys with azimuthal label zero is built in several modules. This
module holds the definition and the two propositions that they share, so that the proof
modules import the statements and not each other. It serves the cell chain, in the step from
a cell system to an extended certificate (question `unforced`).

## The idea

`radialAmpField P j e f V` is the complex vector field
`y ↦ e^{i j Φ(|y|²)} w(t) f(t, x) V y`, with the radial phase `Φ` of the shape parameters, the
chart coordinate `t`, the height ratio `x`, the weight polynomial `w = weightPoly 1 e` and a
linear map `V` of `ℝ³`. The first proposition says that this field is `C¹` and decays like
`1/(1 + |y|)²`, with its gradient like `1/(1 + |y|)³`, when `e ≥ 3`, `f` is `C¹` and
`‖V‖ ≤ 1`. The second says that the primitive `(t, x) ↦ ∫_{-1}^{x} g(t, u) du` of a `C¹`
function of two variables is `C¹`.

## Main results

The module has definitions only.

* **definition** `Breakdown.CellReduction.Instantiation.radialAmpField`: the field above.
* **definition** `Breakdown.CellReduction.Instantiation.RadialAmpFieldRegular`: the first
  proposition, for all valid shape parameters.
* **definition** `Breakdown.CellReduction.Instantiation.PrimitiveSmoothHolds`: the second
  proposition, for all `C¹` functions `g : ℝ × ℝ → ℂ`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.ShapeDefs`.
`Breakdown.CellReduction.Instantiation.radialAmpField_regular` and
`Breakdown.CellReduction.Instantiation.primitiveSmooth_holds` prove the two propositions.
`NavierStokes.Unforced.CellReduction.InstFieldPotentialStreamKey` uses the field.

## What stays open

Nothing is proved here. Both propositions are proved in
`NavierStokes.Unforced.CellReduction.InstFieldPotentialAmp` and
`NavierStokes.Unforced.CellReduction.InstFieldPotentialPrimitive`.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

/-- The complex vector field `y ↦ e^{i j Φ(|y|²)} w(t) f(t, x) V y` on `ℝ³`. Here `Φ` is the radial
phase of the shape parameters `P`, `t = chartCoord P y` the chart coordinate, `x = heightRatio y`
the height ratio, `w(t) = t (1 - t)^e`, and `V` is a linear map of `ℝ³`. -/
def radialAmpField (P : ShapeParams) (j : ℤ) (e : ℕ) (f : ℝ × ℝ → ℂ) (V : Space →L[ℝ] Space) (y : Space) :
    Fin 3 → ℂ :=
  (Complex.exp ((((j : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
      CellCert.GivenFields.weightPoly 1 e (chartCoord P y) *
      f (chartCoord P y, CellCert.GivenFields.heightRatio y)) • fun i => ((V y i : ℝ) : ℂ)

/-- The proposition that `radialAmpField P j e f V` is `C¹` and at most `C/(1 + |y|)²` for some `C`,
with gradient at most `C/(1 + |y|)³`. This is asked for valid shape parameters `P`, every integer
`j`, `e ≥ 3`, a `C¹` function `f` and a linear map `V` of `ℝ³` with `‖V‖ ≤ 1`. -/
def RadialAmpFieldRegular : Prop :=
  ∀ (P : ShapeParams) (j : ℤ) (e : ℕ) (f : ℝ × ℝ → ℂ) (V : Space →L[ℝ] Space), IsShapeParams P → 3 ≤ e →
    ContDiff ℝ 1 f → ‖V‖ ≤ 1 →
    ContDiff ℝ 1 (radialAmpField P j e f V) ∧ ∃ C : ℝ, ∀ y, ‖radialAmpField P j e f V y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ (radialAmpField P j e f V) y‖ ≤ C / (1 + ‖y‖) ^ 3

/-- The proposition that the primitive `(t, x) ↦ ∫_{-1}^{x} g(t, u) du` of a `C¹` function
`g : ℝ × ℝ → ℂ` is `C¹`. -/
def PrimitiveSmoothHolds : Prop :=
  ∀ g : ℝ × ℝ → ℂ, ContDiff ℝ 1 g → ContDiff ℝ 1 (fun z : ℝ × ℝ => ∫ u in (-1 : ℝ)..z.2, g (z.1, u))

end Instantiation

end CellReduction

end Breakdown
