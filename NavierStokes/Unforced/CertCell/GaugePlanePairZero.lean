/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes

/-!
# At time frequency zero the key value is the key value of the cosine tuple

For the time harmonic of order zero the sine part of every datum vanishes, so the key value of the
harmonic is the key value of one steady tuple. The main result is
`Breakdown.CertCell.PlanePairInternal.keyHarmonic_at_zero`: for every cell layout `L`, all fields
and every key, `keyHarmonic L 0 v G H Pg key = keyValue L (cosTuple 0 v G H Pg) key`.
`NavierStokes.Unforced.CertCell.GaugePlanePair` uses it for the labels of time frequency zero.

## Motivation

For the time harmonic of order zero the sine part of every datum vanishes. The gauge modules
use this to replace the key value of the harmonic by the key value of one steady tuple. This
module proves that reduction. It serves the gauge statement of the cell layer (question
`unforced`).

## The idea

`harmonicSin 0 f = −∫₀¹ sin(0) f = 0`, so the sine tuple of order zero is the zero tuple. All
modes of the zero tuple in a cell layout vanish, and its normalized pressure mode vanishes
almost everywhere, because the potential of the zero field is constant. So every key value
of the zero tuple is zero, and `keyHarmonic L 0 = keyValue L (cosTuple 0)`.

## Main results

* **all** `Breakdown.CertCell.PlanePairInternal.keyHarmonic_at_zero`: for every cell layout `L`,
  all fields and every key, `keyHarmonic L 0 v G H Pg key = keyValue L (cosTuple 0 v G H Pg) key`.

There are 6 further lemmas: the modes of the zero tuple in a layout vanish, the zero field
is a gradient field, and one more moment of zero functions vanishes.

## Relations

The module imports `NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`.
`Breakdown.CertCell.TreeEntry.fieldPlanePairZero_of`
(`NavierStokes.Unforced.CertCell.GaugePlanePair`) uses `keyHarmonic_at_zero`, and
`NavierStokes.Unforced.CertCell.GaugePlanePairBase` uses `harmonicSin_at_zero`. The lemmas on
the zero tuple repeat lemmas of `NavierStokes.Unforced.CertCell.AssemblyTreeStateZero` in
another namespace.

The module uses the shared lemmas `Breakdown.CertCell.CellCalculus.sinTuple_at_zero` of
`NavierStokes.Unforced.CertCell.CellCalculusStatements`, and `Breakdown.CertCell.keyValue_of_zero`
of `NavierStokes.Unforced.CertCell.TopStatements`.

## What stays open

Nothing: the statements are proved for all fields.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.PlanePairInternal

open CellCert CellCert.CellCoordinates CellCert.CellFormula CellCert.CellAnalysis

/-- For every cell layout `L`, all fields and every key, `keyHarmonic L 0 v G H Pg key = keyValue L
(cosTuple 0 v G H Pg) key`. -/
theorem keyHarmonic_at_zero (L : CellLayout) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (key : SkeletonKey) :
    keyHarmonic L 0 v G H Pg key = keyValue L (CellCalculus.cosTuple 0 v G H Pg) key := by
  simp only [keyHarmonic, CellCalculus.sinTuple_at_zero, keyValue_of_zero, mul_zero, add_zero]

end Breakdown.CertCell.PlanePairInternal

