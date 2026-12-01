/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshTailRadial
public import NavierStokes.Unforced.FracCell.MeshTailHeight
import PDE.Analysis.Scalar.Sums

/-!
# The tail bound at a fixed angle: the radial and the height branch together

## Motivation

A pair of indices `(j, l)` has degree above `D` when `j > D` or `l > D`. The tail bound at a
fixed angle is proved separately for the two cases. This module adds them
(`AngleSliceStatement`). It serves the analogue with fractional dissipation
(question `unforced`), in the cell calculus.

## The idea

For nonnegative numbers `x j l`, the sum over a finite set of pairs with `D < max j l` is at
most the sum over the pairs with `D < j` plus the sum over the pairs with `D < l`, where both
are taken over the product of the two projections of the set. The first is bounded by
`RadialBranchStatement`, the second by `HeightBranchStatement`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.angleSlice_holds`: `AngleSliceStatement` holds: for a
  cell box with bases, a tail family with `IsTailRegular` and `IsTailBounds`, an array `w`, a
  finite set `F` of index pairs and an angle `θ` at which the multipliers are measurable in
  the point, the weighted sum of the squared coefficients of degree above `D` in `F` of the
  angle field is at most the radial bound plus the height bound.
* **all** `Breakdown.CellCert.CellAnalysis.angleSlice_of`: the same from `RadialBranchStatement`
  and `HeightBranchStatement` as hypotheses.

## Relations

The three statements are defined in `NavierStokes.Unforced.FracCell.MeshTailSt`. The proof
uses `Breakdown.CellCert.CellAnalysis.radialBranch_holds` and
`Breakdown.CellCert.CellAnalysis.heightBranch_holds`. The result is used by
`NavierStokes.Unforced.FracCell.MeshTailAngle`.

The module uses the shared lemmas `PDE.Analysis.sum_ite_lt_max_le_add` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

Nothing: the statement is proved for every tail family with the two properties.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace MeshTailSlice

end MeshTailSlice

open MeshTailSlice in
theorem angleSlice_of (hR : RadialBranchStatement) (hH : HeightBranchStatement) : AngleSliceStatement := by
  intro K B hK hB m D I O _ _ T hreg hb w F θ hθ
  refine le_trans ?_ (add_le_add (hR K B hK hB m D T hreg hb w (F.image Prod.fst) (F.image Prod.snd) θ hθ)
    (hH K B hK hB m D T hreg hb w (F.image Prod.fst) (F.image Prod.snd) θ hθ))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sum_ite_lt_max_le_add D F (fun j l => ‖B.coef K (fun p => T.angleField m B w o p θ) j l‖ ^ 2) (fun j l => by positivity)) (hb.outWeight_nonneg o)

theorem angleSlice_holds : AngleSliceStatement := angleSlice_of radialBranch_holds heightBranch_holds

end CellAnalysis

end CellCert

end Breakdown
