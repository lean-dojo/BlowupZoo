/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshTailSt
public import NavierStokes.Unforced.FracCell.MeshTailFinite
public import PDE.Analysis.Topology.Series

/-!
# The tail majorant: from finite sets of coefficients to the infinite sum

## Motivation

The far part of the cell form is bounded through `TailMajorantStatement`: for a tail family
with bounds, the weighted sum over all coefficients of degree above `D` of the output modes
is at most the majorant of the input. This module closes that statement. It serves the
analogue with fractional dissipation (question `unforced`), in the cell calculus.

## The idea

`TailFiniteStatement` is the same inequality with the sum over a finite set of index pairs.
The terms are nonnegative. A family of nonnegative terms whose finite sums are bounded is
summable, and its sum is at most the bound. The weights of the outputs are nonnegative and
the outer sums are finite, so the infinite sums can be exchanged with them, and the bound for
every finite set gives the bound for the infinite sum.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.tailMajorant_holds`: `TailMajorantStatement` holds:
  for a cell box with bases, `m ≥ 1`, a degree `D`, a tail family with `IsTailRegular` and
  `IsTailBounds`, and every coefficient array `w`, the sum over the outputs `o` of
  `outWeight o` times the sum over the output modes of `farCoefSum` is at most `T.majorant w`.
* **all** `Breakdown.CellCert.CellAnalysis.tailMajorant_of`: the same from `TailFiniteStatement`
  as a hypothesis.

## Relations

`Breakdown.CellCert.CellAnalysis.TailMajorantStatement` is defined in
`NavierStokes.Unforced.FracCell.MeshDefs` and
`Breakdown.CellCert.CellAnalysis.TailFiniteStatement` in
`NavierStokes.Unforced.FracCell.MeshTailSt`. The proof uses
`Breakdown.CellCert.CellAnalysis.tailFinite_holds`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` feeds `tailMajorant_holds` into
`Breakdown.CellCert.CellAnalysis.farMajorant_of`.

The module uses the shared lemmas `PDE.Analysis.sum_mul_tsum_le_of_sum_le` of
`PDE.Analysis.Topology.Series`.

## What stays open

Nothing: the statement is proved for every tail family with the two properties. That the
families of a cell have bounds (`IsTailBounds`) is part of `IsFarMajorant`, which a cell
system supplies.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

theorem tailMajorant_of (h : TailFiniteStatement) : TailMajorantStatement := by
  intro K B hK hB m hm D I O _ _ T hreg hb w
  unfold farCoefSum
  exact sum_mul_tsum_le_of_sum_le T.outModes T.outWeight hb.outWeight_nonneg
    (fun o n jl => if D < max jl.1 jl.2 then ‖B.coef K (T.outputMode m B w o n) jl.1 jl.2‖ ^ 2 else 0)
    (fun o n jl => by split_ifs <;> positivity) (T.majorant w)
    (fun F => h K B hK hB m hm D T hreg hb w F)

theorem tailMajorant_holds : TailMajorantStatement := tailMajorant_of tailFinite_holds

end CellAnalysis

end CellCert

end Breakdown
