/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTables

/-!
# The kernel of the ball cross integrals of a family of stored fields

The velocity rows of the ball cross integrals are formed from the data rows of the sources `0`,
`1`, `2` of a residual kernel (`Determinant.velBallStage`). `velKernelOf T S` is the residual
kernel of the route with the data rows `T src m` of these sources, stored from the last row
(`velRows T src`), and their sums `S src`; the rest of the record (the trigonometric table, the
families, the widths) is that of the route, so the series of the velocity passes are those of the
route. The data of a shifted family are its energy data rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open NavierStokes.Nonuniqueness.Determinant

/-- The data rows `T src m`, `m < nrows src`, of the source `src`, stored from the last row. -/
def velRows (T : ℕ → ℕ → ℕ) (src : ℕ) : List ℕ :=
  (List.range (residualKernel.nrows src)).reverse.map (T src)

/-- The residual kernel of the route with the data rows `T` and their sums `S`. -/
def velKernelOf (T : ℕ → ℕ → ℕ) (S : ℕ → ℕ) : ResidualKernel :=
  { residualKernel with data := velRows T, dataSum := S }

end NavierStokes.Nonuniqueness.Shifted
