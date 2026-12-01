/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 0 to 7 of the panel 2 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `2`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 2 + i`, `0 ≤ i ≤ 7` (one example each): the literals
`solveBallTab{n}` and `solveBallNodeOut{n}` with the checks `solveBallRowsCheck_node{n}` and
`solveBallOutputCheck_node{n}`.

## Relations

`solveBallGroup`, `solveBallRowsCheck`, `solveBallBlock`, `solveBallOutputCheck` are of
`BallNodeCheck.lean`, the programs behind them of `BallBlockPrograms.lean`, and `kernel_nat%`
of `Upstream/SymLean/Numerics/KernelLiteral.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `0` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab64 : ℕ := kernel_nat% (solveBallGroup 2 0)

/-- At the node `0` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node64 : solveBallRowsCheck 2 0 solveBallTab64 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut64 : ℕ :=
  kernel_nat% (solveBallBlock 2 0 solveBallTab64)

/-- At the node `0` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node64 :
    solveBallOutputCheck 2 0 solveBallTab64 solveBallNodeOut64 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab65 : ℕ := kernel_nat% (solveBallGroup 2 1)

/-- At the node `1` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node65 : solveBallRowsCheck 2 1 solveBallTab65 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut65 : ℕ :=
  kernel_nat% (solveBallBlock 2 1 solveBallTab65)

/-- At the node `1` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node65 :
    solveBallOutputCheck 2 1 solveBallTab65 solveBallNodeOut65 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab66 : ℕ := kernel_nat% (solveBallGroup 2 2)

/-- At the node `2` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node66 : solveBallRowsCheck 2 2 solveBallTab66 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut66 : ℕ :=
  kernel_nat% (solveBallBlock 2 2 solveBallTab66)

/-- At the node `2` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node66 :
    solveBallOutputCheck 2 2 solveBallTab66 solveBallNodeOut66 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab67 : ℕ := kernel_nat% (solveBallGroup 2 3)

/-- At the node `3` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node67 : solveBallRowsCheck 2 3 solveBallTab67 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut67 : ℕ :=
  kernel_nat% (solveBallBlock 2 3 solveBallTab67)

/-- At the node `3` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node67 :
    solveBallOutputCheck 2 3 solveBallTab67 solveBallNodeOut67 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab68 : ℕ := kernel_nat% (solveBallGroup 2 4)

/-- At the node `4` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node68 : solveBallRowsCheck 2 4 solveBallTab68 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut68 : ℕ :=
  kernel_nat% (solveBallBlock 2 4 solveBallTab68)

/-- At the node `4` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node68 :
    solveBallOutputCheck 2 4 solveBallTab68 solveBallNodeOut68 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab69 : ℕ := kernel_nat% (solveBallGroup 2 5)

/-- At the node `5` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node69 : solveBallRowsCheck 2 5 solveBallTab69 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut69 : ℕ :=
  kernel_nat% (solveBallBlock 2 5 solveBallTab69)

/-- At the node `5` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node69 :
    solveBallOutputCheck 2 5 solveBallTab69 solveBallNodeOut69 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab70 : ℕ := kernel_nat% (solveBallGroup 2 6)

/-- At the node `6` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node70 : solveBallRowsCheck 2 6 solveBallTab70 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut70 : ℕ :=
  kernel_nat% (solveBallBlock 2 6 solveBallTab70)

/-- At the node `6` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node70 :
    solveBallOutputCheck 2 6 solveBallTab70 solveBallNodeOut70 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab71 : ℕ := kernel_nat% (solveBallGroup 2 7)

/-- At the node `7` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node71 : solveBallRowsCheck 2 7 solveBallTab71 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut71 : ℕ :=
  kernel_nat% (solveBallBlock 2 7 solveBallTab71)

/-- At the node `7` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node71 :
    solveBallOutputCheck 2 7 solveBallTab71 solveBallNodeOut71 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
