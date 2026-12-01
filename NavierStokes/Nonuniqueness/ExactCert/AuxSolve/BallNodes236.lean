/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes224

/-!
# The nodes 0 to 7 of the panel 59 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `59`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `224` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 59 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1888 : ℕ := kernel_nat% (solveBallGroup 59 0)

/-- At the node `0` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1888 : solveBallRowsCheck 59 0 solveBallTab1888 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1888 : ℕ :=
  kernel_nat% (solveBallBlock 59 0 solveBallTab1888)

/-- At the node `0` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1888 :
    solveBallOutputCheck 59 0 solveBallTab1888 solveBallNodeOut1888 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1889 : ℕ := kernel_nat% (solveBallGroup 59 1)

/-- At the node `1` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1889 : solveBallRowsCheck 59 1 solveBallTab1889 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1889 : ℕ :=
  kernel_nat% (solveBallBlock 59 1 solveBallTab1889)

/-- At the node `1` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1889 :
    solveBallOutputCheck 59 1 solveBallTab1889 solveBallNodeOut1889 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1890 : ℕ := kernel_nat% (solveBallGroup 59 2)

/-- At the node `2` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1890 : solveBallRowsCheck 59 2 solveBallTab1890 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1890 : ℕ :=
  kernel_nat% (solveBallBlock 59 2 solveBallTab1890)

/-- At the node `2` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1890 :
    solveBallOutputCheck 59 2 solveBallTab1890 solveBallNodeOut1890 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1891 : ℕ := kernel_nat% (solveBallGroup 59 3)

/-- At the node `3` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1891 : solveBallRowsCheck 59 3 solveBallTab1891 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1891 : ℕ :=
  kernel_nat% (solveBallBlock 59 3 solveBallTab1891)

/-- At the node `3` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1891 :
    solveBallOutputCheck 59 3 solveBallTab1891 solveBallNodeOut1891 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1892 : ℕ := kernel_nat% (solveBallGroup 59 4)

/-- At the node `4` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1892 : solveBallRowsCheck 59 4 solveBallTab1892 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1892 : ℕ :=
  kernel_nat% (solveBallBlock 59 4 solveBallTab1892)

/-- At the node `4` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1892 :
    solveBallOutputCheck 59 4 solveBallTab1892 solveBallNodeOut1892 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1893 : ℕ := kernel_nat% (solveBallGroup 59 5)

/-- At the node `5` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1893 : solveBallRowsCheck 59 5 solveBallTab1893 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1893 : ℕ :=
  kernel_nat% (solveBallBlock 59 5 solveBallTab1893)

/-- At the node `5` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1893 :
    solveBallOutputCheck 59 5 solveBallTab1893 solveBallNodeOut1893 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1894 : ℕ := kernel_nat% (solveBallGroup 59 6)

/-- At the node `6` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1894 : solveBallRowsCheck 59 6 solveBallTab1894 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1894 : ℕ :=
  kernel_nat% (solveBallBlock 59 6 solveBallTab1894)

/-- At the node `6` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1894 :
    solveBallOutputCheck 59 6 solveBallTab1894 solveBallNodeOut1894 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1895 : ℕ := kernel_nat% (solveBallGroup 59 7)

/-- At the node `7` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1895 : solveBallRowsCheck 59 7 solveBallTab1895 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1895 : ℕ :=
  kernel_nat% (solveBallBlock 59 7 solveBallTab1895)

/-- At the node `7` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1895 :
    solveBallOutputCheck 59 7 solveBallTab1895 solveBallNodeOut1895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
