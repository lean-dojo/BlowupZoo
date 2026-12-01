/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes112

/-!
# The nodes 0 to 7 of the panel 31 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `31`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `112` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 31 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab992 : ℕ := kernel_nat% (solveBallGroup 31 0)

/-- At the node `0` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node992 : solveBallRowsCheck 31 0 solveBallTab992 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut992 : ℕ :=
  kernel_nat% (solveBallBlock 31 0 solveBallTab992)

/-- At the node `0` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node992 :
    solveBallOutputCheck 31 0 solveBallTab992 solveBallNodeOut992 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab993 : ℕ := kernel_nat% (solveBallGroup 31 1)

/-- At the node `1` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node993 : solveBallRowsCheck 31 1 solveBallTab993 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut993 : ℕ :=
  kernel_nat% (solveBallBlock 31 1 solveBallTab993)

/-- At the node `1` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node993 :
    solveBallOutputCheck 31 1 solveBallTab993 solveBallNodeOut993 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab994 : ℕ := kernel_nat% (solveBallGroup 31 2)

/-- At the node `2` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node994 : solveBallRowsCheck 31 2 solveBallTab994 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut994 : ℕ :=
  kernel_nat% (solveBallBlock 31 2 solveBallTab994)

/-- At the node `2` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node994 :
    solveBallOutputCheck 31 2 solveBallTab994 solveBallNodeOut994 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab995 : ℕ := kernel_nat% (solveBallGroup 31 3)

/-- At the node `3` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node995 : solveBallRowsCheck 31 3 solveBallTab995 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut995 : ℕ :=
  kernel_nat% (solveBallBlock 31 3 solveBallTab995)

/-- At the node `3` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node995 :
    solveBallOutputCheck 31 3 solveBallTab995 solveBallNodeOut995 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab996 : ℕ := kernel_nat% (solveBallGroup 31 4)

/-- At the node `4` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node996 : solveBallRowsCheck 31 4 solveBallTab996 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut996 : ℕ :=
  kernel_nat% (solveBallBlock 31 4 solveBallTab996)

/-- At the node `4` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node996 :
    solveBallOutputCheck 31 4 solveBallTab996 solveBallNodeOut996 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab997 : ℕ := kernel_nat% (solveBallGroup 31 5)

/-- At the node `5` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node997 : solveBallRowsCheck 31 5 solveBallTab997 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut997 : ℕ :=
  kernel_nat% (solveBallBlock 31 5 solveBallTab997)

/-- At the node `5` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node997 :
    solveBallOutputCheck 31 5 solveBallTab997 solveBallNodeOut997 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab998 : ℕ := kernel_nat% (solveBallGroup 31 6)

/-- At the node `6` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node998 : solveBallRowsCheck 31 6 solveBallTab998 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut998 : ℕ :=
  kernel_nat% (solveBallBlock 31 6 solveBallTab998)

/-- At the node `6` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node998 :
    solveBallOutputCheck 31 6 solveBallTab998 solveBallNodeOut998 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab999 : ℕ := kernel_nat% (solveBallGroup 31 7)

/-- At the node `7` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node999 : solveBallRowsCheck 31 7 solveBallTab999 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut999 : ℕ :=
  kernel_nat% (solveBallBlock 31 7 solveBallTab999)

/-- At the node `7` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node999 :
    solveBallOutputCheck 31 7 solveBallTab999 solveBallNodeOut999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
