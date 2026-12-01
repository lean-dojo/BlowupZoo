/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes96

/-!
# The nodes 0 to 7 of the panel 27 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `27`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `96` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 27 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab864 : ℕ := kernel_nat% (solveBallGroup 27 0)

/-- At the node `0` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node864 : solveBallRowsCheck 27 0 solveBallTab864 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut864 : ℕ :=
  kernel_nat% (solveBallBlock 27 0 solveBallTab864)

/-- At the node `0` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node864 :
    solveBallOutputCheck 27 0 solveBallTab864 solveBallNodeOut864 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab865 : ℕ := kernel_nat% (solveBallGroup 27 1)

/-- At the node `1` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node865 : solveBallRowsCheck 27 1 solveBallTab865 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut865 : ℕ :=
  kernel_nat% (solveBallBlock 27 1 solveBallTab865)

/-- At the node `1` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node865 :
    solveBallOutputCheck 27 1 solveBallTab865 solveBallNodeOut865 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab866 : ℕ := kernel_nat% (solveBallGroup 27 2)

/-- At the node `2` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node866 : solveBallRowsCheck 27 2 solveBallTab866 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut866 : ℕ :=
  kernel_nat% (solveBallBlock 27 2 solveBallTab866)

/-- At the node `2` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node866 :
    solveBallOutputCheck 27 2 solveBallTab866 solveBallNodeOut866 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab867 : ℕ := kernel_nat% (solveBallGroup 27 3)

/-- At the node `3` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node867 : solveBallRowsCheck 27 3 solveBallTab867 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut867 : ℕ :=
  kernel_nat% (solveBallBlock 27 3 solveBallTab867)

/-- At the node `3` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node867 :
    solveBallOutputCheck 27 3 solveBallTab867 solveBallNodeOut867 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab868 : ℕ := kernel_nat% (solveBallGroup 27 4)

/-- At the node `4` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node868 : solveBallRowsCheck 27 4 solveBallTab868 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut868 : ℕ :=
  kernel_nat% (solveBallBlock 27 4 solveBallTab868)

/-- At the node `4` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node868 :
    solveBallOutputCheck 27 4 solveBallTab868 solveBallNodeOut868 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab869 : ℕ := kernel_nat% (solveBallGroup 27 5)

/-- At the node `5` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node869 : solveBallRowsCheck 27 5 solveBallTab869 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut869 : ℕ :=
  kernel_nat% (solveBallBlock 27 5 solveBallTab869)

/-- At the node `5` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node869 :
    solveBallOutputCheck 27 5 solveBallTab869 solveBallNodeOut869 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab870 : ℕ := kernel_nat% (solveBallGroup 27 6)

/-- At the node `6` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node870 : solveBallRowsCheck 27 6 solveBallTab870 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut870 : ℕ :=
  kernel_nat% (solveBallBlock 27 6 solveBallTab870)

/-- At the node `6` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node870 :
    solveBallOutputCheck 27 6 solveBallTab870 solveBallNodeOut870 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab871 : ℕ := kernel_nat% (solveBallGroup 27 7)

/-- At the node `7` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node871 : solveBallRowsCheck 27 7 solveBallTab871 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut871 : ℕ :=
  kernel_nat% (solveBallBlock 27 7 solveBallTab871)

/-- At the node `7` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node871 :
    solveBallOutputCheck 27 7 solveBallTab871 solveBallNodeOut871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
