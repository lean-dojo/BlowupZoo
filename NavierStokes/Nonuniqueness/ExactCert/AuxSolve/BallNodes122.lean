/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes110

/-!
# The nodes 16 to 23 of the panel 30 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `30`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `110` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 30 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab976 : ℕ := kernel_nat% (solveBallGroup 30 16)

/-- At the node `16` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node976 : solveBallRowsCheck 30 16 solveBallTab976 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut976 : ℕ :=
  kernel_nat% (solveBallBlock 30 16 solveBallTab976)

/-- At the node `16` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node976 :
    solveBallOutputCheck 30 16 solveBallTab976 solveBallNodeOut976 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab977 : ℕ := kernel_nat% (solveBallGroup 30 17)

/-- At the node `17` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node977 : solveBallRowsCheck 30 17 solveBallTab977 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut977 : ℕ :=
  kernel_nat% (solveBallBlock 30 17 solveBallTab977)

/-- At the node `17` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node977 :
    solveBallOutputCheck 30 17 solveBallTab977 solveBallNodeOut977 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab978 : ℕ := kernel_nat% (solveBallGroup 30 18)

/-- At the node `18` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node978 : solveBallRowsCheck 30 18 solveBallTab978 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut978 : ℕ :=
  kernel_nat% (solveBallBlock 30 18 solveBallTab978)

/-- At the node `18` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node978 :
    solveBallOutputCheck 30 18 solveBallTab978 solveBallNodeOut978 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab979 : ℕ := kernel_nat% (solveBallGroup 30 19)

/-- At the node `19` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node979 : solveBallRowsCheck 30 19 solveBallTab979 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut979 : ℕ :=
  kernel_nat% (solveBallBlock 30 19 solveBallTab979)

/-- At the node `19` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node979 :
    solveBallOutputCheck 30 19 solveBallTab979 solveBallNodeOut979 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab980 : ℕ := kernel_nat% (solveBallGroup 30 20)

/-- At the node `20` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node980 : solveBallRowsCheck 30 20 solveBallTab980 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut980 : ℕ :=
  kernel_nat% (solveBallBlock 30 20 solveBallTab980)

/-- At the node `20` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node980 :
    solveBallOutputCheck 30 20 solveBallTab980 solveBallNodeOut980 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab981 : ℕ := kernel_nat% (solveBallGroup 30 21)

/-- At the node `21` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node981 : solveBallRowsCheck 30 21 solveBallTab981 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut981 : ℕ :=
  kernel_nat% (solveBallBlock 30 21 solveBallTab981)

/-- At the node `21` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node981 :
    solveBallOutputCheck 30 21 solveBallTab981 solveBallNodeOut981 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab982 : ℕ := kernel_nat% (solveBallGroup 30 22)

/-- At the node `22` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node982 : solveBallRowsCheck 30 22 solveBallTab982 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut982 : ℕ :=
  kernel_nat% (solveBallBlock 30 22 solveBallTab982)

/-- At the node `22` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node982 :
    solveBallOutputCheck 30 22 solveBallTab982 solveBallNodeOut982 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab983 : ℕ := kernel_nat% (solveBallGroup 30 23)

/-- At the node `23` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node983 : solveBallRowsCheck 30 23 solveBallTab983 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut983 : ℕ :=
  kernel_nat% (solveBallBlock 30 23 solveBallTab983)

/-- At the node `23` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node983 :
    solveBallOutputCheck 30 23 solveBallTab983 solveBallNodeOut983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
