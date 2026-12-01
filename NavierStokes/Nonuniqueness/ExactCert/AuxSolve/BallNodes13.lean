/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes1

/-!
# The nodes 8 to 15 of the panel 3 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `3`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `1` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 3 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab104 : ℕ := kernel_nat% (solveBallGroup 3 8)

/-- At the node `8` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node104 : solveBallRowsCheck 3 8 solveBallTab104 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut104 : ℕ :=
  kernel_nat% (solveBallBlock 3 8 solveBallTab104)

/-- At the node `8` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node104 :
    solveBallOutputCheck 3 8 solveBallTab104 solveBallNodeOut104 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab105 : ℕ := kernel_nat% (solveBallGroup 3 9)

/-- At the node `9` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node105 : solveBallRowsCheck 3 9 solveBallTab105 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut105 : ℕ :=
  kernel_nat% (solveBallBlock 3 9 solveBallTab105)

/-- At the node `9` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node105 :
    solveBallOutputCheck 3 9 solveBallTab105 solveBallNodeOut105 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab106 : ℕ := kernel_nat% (solveBallGroup 3 10)

/-- At the node `10` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node106 : solveBallRowsCheck 3 10 solveBallTab106 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut106 : ℕ :=
  kernel_nat% (solveBallBlock 3 10 solveBallTab106)

/-- At the node `10` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node106 :
    solveBallOutputCheck 3 10 solveBallTab106 solveBallNodeOut106 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab107 : ℕ := kernel_nat% (solveBallGroup 3 11)

/-- At the node `11` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node107 : solveBallRowsCheck 3 11 solveBallTab107 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut107 : ℕ :=
  kernel_nat% (solveBallBlock 3 11 solveBallTab107)

/-- At the node `11` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node107 :
    solveBallOutputCheck 3 11 solveBallTab107 solveBallNodeOut107 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab108 : ℕ := kernel_nat% (solveBallGroup 3 12)

/-- At the node `12` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node108 : solveBallRowsCheck 3 12 solveBallTab108 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut108 : ℕ :=
  kernel_nat% (solveBallBlock 3 12 solveBallTab108)

/-- At the node `12` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node108 :
    solveBallOutputCheck 3 12 solveBallTab108 solveBallNodeOut108 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab109 : ℕ := kernel_nat% (solveBallGroup 3 13)

/-- At the node `13` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node109 : solveBallRowsCheck 3 13 solveBallTab109 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut109 : ℕ :=
  kernel_nat% (solveBallBlock 3 13 solveBallTab109)

/-- At the node `13` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node109 :
    solveBallOutputCheck 3 13 solveBallTab109 solveBallNodeOut109 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab110 : ℕ := kernel_nat% (solveBallGroup 3 14)

/-- At the node `14` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node110 : solveBallRowsCheck 3 14 solveBallTab110 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut110 : ℕ :=
  kernel_nat% (solveBallBlock 3 14 solveBallTab110)

/-- At the node `14` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node110 :
    solveBallOutputCheck 3 14 solveBallTab110 solveBallNodeOut110 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab111 : ℕ := kernel_nat% (solveBallGroup 3 15)

/-- At the node `15` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node111 : solveBallRowsCheck 3 15 solveBallTab111 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut111 : ℕ :=
  kernel_nat% (solveBallBlock 3 15 solveBallTab111)

/-- At the node `15` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node111 :
    solveBallOutputCheck 3 15 solveBallTab111 solveBallNodeOut111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
