/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes126

/-!
# The nodes 16 to 23 of the panel 34 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `34`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `126` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 34 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1104 : ℕ := kernel_nat% (solveBallGroup 34 16)

/-- At the node `16` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1104 : solveBallRowsCheck 34 16 solveBallTab1104 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1104 : ℕ :=
  kernel_nat% (solveBallBlock 34 16 solveBallTab1104)

/-- At the node `16` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1104 :
    solveBallOutputCheck 34 16 solveBallTab1104 solveBallNodeOut1104 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1105 : ℕ := kernel_nat% (solveBallGroup 34 17)

/-- At the node `17` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1105 : solveBallRowsCheck 34 17 solveBallTab1105 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1105 : ℕ :=
  kernel_nat% (solveBallBlock 34 17 solveBallTab1105)

/-- At the node `17` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1105 :
    solveBallOutputCheck 34 17 solveBallTab1105 solveBallNodeOut1105 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1106 : ℕ := kernel_nat% (solveBallGroup 34 18)

/-- At the node `18` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1106 : solveBallRowsCheck 34 18 solveBallTab1106 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1106 : ℕ :=
  kernel_nat% (solveBallBlock 34 18 solveBallTab1106)

/-- At the node `18` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1106 :
    solveBallOutputCheck 34 18 solveBallTab1106 solveBallNodeOut1106 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1107 : ℕ := kernel_nat% (solveBallGroup 34 19)

/-- At the node `19` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1107 : solveBallRowsCheck 34 19 solveBallTab1107 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1107 : ℕ :=
  kernel_nat% (solveBallBlock 34 19 solveBallTab1107)

/-- At the node `19` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1107 :
    solveBallOutputCheck 34 19 solveBallTab1107 solveBallNodeOut1107 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1108 : ℕ := kernel_nat% (solveBallGroup 34 20)

/-- At the node `20` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1108 : solveBallRowsCheck 34 20 solveBallTab1108 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1108 : ℕ :=
  kernel_nat% (solveBallBlock 34 20 solveBallTab1108)

/-- At the node `20` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1108 :
    solveBallOutputCheck 34 20 solveBallTab1108 solveBallNodeOut1108 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1109 : ℕ := kernel_nat% (solveBallGroup 34 21)

/-- At the node `21` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1109 : solveBallRowsCheck 34 21 solveBallTab1109 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1109 : ℕ :=
  kernel_nat% (solveBallBlock 34 21 solveBallTab1109)

/-- At the node `21` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1109 :
    solveBallOutputCheck 34 21 solveBallTab1109 solveBallNodeOut1109 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1110 : ℕ := kernel_nat% (solveBallGroup 34 22)

/-- At the node `22` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1110 : solveBallRowsCheck 34 22 solveBallTab1110 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1110 : ℕ :=
  kernel_nat% (solveBallBlock 34 22 solveBallTab1110)

/-- At the node `22` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1110 :
    solveBallOutputCheck 34 22 solveBallTab1110 solveBallNodeOut1110 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1111 : ℕ := kernel_nat% (solveBallGroup 34 23)

/-- At the node `23` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1111 : solveBallRowsCheck 34 23 solveBallTab1111 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1111 : ℕ :=
  kernel_nat% (solveBallBlock 34 23 solveBallTab1111)

/-- At the node `23` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1111 :
    solveBallOutputCheck 34 23 solveBallTab1111 solveBallNodeOut1111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
