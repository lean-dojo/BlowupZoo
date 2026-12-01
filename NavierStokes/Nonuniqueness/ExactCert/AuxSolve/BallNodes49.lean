/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes37

/-!
# The nodes 8 to 15 of the panel 12 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `12`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `37` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 12 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab392 : ℕ := kernel_nat% (solveBallGroup 12 8)

/-- At the node `8` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node392 : solveBallRowsCheck 12 8 solveBallTab392 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut392 : ℕ :=
  kernel_nat% (solveBallBlock 12 8 solveBallTab392)

/-- At the node `8` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node392 :
    solveBallOutputCheck 12 8 solveBallTab392 solveBallNodeOut392 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab393 : ℕ := kernel_nat% (solveBallGroup 12 9)

/-- At the node `9` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node393 : solveBallRowsCheck 12 9 solveBallTab393 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut393 : ℕ :=
  kernel_nat% (solveBallBlock 12 9 solveBallTab393)

/-- At the node `9` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node393 :
    solveBallOutputCheck 12 9 solveBallTab393 solveBallNodeOut393 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab394 : ℕ := kernel_nat% (solveBallGroup 12 10)

/-- At the node `10` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node394 : solveBallRowsCheck 12 10 solveBallTab394 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut394 : ℕ :=
  kernel_nat% (solveBallBlock 12 10 solveBallTab394)

/-- At the node `10` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node394 :
    solveBallOutputCheck 12 10 solveBallTab394 solveBallNodeOut394 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab395 : ℕ := kernel_nat% (solveBallGroup 12 11)

/-- At the node `11` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node395 : solveBallRowsCheck 12 11 solveBallTab395 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut395 : ℕ :=
  kernel_nat% (solveBallBlock 12 11 solveBallTab395)

/-- At the node `11` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node395 :
    solveBallOutputCheck 12 11 solveBallTab395 solveBallNodeOut395 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab396 : ℕ := kernel_nat% (solveBallGroup 12 12)

/-- At the node `12` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node396 : solveBallRowsCheck 12 12 solveBallTab396 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut396 : ℕ :=
  kernel_nat% (solveBallBlock 12 12 solveBallTab396)

/-- At the node `12` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node396 :
    solveBallOutputCheck 12 12 solveBallTab396 solveBallNodeOut396 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab397 : ℕ := kernel_nat% (solveBallGroup 12 13)

/-- At the node `13` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node397 : solveBallRowsCheck 12 13 solveBallTab397 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut397 : ℕ :=
  kernel_nat% (solveBallBlock 12 13 solveBallTab397)

/-- At the node `13` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node397 :
    solveBallOutputCheck 12 13 solveBallTab397 solveBallNodeOut397 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab398 : ℕ := kernel_nat% (solveBallGroup 12 14)

/-- At the node `14` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node398 : solveBallRowsCheck 12 14 solveBallTab398 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut398 : ℕ :=
  kernel_nat% (solveBallBlock 12 14 solveBallTab398)

/-- At the node `14` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node398 :
    solveBallOutputCheck 12 14 solveBallTab398 solveBallNodeOut398 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab399 : ℕ := kernel_nat% (solveBallGroup 12 15)

/-- At the node `15` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node399 : solveBallRowsCheck 12 15 solveBallTab399 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut399 : ℕ :=
  kernel_nat% (solveBallBlock 12 15 solveBallTab399)

/-- At the node `15` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node399 :
    solveBallOutputCheck 12 15 solveBallTab399 solveBallNodeOut399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
