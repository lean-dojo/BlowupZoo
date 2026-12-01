/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes49

/-!
# The nodes 8 to 15 of the panel 15 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `15`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `49` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 15 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab488 : ℕ := kernel_nat% (solveBallGroup 15 8)

/-- At the node `8` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node488 : solveBallRowsCheck 15 8 solveBallTab488 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut488 : ℕ :=
  kernel_nat% (solveBallBlock 15 8 solveBallTab488)

/-- At the node `8` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node488 :
    solveBallOutputCheck 15 8 solveBallTab488 solveBallNodeOut488 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab489 : ℕ := kernel_nat% (solveBallGroup 15 9)

/-- At the node `9` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node489 : solveBallRowsCheck 15 9 solveBallTab489 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut489 : ℕ :=
  kernel_nat% (solveBallBlock 15 9 solveBallTab489)

/-- At the node `9` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node489 :
    solveBallOutputCheck 15 9 solveBallTab489 solveBallNodeOut489 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab490 : ℕ := kernel_nat% (solveBallGroup 15 10)

/-- At the node `10` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node490 : solveBallRowsCheck 15 10 solveBallTab490 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut490 : ℕ :=
  kernel_nat% (solveBallBlock 15 10 solveBallTab490)

/-- At the node `10` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node490 :
    solveBallOutputCheck 15 10 solveBallTab490 solveBallNodeOut490 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab491 : ℕ := kernel_nat% (solveBallGroup 15 11)

/-- At the node `11` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node491 : solveBallRowsCheck 15 11 solveBallTab491 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut491 : ℕ :=
  kernel_nat% (solveBallBlock 15 11 solveBallTab491)

/-- At the node `11` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node491 :
    solveBallOutputCheck 15 11 solveBallTab491 solveBallNodeOut491 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab492 : ℕ := kernel_nat% (solveBallGroup 15 12)

/-- At the node `12` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node492 : solveBallRowsCheck 15 12 solveBallTab492 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut492 : ℕ :=
  kernel_nat% (solveBallBlock 15 12 solveBallTab492)

/-- At the node `12` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node492 :
    solveBallOutputCheck 15 12 solveBallTab492 solveBallNodeOut492 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab493 : ℕ := kernel_nat% (solveBallGroup 15 13)

/-- At the node `13` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node493 : solveBallRowsCheck 15 13 solveBallTab493 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut493 : ℕ :=
  kernel_nat% (solveBallBlock 15 13 solveBallTab493)

/-- At the node `13` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node493 :
    solveBallOutputCheck 15 13 solveBallTab493 solveBallNodeOut493 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab494 : ℕ := kernel_nat% (solveBallGroup 15 14)

/-- At the node `14` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node494 : solveBallRowsCheck 15 14 solveBallTab494 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut494 : ℕ :=
  kernel_nat% (solveBallBlock 15 14 solveBallTab494)

/-- At the node `14` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node494 :
    solveBallOutputCheck 15 14 solveBallTab494 solveBallNodeOut494 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab495 : ℕ := kernel_nat% (solveBallGroup 15 15)

/-- At the node `15` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node495 : solveBallRowsCheck 15 15 solveBallTab495 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut495 : ℕ :=
  kernel_nat% (solveBallBlock 15 15 solveBallTab495)

/-- At the node `15` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node495 :
    solveBallOutputCheck 15 15 solveBallTab495 solveBallNodeOut495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
