/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes114

/-!
# The nodes 16 to 23 of the panel 31 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `114` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 31 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1008 : ℕ := kernel_nat% (solveBallGroup 31 16)

/-- At the node `16` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1008 : solveBallRowsCheck 31 16 solveBallTab1008 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1008 : ℕ :=
  kernel_nat% (solveBallBlock 31 16 solveBallTab1008)

/-- At the node `16` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1008 :
    solveBallOutputCheck 31 16 solveBallTab1008 solveBallNodeOut1008 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1009 : ℕ := kernel_nat% (solveBallGroup 31 17)

/-- At the node `17` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1009 : solveBallRowsCheck 31 17 solveBallTab1009 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1009 : ℕ :=
  kernel_nat% (solveBallBlock 31 17 solveBallTab1009)

/-- At the node `17` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1009 :
    solveBallOutputCheck 31 17 solveBallTab1009 solveBallNodeOut1009 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1010 : ℕ := kernel_nat% (solveBallGroup 31 18)

/-- At the node `18` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1010 : solveBallRowsCheck 31 18 solveBallTab1010 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1010 : ℕ :=
  kernel_nat% (solveBallBlock 31 18 solveBallTab1010)

/-- At the node `18` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1010 :
    solveBallOutputCheck 31 18 solveBallTab1010 solveBallNodeOut1010 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1011 : ℕ := kernel_nat% (solveBallGroup 31 19)

/-- At the node `19` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1011 : solveBallRowsCheck 31 19 solveBallTab1011 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1011 : ℕ :=
  kernel_nat% (solveBallBlock 31 19 solveBallTab1011)

/-- At the node `19` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1011 :
    solveBallOutputCheck 31 19 solveBallTab1011 solveBallNodeOut1011 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1012 : ℕ := kernel_nat% (solveBallGroup 31 20)

/-- At the node `20` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1012 : solveBallRowsCheck 31 20 solveBallTab1012 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1012 : ℕ :=
  kernel_nat% (solveBallBlock 31 20 solveBallTab1012)

/-- At the node `20` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1012 :
    solveBallOutputCheck 31 20 solveBallTab1012 solveBallNodeOut1012 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1013 : ℕ := kernel_nat% (solveBallGroup 31 21)

/-- At the node `21` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1013 : solveBallRowsCheck 31 21 solveBallTab1013 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1013 : ℕ :=
  kernel_nat% (solveBallBlock 31 21 solveBallTab1013)

/-- At the node `21` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1013 :
    solveBallOutputCheck 31 21 solveBallTab1013 solveBallNodeOut1013 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1014 : ℕ := kernel_nat% (solveBallGroup 31 22)

/-- At the node `22` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1014 : solveBallRowsCheck 31 22 solveBallTab1014 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1014 : ℕ :=
  kernel_nat% (solveBallBlock 31 22 solveBallTab1014)

/-- At the node `22` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1014 :
    solveBallOutputCheck 31 22 solveBallTab1014 solveBallNodeOut1014 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1015 : ℕ := kernel_nat% (solveBallGroup 31 23)

/-- At the node `23` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1015 : solveBallRowsCheck 31 23 solveBallTab1015 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1015 : ℕ :=
  kernel_nat% (solveBallBlock 31 23 solveBallTab1015)

/-- At the node `23` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1015 :
    solveBallOutputCheck 31 23 solveBallTab1015 solveBallNodeOut1015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
