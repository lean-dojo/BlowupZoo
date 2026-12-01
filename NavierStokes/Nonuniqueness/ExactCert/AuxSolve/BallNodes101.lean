/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes89

/-!
# The nodes 8 to 15 of the panel 25 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `25`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `89` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 25 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab808 : ℕ := kernel_nat% (solveBallGroup 25 8)

/-- At the node `8` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node808 : solveBallRowsCheck 25 8 solveBallTab808 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut808 : ℕ :=
  kernel_nat% (solveBallBlock 25 8 solveBallTab808)

/-- At the node `8` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node808 :
    solveBallOutputCheck 25 8 solveBallTab808 solveBallNodeOut808 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab809 : ℕ := kernel_nat% (solveBallGroup 25 9)

/-- At the node `9` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node809 : solveBallRowsCheck 25 9 solveBallTab809 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut809 : ℕ :=
  kernel_nat% (solveBallBlock 25 9 solveBallTab809)

/-- At the node `9` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node809 :
    solveBallOutputCheck 25 9 solveBallTab809 solveBallNodeOut809 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab810 : ℕ := kernel_nat% (solveBallGroup 25 10)

/-- At the node `10` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node810 : solveBallRowsCheck 25 10 solveBallTab810 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut810 : ℕ :=
  kernel_nat% (solveBallBlock 25 10 solveBallTab810)

/-- At the node `10` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node810 :
    solveBallOutputCheck 25 10 solveBallTab810 solveBallNodeOut810 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab811 : ℕ := kernel_nat% (solveBallGroup 25 11)

/-- At the node `11` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node811 : solveBallRowsCheck 25 11 solveBallTab811 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut811 : ℕ :=
  kernel_nat% (solveBallBlock 25 11 solveBallTab811)

/-- At the node `11` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node811 :
    solveBallOutputCheck 25 11 solveBallTab811 solveBallNodeOut811 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab812 : ℕ := kernel_nat% (solveBallGroup 25 12)

/-- At the node `12` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node812 : solveBallRowsCheck 25 12 solveBallTab812 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut812 : ℕ :=
  kernel_nat% (solveBallBlock 25 12 solveBallTab812)

/-- At the node `12` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node812 :
    solveBallOutputCheck 25 12 solveBallTab812 solveBallNodeOut812 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab813 : ℕ := kernel_nat% (solveBallGroup 25 13)

/-- At the node `13` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node813 : solveBallRowsCheck 25 13 solveBallTab813 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut813 : ℕ :=
  kernel_nat% (solveBallBlock 25 13 solveBallTab813)

/-- At the node `13` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node813 :
    solveBallOutputCheck 25 13 solveBallTab813 solveBallNodeOut813 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab814 : ℕ := kernel_nat% (solveBallGroup 25 14)

/-- At the node `14` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node814 : solveBallRowsCheck 25 14 solveBallTab814 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut814 : ℕ :=
  kernel_nat% (solveBallBlock 25 14 solveBallTab814)

/-- At the node `14` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node814 :
    solveBallOutputCheck 25 14 solveBallTab814 solveBallNodeOut814 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab815 : ℕ := kernel_nat% (solveBallGroup 25 15)

/-- At the node `15` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node815 : solveBallRowsCheck 25 15 solveBallTab815 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut815 : ℕ :=
  kernel_nat% (solveBallBlock 25 15 solveBallTab815)

/-- At the node `15` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node815 :
    solveBallOutputCheck 25 15 solveBallTab815 solveBallNodeOut815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
