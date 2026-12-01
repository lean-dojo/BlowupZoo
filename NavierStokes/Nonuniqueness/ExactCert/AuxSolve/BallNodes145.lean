/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes133

/-!
# The nodes 8 to 15 of the panel 36 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `36`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `133` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 36 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1160 : ℕ := kernel_nat% (solveBallGroup 36 8)

/-- At the node `8` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1160 : solveBallRowsCheck 36 8 solveBallTab1160 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1160 : ℕ :=
  kernel_nat% (solveBallBlock 36 8 solveBallTab1160)

/-- At the node `8` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1160 :
    solveBallOutputCheck 36 8 solveBallTab1160 solveBallNodeOut1160 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1161 : ℕ := kernel_nat% (solveBallGroup 36 9)

/-- At the node `9` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1161 : solveBallRowsCheck 36 9 solveBallTab1161 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1161 : ℕ :=
  kernel_nat% (solveBallBlock 36 9 solveBallTab1161)

/-- At the node `9` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1161 :
    solveBallOutputCheck 36 9 solveBallTab1161 solveBallNodeOut1161 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1162 : ℕ := kernel_nat% (solveBallGroup 36 10)

/-- At the node `10` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1162 : solveBallRowsCheck 36 10 solveBallTab1162 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1162 : ℕ :=
  kernel_nat% (solveBallBlock 36 10 solveBallTab1162)

/-- At the node `10` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1162 :
    solveBallOutputCheck 36 10 solveBallTab1162 solveBallNodeOut1162 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1163 : ℕ := kernel_nat% (solveBallGroup 36 11)

/-- At the node `11` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1163 : solveBallRowsCheck 36 11 solveBallTab1163 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1163 : ℕ :=
  kernel_nat% (solveBallBlock 36 11 solveBallTab1163)

/-- At the node `11` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1163 :
    solveBallOutputCheck 36 11 solveBallTab1163 solveBallNodeOut1163 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1164 : ℕ := kernel_nat% (solveBallGroup 36 12)

/-- At the node `12` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1164 : solveBallRowsCheck 36 12 solveBallTab1164 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1164 : ℕ :=
  kernel_nat% (solveBallBlock 36 12 solveBallTab1164)

/-- At the node `12` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1164 :
    solveBallOutputCheck 36 12 solveBallTab1164 solveBallNodeOut1164 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1165 : ℕ := kernel_nat% (solveBallGroup 36 13)

/-- At the node `13` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1165 : solveBallRowsCheck 36 13 solveBallTab1165 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1165 : ℕ :=
  kernel_nat% (solveBallBlock 36 13 solveBallTab1165)

/-- At the node `13` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1165 :
    solveBallOutputCheck 36 13 solveBallTab1165 solveBallNodeOut1165 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1166 : ℕ := kernel_nat% (solveBallGroup 36 14)

/-- At the node `14` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1166 : solveBallRowsCheck 36 14 solveBallTab1166 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1166 : ℕ :=
  kernel_nat% (solveBallBlock 36 14 solveBallTab1166)

/-- At the node `14` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1166 :
    solveBallOutputCheck 36 14 solveBallTab1166 solveBallNodeOut1166 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1167 : ℕ := kernel_nat% (solveBallGroup 36 15)

/-- At the node `15` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1167 : solveBallRowsCheck 36 15 solveBallTab1167 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1167 : ℕ :=
  kernel_nat% (solveBallBlock 36 15 solveBallTab1167)

/-- At the node `15` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1167 :
    solveBallOutputCheck 36 15 solveBallTab1167 solveBallNodeOut1167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
