/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes9

/-!
# The nodes 8 to 15 of the panel 5 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `5`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `9` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 5 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab168 : ℕ := kernel_nat% (solveBallGroup 5 8)

/-- At the node `8` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node168 : solveBallRowsCheck 5 8 solveBallTab168 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut168 : ℕ :=
  kernel_nat% (solveBallBlock 5 8 solveBallTab168)

/-- At the node `8` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node168 :
    solveBallOutputCheck 5 8 solveBallTab168 solveBallNodeOut168 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab169 : ℕ := kernel_nat% (solveBallGroup 5 9)

/-- At the node `9` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node169 : solveBallRowsCheck 5 9 solveBallTab169 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut169 : ℕ :=
  kernel_nat% (solveBallBlock 5 9 solveBallTab169)

/-- At the node `9` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node169 :
    solveBallOutputCheck 5 9 solveBallTab169 solveBallNodeOut169 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab170 : ℕ := kernel_nat% (solveBallGroup 5 10)

/-- At the node `10` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node170 : solveBallRowsCheck 5 10 solveBallTab170 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut170 : ℕ :=
  kernel_nat% (solveBallBlock 5 10 solveBallTab170)

/-- At the node `10` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node170 :
    solveBallOutputCheck 5 10 solveBallTab170 solveBallNodeOut170 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab171 : ℕ := kernel_nat% (solveBallGroup 5 11)

/-- At the node `11` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node171 : solveBallRowsCheck 5 11 solveBallTab171 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut171 : ℕ :=
  kernel_nat% (solveBallBlock 5 11 solveBallTab171)

/-- At the node `11` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node171 :
    solveBallOutputCheck 5 11 solveBallTab171 solveBallNodeOut171 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab172 : ℕ := kernel_nat% (solveBallGroup 5 12)

/-- At the node `12` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node172 : solveBallRowsCheck 5 12 solveBallTab172 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut172 : ℕ :=
  kernel_nat% (solveBallBlock 5 12 solveBallTab172)

/-- At the node `12` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node172 :
    solveBallOutputCheck 5 12 solveBallTab172 solveBallNodeOut172 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab173 : ℕ := kernel_nat% (solveBallGroup 5 13)

/-- At the node `13` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node173 : solveBallRowsCheck 5 13 solveBallTab173 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut173 : ℕ :=
  kernel_nat% (solveBallBlock 5 13 solveBallTab173)

/-- At the node `13` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node173 :
    solveBallOutputCheck 5 13 solveBallTab173 solveBallNodeOut173 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab174 : ℕ := kernel_nat% (solveBallGroup 5 14)

/-- At the node `14` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node174 : solveBallRowsCheck 5 14 solveBallTab174 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut174 : ℕ :=
  kernel_nat% (solveBallBlock 5 14 solveBallTab174)

/-- At the node `14` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node174 :
    solveBallOutputCheck 5 14 solveBallTab174 solveBallNodeOut174 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab175 : ℕ := kernel_nat% (solveBallGroup 5 15)

/-- At the node `15` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node175 : solveBallRowsCheck 5 15 solveBallTab175 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut175 : ℕ :=
  kernel_nat% (solveBallBlock 5 15 solveBallTab175)

/-- At the node `15` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node175 :
    solveBallOutputCheck 5 15 solveBallTab175 solveBallNodeOut175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
