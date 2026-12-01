/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes134

/-!
# The nodes 16 to 23 of the panel 36 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `134` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 36 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1168 : ℕ := kernel_nat% (solveBallGroup 36 16)

/-- At the node `16` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1168 : solveBallRowsCheck 36 16 solveBallTab1168 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1168 : ℕ :=
  kernel_nat% (solveBallBlock 36 16 solveBallTab1168)

/-- At the node `16` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1168 :
    solveBallOutputCheck 36 16 solveBallTab1168 solveBallNodeOut1168 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1169 : ℕ := kernel_nat% (solveBallGroup 36 17)

/-- At the node `17` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1169 : solveBallRowsCheck 36 17 solveBallTab1169 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1169 : ℕ :=
  kernel_nat% (solveBallBlock 36 17 solveBallTab1169)

/-- At the node `17` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1169 :
    solveBallOutputCheck 36 17 solveBallTab1169 solveBallNodeOut1169 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1170 : ℕ := kernel_nat% (solveBallGroup 36 18)

/-- At the node `18` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1170 : solveBallRowsCheck 36 18 solveBallTab1170 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1170 : ℕ :=
  kernel_nat% (solveBallBlock 36 18 solveBallTab1170)

/-- At the node `18` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1170 :
    solveBallOutputCheck 36 18 solveBallTab1170 solveBallNodeOut1170 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1171 : ℕ := kernel_nat% (solveBallGroup 36 19)

/-- At the node `19` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1171 : solveBallRowsCheck 36 19 solveBallTab1171 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1171 : ℕ :=
  kernel_nat% (solveBallBlock 36 19 solveBallTab1171)

/-- At the node `19` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1171 :
    solveBallOutputCheck 36 19 solveBallTab1171 solveBallNodeOut1171 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1172 : ℕ := kernel_nat% (solveBallGroup 36 20)

/-- At the node `20` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1172 : solveBallRowsCheck 36 20 solveBallTab1172 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1172 : ℕ :=
  kernel_nat% (solveBallBlock 36 20 solveBallTab1172)

/-- At the node `20` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1172 :
    solveBallOutputCheck 36 20 solveBallTab1172 solveBallNodeOut1172 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1173 : ℕ := kernel_nat% (solveBallGroup 36 21)

/-- At the node `21` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1173 : solveBallRowsCheck 36 21 solveBallTab1173 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1173 : ℕ :=
  kernel_nat% (solveBallBlock 36 21 solveBallTab1173)

/-- At the node `21` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1173 :
    solveBallOutputCheck 36 21 solveBallTab1173 solveBallNodeOut1173 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1174 : ℕ := kernel_nat% (solveBallGroup 36 22)

/-- At the node `22` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1174 : solveBallRowsCheck 36 22 solveBallTab1174 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1174 : ℕ :=
  kernel_nat% (solveBallBlock 36 22 solveBallTab1174)

/-- At the node `22` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1174 :
    solveBallOutputCheck 36 22 solveBallTab1174 solveBallNodeOut1174 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1175 : ℕ := kernel_nat% (solveBallGroup 36 23)

/-- At the node `23` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1175 : solveBallRowsCheck 36 23 solveBallTab1175 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1175 : ℕ :=
  kernel_nat% (solveBallBlock 36 23 solveBallTab1175)

/-- At the node `23` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1175 :
    solveBallOutputCheck 36 23 solveBallTab1175 solveBallNodeOut1175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
