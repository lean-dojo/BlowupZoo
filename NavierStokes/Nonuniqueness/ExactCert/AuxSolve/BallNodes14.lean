/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes2

/-!
# The nodes 16 to 23 of the panel 3 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `2` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 3 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab112 : ℕ := kernel_nat% (solveBallGroup 3 16)

/-- At the node `16` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node112 : solveBallRowsCheck 3 16 solveBallTab112 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut112 : ℕ :=
  kernel_nat% (solveBallBlock 3 16 solveBallTab112)

/-- At the node `16` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node112 :
    solveBallOutputCheck 3 16 solveBallTab112 solveBallNodeOut112 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab113 : ℕ := kernel_nat% (solveBallGroup 3 17)

/-- At the node `17` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node113 : solveBallRowsCheck 3 17 solveBallTab113 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut113 : ℕ :=
  kernel_nat% (solveBallBlock 3 17 solveBallTab113)

/-- At the node `17` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node113 :
    solveBallOutputCheck 3 17 solveBallTab113 solveBallNodeOut113 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab114 : ℕ := kernel_nat% (solveBallGroup 3 18)

/-- At the node `18` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node114 : solveBallRowsCheck 3 18 solveBallTab114 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut114 : ℕ :=
  kernel_nat% (solveBallBlock 3 18 solveBallTab114)

/-- At the node `18` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node114 :
    solveBallOutputCheck 3 18 solveBallTab114 solveBallNodeOut114 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab115 : ℕ := kernel_nat% (solveBallGroup 3 19)

/-- At the node `19` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node115 : solveBallRowsCheck 3 19 solveBallTab115 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut115 : ℕ :=
  kernel_nat% (solveBallBlock 3 19 solveBallTab115)

/-- At the node `19` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node115 :
    solveBallOutputCheck 3 19 solveBallTab115 solveBallNodeOut115 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab116 : ℕ := kernel_nat% (solveBallGroup 3 20)

/-- At the node `20` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node116 : solveBallRowsCheck 3 20 solveBallTab116 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut116 : ℕ :=
  kernel_nat% (solveBallBlock 3 20 solveBallTab116)

/-- At the node `20` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node116 :
    solveBallOutputCheck 3 20 solveBallTab116 solveBallNodeOut116 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab117 : ℕ := kernel_nat% (solveBallGroup 3 21)

/-- At the node `21` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node117 : solveBallRowsCheck 3 21 solveBallTab117 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut117 : ℕ :=
  kernel_nat% (solveBallBlock 3 21 solveBallTab117)

/-- At the node `21` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node117 :
    solveBallOutputCheck 3 21 solveBallTab117 solveBallNodeOut117 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab118 : ℕ := kernel_nat% (solveBallGroup 3 22)

/-- At the node `22` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node118 : solveBallRowsCheck 3 22 solveBallTab118 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut118 : ℕ :=
  kernel_nat% (solveBallBlock 3 22 solveBallTab118)

/-- At the node `22` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node118 :
    solveBallOutputCheck 3 22 solveBallTab118 solveBallNodeOut118 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab119 : ℕ := kernel_nat% (solveBallGroup 3 23)

/-- At the node `23` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node119 : solveBallRowsCheck 3 23 solveBallTab119 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut119 : ℕ :=
  kernel_nat% (solveBallBlock 3 23 solveBallTab119)

/-- At the node `23` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node119 :
    solveBallOutputCheck 3 23 solveBallTab119 solveBallNodeOut119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
