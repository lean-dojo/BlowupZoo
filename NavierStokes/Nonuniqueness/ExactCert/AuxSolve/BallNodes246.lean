/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes234

/-!
# The nodes 16 to 23 of the panel 61 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `61`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `234` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 61 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1968 : ℕ := kernel_nat% (solveBallGroup 61 16)

/-- At the node `16` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1968 : solveBallRowsCheck 61 16 solveBallTab1968 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1968 : ℕ :=
  kernel_nat% (solveBallBlock 61 16 solveBallTab1968)

/-- At the node `16` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1968 :
    solveBallOutputCheck 61 16 solveBallTab1968 solveBallNodeOut1968 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1969 : ℕ := kernel_nat% (solveBallGroup 61 17)

/-- At the node `17` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1969 : solveBallRowsCheck 61 17 solveBallTab1969 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1969 : ℕ :=
  kernel_nat% (solveBallBlock 61 17 solveBallTab1969)

/-- At the node `17` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1969 :
    solveBallOutputCheck 61 17 solveBallTab1969 solveBallNodeOut1969 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1970 : ℕ := kernel_nat% (solveBallGroup 61 18)

/-- At the node `18` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1970 : solveBallRowsCheck 61 18 solveBallTab1970 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1970 : ℕ :=
  kernel_nat% (solveBallBlock 61 18 solveBallTab1970)

/-- At the node `18` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1970 :
    solveBallOutputCheck 61 18 solveBallTab1970 solveBallNodeOut1970 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1971 : ℕ := kernel_nat% (solveBallGroup 61 19)

/-- At the node `19` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1971 : solveBallRowsCheck 61 19 solveBallTab1971 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1971 : ℕ :=
  kernel_nat% (solveBallBlock 61 19 solveBallTab1971)

/-- At the node `19` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1971 :
    solveBallOutputCheck 61 19 solveBallTab1971 solveBallNodeOut1971 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1972 : ℕ := kernel_nat% (solveBallGroup 61 20)

/-- At the node `20` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1972 : solveBallRowsCheck 61 20 solveBallTab1972 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1972 : ℕ :=
  kernel_nat% (solveBallBlock 61 20 solveBallTab1972)

/-- At the node `20` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1972 :
    solveBallOutputCheck 61 20 solveBallTab1972 solveBallNodeOut1972 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1973 : ℕ := kernel_nat% (solveBallGroup 61 21)

/-- At the node `21` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1973 : solveBallRowsCheck 61 21 solveBallTab1973 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1973 : ℕ :=
  kernel_nat% (solveBallBlock 61 21 solveBallTab1973)

/-- At the node `21` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1973 :
    solveBallOutputCheck 61 21 solveBallTab1973 solveBallNodeOut1973 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1974 : ℕ := kernel_nat% (solveBallGroup 61 22)

/-- At the node `22` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1974 : solveBallRowsCheck 61 22 solveBallTab1974 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1974 : ℕ :=
  kernel_nat% (solveBallBlock 61 22 solveBallTab1974)

/-- At the node `22` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1974 :
    solveBallOutputCheck 61 22 solveBallTab1974 solveBallNodeOut1974 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1975 : ℕ := kernel_nat% (solveBallGroup 61 23)

/-- At the node `23` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1975 : solveBallRowsCheck 61 23 solveBallTab1975 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1975 : ℕ :=
  kernel_nat% (solveBallBlock 61 23 solveBallTab1975)

/-- At the node `23` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1975 :
    solveBallOutputCheck 61 23 solveBallTab1975 solveBallNodeOut1975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
