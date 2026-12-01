/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes33

/-!
# The nodes 8 to 15 of the panel 11 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `11`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `33` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 11 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab360 : ℕ := kernel_nat% (solveBallGroup 11 8)

/-- At the node `8` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node360 : solveBallRowsCheck 11 8 solveBallTab360 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut360 : ℕ :=
  kernel_nat% (solveBallBlock 11 8 solveBallTab360)

/-- At the node `8` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node360 :
    solveBallOutputCheck 11 8 solveBallTab360 solveBallNodeOut360 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab361 : ℕ := kernel_nat% (solveBallGroup 11 9)

/-- At the node `9` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node361 : solveBallRowsCheck 11 9 solveBallTab361 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut361 : ℕ :=
  kernel_nat% (solveBallBlock 11 9 solveBallTab361)

/-- At the node `9` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node361 :
    solveBallOutputCheck 11 9 solveBallTab361 solveBallNodeOut361 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab362 : ℕ := kernel_nat% (solveBallGroup 11 10)

/-- At the node `10` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node362 : solveBallRowsCheck 11 10 solveBallTab362 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut362 : ℕ :=
  kernel_nat% (solveBallBlock 11 10 solveBallTab362)

/-- At the node `10` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node362 :
    solveBallOutputCheck 11 10 solveBallTab362 solveBallNodeOut362 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab363 : ℕ := kernel_nat% (solveBallGroup 11 11)

/-- At the node `11` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node363 : solveBallRowsCheck 11 11 solveBallTab363 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut363 : ℕ :=
  kernel_nat% (solveBallBlock 11 11 solveBallTab363)

/-- At the node `11` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node363 :
    solveBallOutputCheck 11 11 solveBallTab363 solveBallNodeOut363 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab364 : ℕ := kernel_nat% (solveBallGroup 11 12)

/-- At the node `12` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node364 : solveBallRowsCheck 11 12 solveBallTab364 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut364 : ℕ :=
  kernel_nat% (solveBallBlock 11 12 solveBallTab364)

/-- At the node `12` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node364 :
    solveBallOutputCheck 11 12 solveBallTab364 solveBallNodeOut364 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab365 : ℕ := kernel_nat% (solveBallGroup 11 13)

/-- At the node `13` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node365 : solveBallRowsCheck 11 13 solveBallTab365 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut365 : ℕ :=
  kernel_nat% (solveBallBlock 11 13 solveBallTab365)

/-- At the node `13` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node365 :
    solveBallOutputCheck 11 13 solveBallTab365 solveBallNodeOut365 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab366 : ℕ := kernel_nat% (solveBallGroup 11 14)

/-- At the node `14` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node366 : solveBallRowsCheck 11 14 solveBallTab366 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut366 : ℕ :=
  kernel_nat% (solveBallBlock 11 14 solveBallTab366)

/-- At the node `14` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node366 :
    solveBallOutputCheck 11 14 solveBallTab366 solveBallNodeOut366 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab367 : ℕ := kernel_nat% (solveBallGroup 11 15)

/-- At the node `15` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node367 : solveBallRowsCheck 11 15 solveBallTab367 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut367 : ℕ :=
  kernel_nat% (solveBallBlock 11 15 solveBallTab367)

/-- At the node `15` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node367 :
    solveBallOutputCheck 11 15 solveBallTab367 solveBallNodeOut367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
