/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes38

/-!
# The nodes 16 to 23 of the panel 12 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `38` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 12 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab400 : ℕ := kernel_nat% (solveBallGroup 12 16)

/-- At the node `16` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node400 : solveBallRowsCheck 12 16 solveBallTab400 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut400 : ℕ :=
  kernel_nat% (solveBallBlock 12 16 solveBallTab400)

/-- At the node `16` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node400 :
    solveBallOutputCheck 12 16 solveBallTab400 solveBallNodeOut400 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab401 : ℕ := kernel_nat% (solveBallGroup 12 17)

/-- At the node `17` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node401 : solveBallRowsCheck 12 17 solveBallTab401 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut401 : ℕ :=
  kernel_nat% (solveBallBlock 12 17 solveBallTab401)

/-- At the node `17` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node401 :
    solveBallOutputCheck 12 17 solveBallTab401 solveBallNodeOut401 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab402 : ℕ := kernel_nat% (solveBallGroup 12 18)

/-- At the node `18` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node402 : solveBallRowsCheck 12 18 solveBallTab402 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut402 : ℕ :=
  kernel_nat% (solveBallBlock 12 18 solveBallTab402)

/-- At the node `18` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node402 :
    solveBallOutputCheck 12 18 solveBallTab402 solveBallNodeOut402 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab403 : ℕ := kernel_nat% (solveBallGroup 12 19)

/-- At the node `19` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node403 : solveBallRowsCheck 12 19 solveBallTab403 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut403 : ℕ :=
  kernel_nat% (solveBallBlock 12 19 solveBallTab403)

/-- At the node `19` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node403 :
    solveBallOutputCheck 12 19 solveBallTab403 solveBallNodeOut403 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab404 : ℕ := kernel_nat% (solveBallGroup 12 20)

/-- At the node `20` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node404 : solveBallRowsCheck 12 20 solveBallTab404 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut404 : ℕ :=
  kernel_nat% (solveBallBlock 12 20 solveBallTab404)

/-- At the node `20` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node404 :
    solveBallOutputCheck 12 20 solveBallTab404 solveBallNodeOut404 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab405 : ℕ := kernel_nat% (solveBallGroup 12 21)

/-- At the node `21` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node405 : solveBallRowsCheck 12 21 solveBallTab405 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut405 : ℕ :=
  kernel_nat% (solveBallBlock 12 21 solveBallTab405)

/-- At the node `21` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node405 :
    solveBallOutputCheck 12 21 solveBallTab405 solveBallNodeOut405 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab406 : ℕ := kernel_nat% (solveBallGroup 12 22)

/-- At the node `22` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node406 : solveBallRowsCheck 12 22 solveBallTab406 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut406 : ℕ :=
  kernel_nat% (solveBallBlock 12 22 solveBallTab406)

/-- At the node `22` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node406 :
    solveBallOutputCheck 12 22 solveBallTab406 solveBallNodeOut406 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab407 : ℕ := kernel_nat% (solveBallGroup 12 23)

/-- At the node `23` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node407 : solveBallRowsCheck 12 23 solveBallTab407 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut407 : ℕ :=
  kernel_nat% (solveBallBlock 12 23 solveBallTab407)

/-- At the node `23` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node407 :
    solveBallOutputCheck 12 23 solveBallTab407 solveBallNodeOut407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
