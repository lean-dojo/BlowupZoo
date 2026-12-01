/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes106

/-!
# The nodes 16 to 23 of the panel 29 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `29`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `106` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 29 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab944 : ℕ := kernel_nat% (solveBallGroup 29 16)

/-- At the node `16` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node944 : solveBallRowsCheck 29 16 solveBallTab944 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut944 : ℕ :=
  kernel_nat% (solveBallBlock 29 16 solveBallTab944)

/-- At the node `16` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node944 :
    solveBallOutputCheck 29 16 solveBallTab944 solveBallNodeOut944 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab945 : ℕ := kernel_nat% (solveBallGroup 29 17)

/-- At the node `17` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node945 : solveBallRowsCheck 29 17 solveBallTab945 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut945 : ℕ :=
  kernel_nat% (solveBallBlock 29 17 solveBallTab945)

/-- At the node `17` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node945 :
    solveBallOutputCheck 29 17 solveBallTab945 solveBallNodeOut945 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab946 : ℕ := kernel_nat% (solveBallGroup 29 18)

/-- At the node `18` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node946 : solveBallRowsCheck 29 18 solveBallTab946 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut946 : ℕ :=
  kernel_nat% (solveBallBlock 29 18 solveBallTab946)

/-- At the node `18` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node946 :
    solveBallOutputCheck 29 18 solveBallTab946 solveBallNodeOut946 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab947 : ℕ := kernel_nat% (solveBallGroup 29 19)

/-- At the node `19` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node947 : solveBallRowsCheck 29 19 solveBallTab947 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut947 : ℕ :=
  kernel_nat% (solveBallBlock 29 19 solveBallTab947)

/-- At the node `19` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node947 :
    solveBallOutputCheck 29 19 solveBallTab947 solveBallNodeOut947 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab948 : ℕ := kernel_nat% (solveBallGroup 29 20)

/-- At the node `20` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node948 : solveBallRowsCheck 29 20 solveBallTab948 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut948 : ℕ :=
  kernel_nat% (solveBallBlock 29 20 solveBallTab948)

/-- At the node `20` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node948 :
    solveBallOutputCheck 29 20 solveBallTab948 solveBallNodeOut948 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab949 : ℕ := kernel_nat% (solveBallGroup 29 21)

/-- At the node `21` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node949 : solveBallRowsCheck 29 21 solveBallTab949 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut949 : ℕ :=
  kernel_nat% (solveBallBlock 29 21 solveBallTab949)

/-- At the node `21` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node949 :
    solveBallOutputCheck 29 21 solveBallTab949 solveBallNodeOut949 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab950 : ℕ := kernel_nat% (solveBallGroup 29 22)

/-- At the node `22` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node950 : solveBallRowsCheck 29 22 solveBallTab950 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut950 : ℕ :=
  kernel_nat% (solveBallBlock 29 22 solveBallTab950)

/-- At the node `22` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node950 :
    solveBallOutputCheck 29 22 solveBallTab950 solveBallNodeOut950 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab951 : ℕ := kernel_nat% (solveBallGroup 29 23)

/-- At the node `23` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node951 : solveBallRowsCheck 29 23 solveBallTab951 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut951 : ℕ :=
  kernel_nat% (solveBallBlock 29 23 solveBallTab951)

/-- At the node `23` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node951 :
    solveBallOutputCheck 29 23 solveBallTab951 solveBallNodeOut951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
