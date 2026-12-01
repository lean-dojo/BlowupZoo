/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes23

/-!
# The nodes 24 to 31 of the panel 8 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `8`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `23` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 8 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab280 : ℕ := kernel_nat% (solveBallGroup 8 24)

/-- At the node `24` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node280 : solveBallRowsCheck 8 24 solveBallTab280 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut280 : ℕ :=
  kernel_nat% (solveBallBlock 8 24 solveBallTab280)

/-- At the node `24` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node280 :
    solveBallOutputCheck 8 24 solveBallTab280 solveBallNodeOut280 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab281 : ℕ := kernel_nat% (solveBallGroup 8 25)

/-- At the node `25` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node281 : solveBallRowsCheck 8 25 solveBallTab281 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut281 : ℕ :=
  kernel_nat% (solveBallBlock 8 25 solveBallTab281)

/-- At the node `25` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node281 :
    solveBallOutputCheck 8 25 solveBallTab281 solveBallNodeOut281 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab282 : ℕ := kernel_nat% (solveBallGroup 8 26)

/-- At the node `26` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node282 : solveBallRowsCheck 8 26 solveBallTab282 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut282 : ℕ :=
  kernel_nat% (solveBallBlock 8 26 solveBallTab282)

/-- At the node `26` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node282 :
    solveBallOutputCheck 8 26 solveBallTab282 solveBallNodeOut282 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab283 : ℕ := kernel_nat% (solveBallGroup 8 27)

/-- At the node `27` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node283 : solveBallRowsCheck 8 27 solveBallTab283 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut283 : ℕ :=
  kernel_nat% (solveBallBlock 8 27 solveBallTab283)

/-- At the node `27` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node283 :
    solveBallOutputCheck 8 27 solveBallTab283 solveBallNodeOut283 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab284 : ℕ := kernel_nat% (solveBallGroup 8 28)

/-- At the node `28` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node284 : solveBallRowsCheck 8 28 solveBallTab284 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut284 : ℕ :=
  kernel_nat% (solveBallBlock 8 28 solveBallTab284)

/-- At the node `28` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node284 :
    solveBallOutputCheck 8 28 solveBallTab284 solveBallNodeOut284 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab285 : ℕ := kernel_nat% (solveBallGroup 8 29)

/-- At the node `29` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node285 : solveBallRowsCheck 8 29 solveBallTab285 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut285 : ℕ :=
  kernel_nat% (solveBallBlock 8 29 solveBallTab285)

/-- At the node `29` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node285 :
    solveBallOutputCheck 8 29 solveBallTab285 solveBallNodeOut285 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab286 : ℕ := kernel_nat% (solveBallGroup 8 30)

/-- At the node `30` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node286 : solveBallRowsCheck 8 30 solveBallTab286 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut286 : ℕ :=
  kernel_nat% (solveBallBlock 8 30 solveBallTab286)

/-- At the node `30` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node286 :
    solveBallOutputCheck 8 30 solveBallTab286 solveBallNodeOut286 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab287 : ℕ := kernel_nat% (solveBallGroup 8 31)

/-- At the node `31` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node287 : solveBallRowsCheck 8 31 solveBallTab287 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut287 : ℕ :=
  kernel_nat% (solveBallBlock 8 31 solveBallTab287)

/-- At the node `31` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node287 :
    solveBallOutputCheck 8 31 solveBallTab287 solveBallNodeOut287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
