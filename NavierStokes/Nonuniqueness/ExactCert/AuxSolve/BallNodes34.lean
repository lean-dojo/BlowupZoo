/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes22

/-!
# The nodes 16 to 23 of the panel 8 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `22` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 8 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab272 : ℕ := kernel_nat% (solveBallGroup 8 16)

/-- At the node `16` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node272 : solveBallRowsCheck 8 16 solveBallTab272 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut272 : ℕ :=
  kernel_nat% (solveBallBlock 8 16 solveBallTab272)

/-- At the node `16` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node272 :
    solveBallOutputCheck 8 16 solveBallTab272 solveBallNodeOut272 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab273 : ℕ := kernel_nat% (solveBallGroup 8 17)

/-- At the node `17` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node273 : solveBallRowsCheck 8 17 solveBallTab273 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut273 : ℕ :=
  kernel_nat% (solveBallBlock 8 17 solveBallTab273)

/-- At the node `17` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node273 :
    solveBallOutputCheck 8 17 solveBallTab273 solveBallNodeOut273 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab274 : ℕ := kernel_nat% (solveBallGroup 8 18)

/-- At the node `18` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node274 : solveBallRowsCheck 8 18 solveBallTab274 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut274 : ℕ :=
  kernel_nat% (solveBallBlock 8 18 solveBallTab274)

/-- At the node `18` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node274 :
    solveBallOutputCheck 8 18 solveBallTab274 solveBallNodeOut274 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab275 : ℕ := kernel_nat% (solveBallGroup 8 19)

/-- At the node `19` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node275 : solveBallRowsCheck 8 19 solveBallTab275 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut275 : ℕ :=
  kernel_nat% (solveBallBlock 8 19 solveBallTab275)

/-- At the node `19` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node275 :
    solveBallOutputCheck 8 19 solveBallTab275 solveBallNodeOut275 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab276 : ℕ := kernel_nat% (solveBallGroup 8 20)

/-- At the node `20` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node276 : solveBallRowsCheck 8 20 solveBallTab276 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut276 : ℕ :=
  kernel_nat% (solveBallBlock 8 20 solveBallTab276)

/-- At the node `20` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node276 :
    solveBallOutputCheck 8 20 solveBallTab276 solveBallNodeOut276 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab277 : ℕ := kernel_nat% (solveBallGroup 8 21)

/-- At the node `21` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node277 : solveBallRowsCheck 8 21 solveBallTab277 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut277 : ℕ :=
  kernel_nat% (solveBallBlock 8 21 solveBallTab277)

/-- At the node `21` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node277 :
    solveBallOutputCheck 8 21 solveBallTab277 solveBallNodeOut277 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab278 : ℕ := kernel_nat% (solveBallGroup 8 22)

/-- At the node `22` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node278 : solveBallRowsCheck 8 22 solveBallTab278 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut278 : ℕ :=
  kernel_nat% (solveBallBlock 8 22 solveBallTab278)

/-- At the node `22` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node278 :
    solveBallOutputCheck 8 22 solveBallTab278 solveBallNodeOut278 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab279 : ℕ := kernel_nat% (solveBallGroup 8 23)

/-- At the node `23` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node279 : solveBallRowsCheck 8 23 solveBallTab279 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut279 : ℕ :=
  kernel_nat% (solveBallBlock 8 23 solveBallTab279)

/-- At the node `23` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node279 :
    solveBallOutputCheck 8 23 solveBallTab279 solveBallNodeOut279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
