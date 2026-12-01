/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes21

/-!
# The nodes 8 to 15 of the panel 8 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `21` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 8 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab264 : ℕ := kernel_nat% (solveBallGroup 8 8)

/-- At the node `8` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node264 : solveBallRowsCheck 8 8 solveBallTab264 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut264 : ℕ :=
  kernel_nat% (solveBallBlock 8 8 solveBallTab264)

/-- At the node `8` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node264 :
    solveBallOutputCheck 8 8 solveBallTab264 solveBallNodeOut264 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab265 : ℕ := kernel_nat% (solveBallGroup 8 9)

/-- At the node `9` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node265 : solveBallRowsCheck 8 9 solveBallTab265 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut265 : ℕ :=
  kernel_nat% (solveBallBlock 8 9 solveBallTab265)

/-- At the node `9` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node265 :
    solveBallOutputCheck 8 9 solveBallTab265 solveBallNodeOut265 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab266 : ℕ := kernel_nat% (solveBallGroup 8 10)

/-- At the node `10` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node266 : solveBallRowsCheck 8 10 solveBallTab266 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut266 : ℕ :=
  kernel_nat% (solveBallBlock 8 10 solveBallTab266)

/-- At the node `10` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node266 :
    solveBallOutputCheck 8 10 solveBallTab266 solveBallNodeOut266 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab267 : ℕ := kernel_nat% (solveBallGroup 8 11)

/-- At the node `11` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node267 : solveBallRowsCheck 8 11 solveBallTab267 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut267 : ℕ :=
  kernel_nat% (solveBallBlock 8 11 solveBallTab267)

/-- At the node `11` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node267 :
    solveBallOutputCheck 8 11 solveBallTab267 solveBallNodeOut267 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab268 : ℕ := kernel_nat% (solveBallGroup 8 12)

/-- At the node `12` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node268 : solveBallRowsCheck 8 12 solveBallTab268 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut268 : ℕ :=
  kernel_nat% (solveBallBlock 8 12 solveBallTab268)

/-- At the node `12` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node268 :
    solveBallOutputCheck 8 12 solveBallTab268 solveBallNodeOut268 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab269 : ℕ := kernel_nat% (solveBallGroup 8 13)

/-- At the node `13` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node269 : solveBallRowsCheck 8 13 solveBallTab269 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut269 : ℕ :=
  kernel_nat% (solveBallBlock 8 13 solveBallTab269)

/-- At the node `13` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node269 :
    solveBallOutputCheck 8 13 solveBallTab269 solveBallNodeOut269 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab270 : ℕ := kernel_nat% (solveBallGroup 8 14)

/-- At the node `14` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node270 : solveBallRowsCheck 8 14 solveBallTab270 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut270 : ℕ :=
  kernel_nat% (solveBallBlock 8 14 solveBallTab270)

/-- At the node `14` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node270 :
    solveBallOutputCheck 8 14 solveBallTab270 solveBallNodeOut270 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab271 : ℕ := kernel_nat% (solveBallGroup 8 15)

/-- At the node `15` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node271 : solveBallRowsCheck 8 15 solveBallTab271 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut271 : ℕ :=
  kernel_nat% (solveBallBlock 8 15 solveBallTab271)

/-- At the node `15` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node271 :
    solveBallOutputCheck 8 15 solveBallTab271 solveBallNodeOut271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
