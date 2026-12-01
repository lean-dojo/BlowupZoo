/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes57

/-!
# The nodes 8 to 15 of the panel 17 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `17`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `57` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 17 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab552 : ℕ := kernel_nat% (solveBallGroup 17 8)

/-- At the node `8` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node552 : solveBallRowsCheck 17 8 solveBallTab552 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut552 : ℕ :=
  kernel_nat% (solveBallBlock 17 8 solveBallTab552)

/-- At the node `8` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node552 :
    solveBallOutputCheck 17 8 solveBallTab552 solveBallNodeOut552 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab553 : ℕ := kernel_nat% (solveBallGroup 17 9)

/-- At the node `9` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node553 : solveBallRowsCheck 17 9 solveBallTab553 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut553 : ℕ :=
  kernel_nat% (solveBallBlock 17 9 solveBallTab553)

/-- At the node `9` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node553 :
    solveBallOutputCheck 17 9 solveBallTab553 solveBallNodeOut553 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab554 : ℕ := kernel_nat% (solveBallGroup 17 10)

/-- At the node `10` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node554 : solveBallRowsCheck 17 10 solveBallTab554 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut554 : ℕ :=
  kernel_nat% (solveBallBlock 17 10 solveBallTab554)

/-- At the node `10` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node554 :
    solveBallOutputCheck 17 10 solveBallTab554 solveBallNodeOut554 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab555 : ℕ := kernel_nat% (solveBallGroup 17 11)

/-- At the node `11` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node555 : solveBallRowsCheck 17 11 solveBallTab555 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut555 : ℕ :=
  kernel_nat% (solveBallBlock 17 11 solveBallTab555)

/-- At the node `11` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node555 :
    solveBallOutputCheck 17 11 solveBallTab555 solveBallNodeOut555 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab556 : ℕ := kernel_nat% (solveBallGroup 17 12)

/-- At the node `12` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node556 : solveBallRowsCheck 17 12 solveBallTab556 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut556 : ℕ :=
  kernel_nat% (solveBallBlock 17 12 solveBallTab556)

/-- At the node `12` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node556 :
    solveBallOutputCheck 17 12 solveBallTab556 solveBallNodeOut556 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab557 : ℕ := kernel_nat% (solveBallGroup 17 13)

/-- At the node `13` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node557 : solveBallRowsCheck 17 13 solveBallTab557 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut557 : ℕ :=
  kernel_nat% (solveBallBlock 17 13 solveBallTab557)

/-- At the node `13` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node557 :
    solveBallOutputCheck 17 13 solveBallTab557 solveBallNodeOut557 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab558 : ℕ := kernel_nat% (solveBallGroup 17 14)

/-- At the node `14` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node558 : solveBallRowsCheck 17 14 solveBallTab558 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut558 : ℕ :=
  kernel_nat% (solveBallBlock 17 14 solveBallTab558)

/-- At the node `14` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node558 :
    solveBallOutputCheck 17 14 solveBallTab558 solveBallNodeOut558 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab559 : ℕ := kernel_nat% (solveBallGroup 17 15)

/-- At the node `15` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node559 : solveBallRowsCheck 17 15 solveBallTab559 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut559 : ℕ :=
  kernel_nat% (solveBallBlock 17 15 solveBallTab559)

/-- At the node `15` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node559 :
    solveBallOutputCheck 17 15 solveBallTab559 solveBallNodeOut559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
