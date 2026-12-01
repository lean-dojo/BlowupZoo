/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes66

/-!
# The nodes 16 to 23 of the panel 19 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `19`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `66` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 19 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab624 : ℕ := kernel_nat% (solveBallGroup 19 16)

/-- At the node `16` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node624 : solveBallRowsCheck 19 16 solveBallTab624 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut624 : ℕ :=
  kernel_nat% (solveBallBlock 19 16 solveBallTab624)

/-- At the node `16` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node624 :
    solveBallOutputCheck 19 16 solveBallTab624 solveBallNodeOut624 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab625 : ℕ := kernel_nat% (solveBallGroup 19 17)

/-- At the node `17` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node625 : solveBallRowsCheck 19 17 solveBallTab625 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut625 : ℕ :=
  kernel_nat% (solveBallBlock 19 17 solveBallTab625)

/-- At the node `17` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node625 :
    solveBallOutputCheck 19 17 solveBallTab625 solveBallNodeOut625 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab626 : ℕ := kernel_nat% (solveBallGroup 19 18)

/-- At the node `18` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node626 : solveBallRowsCheck 19 18 solveBallTab626 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut626 : ℕ :=
  kernel_nat% (solveBallBlock 19 18 solveBallTab626)

/-- At the node `18` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node626 :
    solveBallOutputCheck 19 18 solveBallTab626 solveBallNodeOut626 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab627 : ℕ := kernel_nat% (solveBallGroup 19 19)

/-- At the node `19` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node627 : solveBallRowsCheck 19 19 solveBallTab627 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut627 : ℕ :=
  kernel_nat% (solveBallBlock 19 19 solveBallTab627)

/-- At the node `19` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node627 :
    solveBallOutputCheck 19 19 solveBallTab627 solveBallNodeOut627 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab628 : ℕ := kernel_nat% (solveBallGroup 19 20)

/-- At the node `20` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node628 : solveBallRowsCheck 19 20 solveBallTab628 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut628 : ℕ :=
  kernel_nat% (solveBallBlock 19 20 solveBallTab628)

/-- At the node `20` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node628 :
    solveBallOutputCheck 19 20 solveBallTab628 solveBallNodeOut628 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab629 : ℕ := kernel_nat% (solveBallGroup 19 21)

/-- At the node `21` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node629 : solveBallRowsCheck 19 21 solveBallTab629 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut629 : ℕ :=
  kernel_nat% (solveBallBlock 19 21 solveBallTab629)

/-- At the node `21` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node629 :
    solveBallOutputCheck 19 21 solveBallTab629 solveBallNodeOut629 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab630 : ℕ := kernel_nat% (solveBallGroup 19 22)

/-- At the node `22` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node630 : solveBallRowsCheck 19 22 solveBallTab630 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut630 : ℕ :=
  kernel_nat% (solveBallBlock 19 22 solveBallTab630)

/-- At the node `22` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node630 :
    solveBallOutputCheck 19 22 solveBallTab630 solveBallNodeOut630 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab631 : ℕ := kernel_nat% (solveBallGroup 19 23)

/-- At the node `23` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node631 : solveBallRowsCheck 19 23 solveBallTab631 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut631 : ℕ :=
  kernel_nat% (solveBallBlock 19 23 solveBallTab631)

/-- At the node `23` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node631 :
    solveBallOutputCheck 19 23 solveBallTab631 solveBallNodeOut631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
