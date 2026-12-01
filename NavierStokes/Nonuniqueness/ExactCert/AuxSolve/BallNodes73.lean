/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes61

/-!
# The nodes 8 to 15 of the panel 18 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `18`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `61` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 18 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab584 : ℕ := kernel_nat% (solveBallGroup 18 8)

/-- At the node `8` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node584 : solveBallRowsCheck 18 8 solveBallTab584 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut584 : ℕ :=
  kernel_nat% (solveBallBlock 18 8 solveBallTab584)

/-- At the node `8` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node584 :
    solveBallOutputCheck 18 8 solveBallTab584 solveBallNodeOut584 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab585 : ℕ := kernel_nat% (solveBallGroup 18 9)

/-- At the node `9` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node585 : solveBallRowsCheck 18 9 solveBallTab585 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut585 : ℕ :=
  kernel_nat% (solveBallBlock 18 9 solveBallTab585)

/-- At the node `9` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node585 :
    solveBallOutputCheck 18 9 solveBallTab585 solveBallNodeOut585 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab586 : ℕ := kernel_nat% (solveBallGroup 18 10)

/-- At the node `10` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node586 : solveBallRowsCheck 18 10 solveBallTab586 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut586 : ℕ :=
  kernel_nat% (solveBallBlock 18 10 solveBallTab586)

/-- At the node `10` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node586 :
    solveBallOutputCheck 18 10 solveBallTab586 solveBallNodeOut586 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab587 : ℕ := kernel_nat% (solveBallGroup 18 11)

/-- At the node `11` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node587 : solveBallRowsCheck 18 11 solveBallTab587 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut587 : ℕ :=
  kernel_nat% (solveBallBlock 18 11 solveBallTab587)

/-- At the node `11` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node587 :
    solveBallOutputCheck 18 11 solveBallTab587 solveBallNodeOut587 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab588 : ℕ := kernel_nat% (solveBallGroup 18 12)

/-- At the node `12` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node588 : solveBallRowsCheck 18 12 solveBallTab588 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut588 : ℕ :=
  kernel_nat% (solveBallBlock 18 12 solveBallTab588)

/-- At the node `12` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node588 :
    solveBallOutputCheck 18 12 solveBallTab588 solveBallNodeOut588 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab589 : ℕ := kernel_nat% (solveBallGroup 18 13)

/-- At the node `13` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node589 : solveBallRowsCheck 18 13 solveBallTab589 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut589 : ℕ :=
  kernel_nat% (solveBallBlock 18 13 solveBallTab589)

/-- At the node `13` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node589 :
    solveBallOutputCheck 18 13 solveBallTab589 solveBallNodeOut589 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab590 : ℕ := kernel_nat% (solveBallGroup 18 14)

/-- At the node `14` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node590 : solveBallRowsCheck 18 14 solveBallTab590 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut590 : ℕ :=
  kernel_nat% (solveBallBlock 18 14 solveBallTab590)

/-- At the node `14` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node590 :
    solveBallOutputCheck 18 14 solveBallTab590 solveBallNodeOut590 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab591 : ℕ := kernel_nat% (solveBallGroup 18 15)

/-- At the node `15` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node591 : solveBallRowsCheck 18 15 solveBallTab591 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut591 : ℕ :=
  kernel_nat% (solveBallBlock 18 15 solveBallTab591)

/-- At the node `15` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node591 :
    solveBallOutputCheck 18 15 solveBallTab591 solveBallNodeOut591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
