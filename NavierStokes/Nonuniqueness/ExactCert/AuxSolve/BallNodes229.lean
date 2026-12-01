/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes217

/-!
# The nodes 8 to 15 of the panel 57 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `57`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `217` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 57 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1832 : ℕ := kernel_nat% (solveBallGroup 57 8)

/-- At the node `8` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1832 : solveBallRowsCheck 57 8 solveBallTab1832 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1832 : ℕ :=
  kernel_nat% (solveBallBlock 57 8 solveBallTab1832)

/-- At the node `8` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1832 :
    solveBallOutputCheck 57 8 solveBallTab1832 solveBallNodeOut1832 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1833 : ℕ := kernel_nat% (solveBallGroup 57 9)

/-- At the node `9` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1833 : solveBallRowsCheck 57 9 solveBallTab1833 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1833 : ℕ :=
  kernel_nat% (solveBallBlock 57 9 solveBallTab1833)

/-- At the node `9` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1833 :
    solveBallOutputCheck 57 9 solveBallTab1833 solveBallNodeOut1833 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1834 : ℕ := kernel_nat% (solveBallGroup 57 10)

/-- At the node `10` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1834 : solveBallRowsCheck 57 10 solveBallTab1834 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1834 : ℕ :=
  kernel_nat% (solveBallBlock 57 10 solveBallTab1834)

/-- At the node `10` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1834 :
    solveBallOutputCheck 57 10 solveBallTab1834 solveBallNodeOut1834 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1835 : ℕ := kernel_nat% (solveBallGroup 57 11)

/-- At the node `11` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1835 : solveBallRowsCheck 57 11 solveBallTab1835 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1835 : ℕ :=
  kernel_nat% (solveBallBlock 57 11 solveBallTab1835)

/-- At the node `11` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1835 :
    solveBallOutputCheck 57 11 solveBallTab1835 solveBallNodeOut1835 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1836 : ℕ := kernel_nat% (solveBallGroup 57 12)

/-- At the node `12` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1836 : solveBallRowsCheck 57 12 solveBallTab1836 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1836 : ℕ :=
  kernel_nat% (solveBallBlock 57 12 solveBallTab1836)

/-- At the node `12` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1836 :
    solveBallOutputCheck 57 12 solveBallTab1836 solveBallNodeOut1836 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1837 : ℕ := kernel_nat% (solveBallGroup 57 13)

/-- At the node `13` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1837 : solveBallRowsCheck 57 13 solveBallTab1837 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1837 : ℕ :=
  kernel_nat% (solveBallBlock 57 13 solveBallTab1837)

/-- At the node `13` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1837 :
    solveBallOutputCheck 57 13 solveBallTab1837 solveBallNodeOut1837 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1838 : ℕ := kernel_nat% (solveBallGroup 57 14)

/-- At the node `14` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1838 : solveBallRowsCheck 57 14 solveBallTab1838 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1838 : ℕ :=
  kernel_nat% (solveBallBlock 57 14 solveBallTab1838)

/-- At the node `14` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1838 :
    solveBallOutputCheck 57 14 solveBallTab1838 solveBallNodeOut1838 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1839 : ℕ := kernel_nat% (solveBallGroup 57 15)

/-- At the node `15` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1839 : solveBallRowsCheck 57 15 solveBallTab1839 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1839 : ℕ :=
  kernel_nat% (solveBallBlock 57 15 solveBallTab1839)

/-- At the node `15` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1839 :
    solveBallOutputCheck 57 15 solveBallTab1839 solveBallNodeOut1839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
