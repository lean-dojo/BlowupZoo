/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes221

/-!
# The nodes 8 to 15 of the panel 58 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `58`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `221` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 58 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1864 : ℕ := kernel_nat% (solveBallGroup 58 8)

/-- At the node `8` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1864 : solveBallRowsCheck 58 8 solveBallTab1864 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1864 : ℕ :=
  kernel_nat% (solveBallBlock 58 8 solveBallTab1864)

/-- At the node `8` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1864 :
    solveBallOutputCheck 58 8 solveBallTab1864 solveBallNodeOut1864 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1865 : ℕ := kernel_nat% (solveBallGroup 58 9)

/-- At the node `9` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1865 : solveBallRowsCheck 58 9 solveBallTab1865 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1865 : ℕ :=
  kernel_nat% (solveBallBlock 58 9 solveBallTab1865)

/-- At the node `9` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1865 :
    solveBallOutputCheck 58 9 solveBallTab1865 solveBallNodeOut1865 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1866 : ℕ := kernel_nat% (solveBallGroup 58 10)

/-- At the node `10` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1866 : solveBallRowsCheck 58 10 solveBallTab1866 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1866 : ℕ :=
  kernel_nat% (solveBallBlock 58 10 solveBallTab1866)

/-- At the node `10` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1866 :
    solveBallOutputCheck 58 10 solveBallTab1866 solveBallNodeOut1866 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1867 : ℕ := kernel_nat% (solveBallGroup 58 11)

/-- At the node `11` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1867 : solveBallRowsCheck 58 11 solveBallTab1867 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1867 : ℕ :=
  kernel_nat% (solveBallBlock 58 11 solveBallTab1867)

/-- At the node `11` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1867 :
    solveBallOutputCheck 58 11 solveBallTab1867 solveBallNodeOut1867 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1868 : ℕ := kernel_nat% (solveBallGroup 58 12)

/-- At the node `12` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1868 : solveBallRowsCheck 58 12 solveBallTab1868 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1868 : ℕ :=
  kernel_nat% (solveBallBlock 58 12 solveBallTab1868)

/-- At the node `12` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1868 :
    solveBallOutputCheck 58 12 solveBallTab1868 solveBallNodeOut1868 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1869 : ℕ := kernel_nat% (solveBallGroup 58 13)

/-- At the node `13` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1869 : solveBallRowsCheck 58 13 solveBallTab1869 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1869 : ℕ :=
  kernel_nat% (solveBallBlock 58 13 solveBallTab1869)

/-- At the node `13` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1869 :
    solveBallOutputCheck 58 13 solveBallTab1869 solveBallNodeOut1869 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1870 : ℕ := kernel_nat% (solveBallGroup 58 14)

/-- At the node `14` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1870 : solveBallRowsCheck 58 14 solveBallTab1870 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1870 : ℕ :=
  kernel_nat% (solveBallBlock 58 14 solveBallTab1870)

/-- At the node `14` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1870 :
    solveBallOutputCheck 58 14 solveBallTab1870 solveBallNodeOut1870 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1871 : ℕ := kernel_nat% (solveBallGroup 58 15)

/-- At the node `15` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1871 : solveBallRowsCheck 58 15 solveBallTab1871 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1871 : ℕ :=
  kernel_nat% (solveBallBlock 58 15 solveBallTab1871)

/-- At the node `15` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1871 :
    solveBallOutputCheck 58 15 solveBallTab1871 solveBallNodeOut1871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
