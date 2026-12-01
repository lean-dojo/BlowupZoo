/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes222

/-!
# The nodes 16 to 23 of the panel 58 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `222` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 58 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1872 : ℕ := kernel_nat% (solveBallGroup 58 16)

/-- At the node `16` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1872 : solveBallRowsCheck 58 16 solveBallTab1872 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1872 : ℕ :=
  kernel_nat% (solveBallBlock 58 16 solveBallTab1872)

/-- At the node `16` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1872 :
    solveBallOutputCheck 58 16 solveBallTab1872 solveBallNodeOut1872 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1873 : ℕ := kernel_nat% (solveBallGroup 58 17)

/-- At the node `17` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1873 : solveBallRowsCheck 58 17 solveBallTab1873 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1873 : ℕ :=
  kernel_nat% (solveBallBlock 58 17 solveBallTab1873)

/-- At the node `17` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1873 :
    solveBallOutputCheck 58 17 solveBallTab1873 solveBallNodeOut1873 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1874 : ℕ := kernel_nat% (solveBallGroup 58 18)

/-- At the node `18` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1874 : solveBallRowsCheck 58 18 solveBallTab1874 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1874 : ℕ :=
  kernel_nat% (solveBallBlock 58 18 solveBallTab1874)

/-- At the node `18` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1874 :
    solveBallOutputCheck 58 18 solveBallTab1874 solveBallNodeOut1874 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1875 : ℕ := kernel_nat% (solveBallGroup 58 19)

/-- At the node `19` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1875 : solveBallRowsCheck 58 19 solveBallTab1875 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1875 : ℕ :=
  kernel_nat% (solveBallBlock 58 19 solveBallTab1875)

/-- At the node `19` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1875 :
    solveBallOutputCheck 58 19 solveBallTab1875 solveBallNodeOut1875 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1876 : ℕ := kernel_nat% (solveBallGroup 58 20)

/-- At the node `20` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1876 : solveBallRowsCheck 58 20 solveBallTab1876 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1876 : ℕ :=
  kernel_nat% (solveBallBlock 58 20 solveBallTab1876)

/-- At the node `20` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1876 :
    solveBallOutputCheck 58 20 solveBallTab1876 solveBallNodeOut1876 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1877 : ℕ := kernel_nat% (solveBallGroup 58 21)

/-- At the node `21` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1877 : solveBallRowsCheck 58 21 solveBallTab1877 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1877 : ℕ :=
  kernel_nat% (solveBallBlock 58 21 solveBallTab1877)

/-- At the node `21` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1877 :
    solveBallOutputCheck 58 21 solveBallTab1877 solveBallNodeOut1877 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1878 : ℕ := kernel_nat% (solveBallGroup 58 22)

/-- At the node `22` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1878 : solveBallRowsCheck 58 22 solveBallTab1878 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1878 : ℕ :=
  kernel_nat% (solveBallBlock 58 22 solveBallTab1878)

/-- At the node `22` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1878 :
    solveBallOutputCheck 58 22 solveBallTab1878 solveBallNodeOut1878 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1879 : ℕ := kernel_nat% (solveBallGroup 58 23)

/-- At the node `23` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1879 : solveBallRowsCheck 58 23 solveBallTab1879 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1879 : ℕ :=
  kernel_nat% (solveBallBlock 58 23 solveBallTab1879)

/-- At the node `23` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1879 :
    solveBallOutputCheck 58 23 solveBallTab1879 solveBallNodeOut1879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
