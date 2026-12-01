/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes205

/-!
# The nodes 8 to 15 of the panel 54 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `54`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `205` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 54 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1736 : ℕ := kernel_nat% (solveBallGroup 54 8)

/-- At the node `8` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1736 : solveBallRowsCheck 54 8 solveBallTab1736 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1736 : ℕ :=
  kernel_nat% (solveBallBlock 54 8 solveBallTab1736)

/-- At the node `8` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1736 :
    solveBallOutputCheck 54 8 solveBallTab1736 solveBallNodeOut1736 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1737 : ℕ := kernel_nat% (solveBallGroup 54 9)

/-- At the node `9` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1737 : solveBallRowsCheck 54 9 solveBallTab1737 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1737 : ℕ :=
  kernel_nat% (solveBallBlock 54 9 solveBallTab1737)

/-- At the node `9` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1737 :
    solveBallOutputCheck 54 9 solveBallTab1737 solveBallNodeOut1737 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1738 : ℕ := kernel_nat% (solveBallGroup 54 10)

/-- At the node `10` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1738 : solveBallRowsCheck 54 10 solveBallTab1738 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1738 : ℕ :=
  kernel_nat% (solveBallBlock 54 10 solveBallTab1738)

/-- At the node `10` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1738 :
    solveBallOutputCheck 54 10 solveBallTab1738 solveBallNodeOut1738 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1739 : ℕ := kernel_nat% (solveBallGroup 54 11)

/-- At the node `11` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1739 : solveBallRowsCheck 54 11 solveBallTab1739 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1739 : ℕ :=
  kernel_nat% (solveBallBlock 54 11 solveBallTab1739)

/-- At the node `11` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1739 :
    solveBallOutputCheck 54 11 solveBallTab1739 solveBallNodeOut1739 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1740 : ℕ := kernel_nat% (solveBallGroup 54 12)

/-- At the node `12` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1740 : solveBallRowsCheck 54 12 solveBallTab1740 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1740 : ℕ :=
  kernel_nat% (solveBallBlock 54 12 solveBallTab1740)

/-- At the node `12` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1740 :
    solveBallOutputCheck 54 12 solveBallTab1740 solveBallNodeOut1740 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1741 : ℕ := kernel_nat% (solveBallGroup 54 13)

/-- At the node `13` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1741 : solveBallRowsCheck 54 13 solveBallTab1741 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1741 : ℕ :=
  kernel_nat% (solveBallBlock 54 13 solveBallTab1741)

/-- At the node `13` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1741 :
    solveBallOutputCheck 54 13 solveBallTab1741 solveBallNodeOut1741 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1742 : ℕ := kernel_nat% (solveBallGroup 54 14)

/-- At the node `14` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1742 : solveBallRowsCheck 54 14 solveBallTab1742 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1742 : ℕ :=
  kernel_nat% (solveBallBlock 54 14 solveBallTab1742)

/-- At the node `14` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1742 :
    solveBallOutputCheck 54 14 solveBallTab1742 solveBallNodeOut1742 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1743 : ℕ := kernel_nat% (solveBallGroup 54 15)

/-- At the node `15` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1743 : solveBallRowsCheck 54 15 solveBallTab1743 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1743 : ℕ :=
  kernel_nat% (solveBallBlock 54 15 solveBallTab1743)

/-- At the node `15` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1743 :
    solveBallOutputCheck 54 15 solveBallTab1743 solveBallNodeOut1743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
