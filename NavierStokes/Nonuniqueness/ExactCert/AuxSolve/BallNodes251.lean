/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes239

/-!
# The nodes 24 to 31 of the panel 62 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `62`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `239` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 62 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2008 : ℕ := kernel_nat% (solveBallGroup 62 24)

/-- At the node `24` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2008 : solveBallRowsCheck 62 24 solveBallTab2008 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2008 : ℕ :=
  kernel_nat% (solveBallBlock 62 24 solveBallTab2008)

/-- At the node `24` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2008 :
    solveBallOutputCheck 62 24 solveBallTab2008 solveBallNodeOut2008 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2009 : ℕ := kernel_nat% (solveBallGroup 62 25)

/-- At the node `25` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2009 : solveBallRowsCheck 62 25 solveBallTab2009 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2009 : ℕ :=
  kernel_nat% (solveBallBlock 62 25 solveBallTab2009)

/-- At the node `25` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2009 :
    solveBallOutputCheck 62 25 solveBallTab2009 solveBallNodeOut2009 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2010 : ℕ := kernel_nat% (solveBallGroup 62 26)

/-- At the node `26` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2010 : solveBallRowsCheck 62 26 solveBallTab2010 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2010 : ℕ :=
  kernel_nat% (solveBallBlock 62 26 solveBallTab2010)

/-- At the node `26` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2010 :
    solveBallOutputCheck 62 26 solveBallTab2010 solveBallNodeOut2010 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2011 : ℕ := kernel_nat% (solveBallGroup 62 27)

/-- At the node `27` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2011 : solveBallRowsCheck 62 27 solveBallTab2011 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2011 : ℕ :=
  kernel_nat% (solveBallBlock 62 27 solveBallTab2011)

/-- At the node `27` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2011 :
    solveBallOutputCheck 62 27 solveBallTab2011 solveBallNodeOut2011 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2012 : ℕ := kernel_nat% (solveBallGroup 62 28)

/-- At the node `28` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2012 : solveBallRowsCheck 62 28 solveBallTab2012 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2012 : ℕ :=
  kernel_nat% (solveBallBlock 62 28 solveBallTab2012)

/-- At the node `28` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2012 :
    solveBallOutputCheck 62 28 solveBallTab2012 solveBallNodeOut2012 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2013 : ℕ := kernel_nat% (solveBallGroup 62 29)

/-- At the node `29` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2013 : solveBallRowsCheck 62 29 solveBallTab2013 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2013 : ℕ :=
  kernel_nat% (solveBallBlock 62 29 solveBallTab2013)

/-- At the node `29` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2013 :
    solveBallOutputCheck 62 29 solveBallTab2013 solveBallNodeOut2013 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2014 : ℕ := kernel_nat% (solveBallGroup 62 30)

/-- At the node `30` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2014 : solveBallRowsCheck 62 30 solveBallTab2014 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2014 : ℕ :=
  kernel_nat% (solveBallBlock 62 30 solveBallTab2014)

/-- At the node `30` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2014 :
    solveBallOutputCheck 62 30 solveBallTab2014 solveBallNodeOut2014 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2015 : ℕ := kernel_nat% (solveBallGroup 62 31)

/-- At the node `31` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2015 : solveBallRowsCheck 62 31 solveBallTab2015 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2015 : ℕ :=
  kernel_nat% (solveBallBlock 62 31 solveBallTab2015)

/-- At the node `31` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2015 :
    solveBallOutputCheck 62 31 solveBallTab2015 solveBallNodeOut2015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
