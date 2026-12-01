/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes229

/-!
# The nodes 8 to 15 of the panel 60 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `60`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `229` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 60 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1928 : ℕ := kernel_nat% (solveBallGroup 60 8)

/-- At the node `8` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1928 : solveBallRowsCheck 60 8 solveBallTab1928 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1928 : ℕ :=
  kernel_nat% (solveBallBlock 60 8 solveBallTab1928)

/-- At the node `8` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1928 :
    solveBallOutputCheck 60 8 solveBallTab1928 solveBallNodeOut1928 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1929 : ℕ := kernel_nat% (solveBallGroup 60 9)

/-- At the node `9` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1929 : solveBallRowsCheck 60 9 solveBallTab1929 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1929 : ℕ :=
  kernel_nat% (solveBallBlock 60 9 solveBallTab1929)

/-- At the node `9` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1929 :
    solveBallOutputCheck 60 9 solveBallTab1929 solveBallNodeOut1929 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1930 : ℕ := kernel_nat% (solveBallGroup 60 10)

/-- At the node `10` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1930 : solveBallRowsCheck 60 10 solveBallTab1930 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1930 : ℕ :=
  kernel_nat% (solveBallBlock 60 10 solveBallTab1930)

/-- At the node `10` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1930 :
    solveBallOutputCheck 60 10 solveBallTab1930 solveBallNodeOut1930 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1931 : ℕ := kernel_nat% (solveBallGroup 60 11)

/-- At the node `11` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1931 : solveBallRowsCheck 60 11 solveBallTab1931 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1931 : ℕ :=
  kernel_nat% (solveBallBlock 60 11 solveBallTab1931)

/-- At the node `11` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1931 :
    solveBallOutputCheck 60 11 solveBallTab1931 solveBallNodeOut1931 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1932 : ℕ := kernel_nat% (solveBallGroup 60 12)

/-- At the node `12` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1932 : solveBallRowsCheck 60 12 solveBallTab1932 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1932 : ℕ :=
  kernel_nat% (solveBallBlock 60 12 solveBallTab1932)

/-- At the node `12` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1932 :
    solveBallOutputCheck 60 12 solveBallTab1932 solveBallNodeOut1932 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1933 : ℕ := kernel_nat% (solveBallGroup 60 13)

/-- At the node `13` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1933 : solveBallRowsCheck 60 13 solveBallTab1933 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1933 : ℕ :=
  kernel_nat% (solveBallBlock 60 13 solveBallTab1933)

/-- At the node `13` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1933 :
    solveBallOutputCheck 60 13 solveBallTab1933 solveBallNodeOut1933 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1934 : ℕ := kernel_nat% (solveBallGroup 60 14)

/-- At the node `14` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1934 : solveBallRowsCheck 60 14 solveBallTab1934 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1934 : ℕ :=
  kernel_nat% (solveBallBlock 60 14 solveBallTab1934)

/-- At the node `14` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1934 :
    solveBallOutputCheck 60 14 solveBallTab1934 solveBallNodeOut1934 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1935 : ℕ := kernel_nat% (solveBallGroup 60 15)

/-- At the node `15` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1935 : solveBallRowsCheck 60 15 solveBallTab1935 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1935 : ℕ :=
  kernel_nat% (solveBallBlock 60 15 solveBallTab1935)

/-- At the node `15` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1935 :
    solveBallOutputCheck 60 15 solveBallTab1935 solveBallNodeOut1935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
