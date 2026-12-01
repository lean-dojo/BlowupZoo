/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallBlockPrograms

/-!
# The checks of a node of the ball rule with 64 panels for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
25 integrals over the ball of radius `32` of the pairings of the table part `T⁰` of the residual
with the fields `Q ψ̄_j`. Which numbers does a module of the family of the nodes of the ball
compare, at which scale and with which caps?

## The idea

The family runs the block of the solve (`solveBlockOut`: the node kernel of the odd residual
columns with the table of `T⁰` in the place of the column `0` and zero tables elsewhere) at the
`2048` nodes of the radial rule with `64` panels. Near the origin the table of `T⁰` grows like
`1 / r`, so the fields of a panel are divided by a power of two that depends on the panel
(`solveBallShift`). A node is checked in two pieces, each against a literal that the kernel's
evaluator computes when the literal is elaborated: the fifteen stored rows of the group `0`
(`solveBallRowsCheck`, with the checks of the row programs of the two records and the sums of
the table rows), and the output of the block on these rows (`solveBallOutputCheck`, with the
flag of the kernel). This module fixes the numbers of the family once: the scales, the guard
width `96`, the caps `2^92`, `2^240`, `2^231`, `2^231` of the rows (those of the period family),
the cap `2^48` of the kept half of a table row and `2^10` of its dropped tail.

## Main results

Definitions for the kernel (one example each, the November data on the rule with 64 panels).

* `solveBallShift p`: the scale of the panel `p`: `8, 4, 4, 4, 3, 3, 2, 2, 1, 1` for the panels
  `0` to `9` and `0` from the panel `10` on.
* `solveBallGroup p i`, `solveBallRowsCheck p i tab`: the stored rows of the node `i` of the
  panel `p` as a program, and their check against a literal.
* `solveBallBlock p i tab`, `solveBallOutputCheck p i tab out`: the output of the block on
  stored rows, and its check against a literal.
* `solveBallOut p i`: the output of the node as a program of the node, with no literal.

## Relations

The programs are of `BallBlockPrograms.lean`; the nodes `Ball.gramNodeU p i / Ball.gramNodeV 64 i`
are those of the family of the odd residual columns (`ExactCert/OddBall/`), whose scale is
`OddBall.nodeShift`. The scales and the caps come from a float survey of the `2048` nodes and
from kernel runs at single nodes; they are data, and a node that does not fit them fails its
check. The node modules `BallNodes<b>.lean` are written by
`Computation/Exact/generate-solve-ball.py`.

## What stays open

Nothing here: a definition proves nothing. What a passed check gives is not stated here.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (gramNodeU gramNodeV)

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-- **The scale of the panel `p` of the rule with `64` panels** for the block of the solve: the
fields of the panel are divided by `2 ^ solveBallShift p`. It is `8` in the first panel, where
the table of `T⁰` is largest, falls to `1` in the panels `8` and `9`, and is `0` from the
radius `5` on. -/
def solveBallShift (p : ℕ) : ℕ := List.getD [8, 4, 4, 4, 3, 3, 2, 2, 1, 1] p 0

/-- The stored rows of the group `0` of the block of the solve at the node `i` of the panel `p`
of the rule with `64` panels, at the scale of the panel, as a program of the node. -/
def solveBallGroup (p i : ℕ) : ℕ := solveNodeGroup 64 (solveBallShift p) p i

/-- **The check of the rows at the node `i` of the panel `p` of the rule with `64` panels**
against the literal `tab`: `solveNodeRowsCheck` at the scale of the panel, the guard width `96`
of the derivative stages, the caps `2^92` and `2^240` of the leaves, `2^231` of the adjoint rows
and of the Stokes rows, `2^48` of the kept half of a table row and `2^10` of its dropped tail
(the last two in units of `2 ^ (-48)`). -/
def solveBallRowsCheck (p i tab : ℕ) : Bool :=
  solveNodeRowsCheck 64 (solveBallShift p) 96 (Nat.pow 2 92) (Nat.pow 2 240) (Nat.pow 2 231)
    (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) p i tab

/-- The output of the block of the solve at the node `i` of the panel `p` of the rule with `64`
panels, at the scale of the panel, on the stored rows `tab` of the group `0`. -/
def solveBallBlock (p i tab : ℕ) : ℕ :=
  solveBlockOut (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) tab

/-- **The check of the output at the node `i` of the panel `p` of the rule with `64` panels**
against the literal `out`, on the stored rows `tab`: `solveNodeOutputCheck` at the scale of the
panel (the output is the literal, the unscaled entry rows fit `56` bits, the flag is `1`). -/
def solveBallOutputCheck (p i tab out : ℕ) : Bool :=
  solveNodeOutputCheck 64 (solveBallShift p) p i tab out

/-- **The output of the block of the solve at the node `i` of the panel `p`** of the rule with
`64` panels, at the scale of the panel, as a program of the node: the kernel on the rows that
the row programs compute. No literal enters. -/
def solveBallOut (p i : ℕ) : ℕ := solveNodeOut 64 (solveBallShift p) p i

end NavierStokes.Nonuniqueness.Exact.AuxSolve
