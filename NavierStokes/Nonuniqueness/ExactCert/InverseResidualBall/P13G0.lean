/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13

/-!
# The kernel of the fields `Q ψ̄_a + P_a` at nodes `0` to `15` of panel `13`

## Motivation

The Gram matrix on the ball of the fields `Q ψ̄_a + P_a` of the certificate of (4.77) of Hou,
Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `1280` nodes of a radial rule. What
does the kernel give at these `16` nodes?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, tests the sums of the table rows, and then reads the flag of the output.

## Main results

For each node `i` (one example each): `inverseBallLitP13N{i}`, `inverseBallP13N{i}` (the
literal is `inverseBallOut 13 i`, and `inverseBallAbsOk 13 i` holds) and
`inverseBallFlagP13N{i}` (its flag is `1`).

## Relations

The command `inverse_ball_node` and the program `inverseBallOut` are those of
`Exact/InverseResidual/BallPrograms.lean`; the node rows are level 8's literal
`evenGramNodesP13`; the table is that of `ExactCert/InverseResidualTable/`. `Panel13.lean` adds
the nodes of the panel.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.InverseResidual

inverse_ball_node 13 0

inverse_ball_node 13 1

inverse_ball_node 13 2

inverse_ball_node 13 3

inverse_ball_node 13 4

inverse_ball_node 13 5

inverse_ball_node 13 6

inverse_ball_node 13 7

inverse_ball_node 13 8

inverse_ball_node 13 9

inverse_ball_node 13 10

inverse_ball_node 13 11

inverse_ball_node 13 12

inverse_ball_node 13 13

inverse_ball_node 13 14

inverse_ball_node 13 15

end NavierStokes.Nonuniqueness.Exact.November
