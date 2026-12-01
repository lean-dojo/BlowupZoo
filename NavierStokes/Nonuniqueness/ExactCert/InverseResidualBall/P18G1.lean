/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The kernel of the fields `Q ψ̄_a + P_a` at nodes `16` to `31` of panel `18`

## Motivation

The Gram matrix on the ball of the fields `Q ψ̄_a + P_a` of the certificate of (4.77) of Hou,
Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `1280` nodes of a radial rule. What
does the kernel give at these `16` nodes?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, tests the sums of the table rows, and then reads the flag of the output.

## Main results

For each node `i` (one example each): `inverseBallLitP18N{i}`, `inverseBallP18N{i}` (the
literal is `inverseBallOut 18 i`, and `inverseBallAbsOk 18 i` holds) and
`inverseBallFlagP18N{i}` (its flag is `1`).

## Relations

The command `inverse_ball_node` and the program `inverseBallOut` are those of
`Exact/InverseResidual/BallPrograms.lean`; the node rows are level 8's literal
`evenGramNodesP18`; the table is that of `ExactCert/InverseResidualTable/`. `Panel18.lean` adds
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

inverse_ball_node 18 16

inverse_ball_node 18 17

inverse_ball_node 18 18

inverse_ball_node 18 19

inverse_ball_node 18 20

inverse_ball_node 18 21

inverse_ball_node 18 22

inverse_ball_node 18 23

inverse_ball_node 18 24

inverse_ball_node 18 25

inverse_ball_node 18 26

inverse_ball_node 18 27

inverse_ball_node 18 28

inverse_ball_node 18 29

inverse_ball_node 18 30

inverse_ball_node 18 31

end NavierStokes.Nonuniqueness.Exact.November
