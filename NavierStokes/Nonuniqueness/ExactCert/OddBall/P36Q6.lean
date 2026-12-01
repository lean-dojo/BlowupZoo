/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ScaledNodeCommand
public meta import NavierStokes.Nonuniqueness.ExactCert.OddBall.ScaledNodeCommand

/-!
# The ball family of the odd residual columns at nodes `24` to `27` of panel `36`

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs the
integrals over the ball of radius `32` of the pairings of the 25 raw residual columns with each
other and with the fields `Q ψ̄_i`, by a rule on the `2048` nodes of `64` panels of the radius.
What do the row program of the stored odd fields and the node kernel give at these
`4` nodes?

## The idea

A node is checked in six pieces: the table rows of the columns in five groups of five, each
with the checks of the row program and of the sums of its rows, and the outputs of the five
blocks of the node kernel on these rows. Every piece compares a number with a literal that the
kernel's evaluator computed when the definition was elaborated; the check runs the program a
second time, so nothing but the kernel is trusted.

## Main results

For each node `i` (one example each): the literals `oballTabP36N{i}G{g}`, `g < 5`, with the
checks `oballGroupP36N{i}G{g}`; the function `oballTabsP36N{i}`; the literal
`oballOutP36N{i}` with the check `oballOutputP36N{i}`.

## Relations

The command `oball_node_at` and the programs `scaledGroupCheck`, `scaledOutputCheck` are of
`ExactCert/OddBall/ScaledNodeCommand.lean`; the programs behind them are of `Programs.lean`.
The scale of this panel is `1`: the fields are divided by `2^1`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics

oball_node_at 1 36 24

oball_node_at 1 36 25

oball_node_at 1 36 26

oball_node_at 1 36 27

end NavierStokes.Nonuniqueness.Exact.OddBall
