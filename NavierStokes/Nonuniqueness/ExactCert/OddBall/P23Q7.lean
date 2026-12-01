/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeCommand
public meta import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeCommand

/-!
# The ball family of the odd residual columns at nodes `28` to `31` of panel `23`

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

For each node `i` (one example each): the literals `oballTabP23N{i}G{g}`, `g < 5`, with the
checks `oballGroupP23N{i}G{g}`; the function `oballTabsP23N{i}`; the literal
`oballOutP23N{i}` with the check `oballOutputP23N{i}`.

## Relations

The command `oball_node` and the programs `ballGroupCheck`, `ballOutputCheck` are of
`ExactCert/OddBall/NodeCommand.lean`; the programs behind them are of `Programs.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics

oball_node 23 28

oball_node 23 29

oball_node 23 30

oball_node 23 31

end NavierStokes.Nonuniqueness.Exact.OddBall
