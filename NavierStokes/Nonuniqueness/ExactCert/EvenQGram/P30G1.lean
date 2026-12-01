/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector at nodes `16` to `31` of panel `30`

## Motivation

The Gram matrix of the fields `q_j = Q ψ̄_j / λ̄_j` of (4.84) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the `1280` nodes of a radial rule. What does the kernel
give at these `16` nodes?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, and then reads the flag of the output.

## Main results

For each node `i` (one example each): `evenQLitP30N{i}`, `evenQP30N{i}` (the literal is
`evenQOut 30 i`) and `evenQFlagP30N{i}` (its flag is `1`).

## Relations

The command `even_q_node` and the program `evenQOut` are those of
`Exact/Forcing/EvenQPrograms.lean`; the node rows are level 8's literal `evenGramNodesP30`.
`Panel30.lean` adds the nodes of the panel.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

even_q_node 30 16

even_q_node 30 17

even_q_node 30 18

even_q_node 30 19

even_q_node 30 20

even_q_node 30 21

even_q_node 30 22

even_q_node 30 23

even_q_node 30 24

even_q_node 30 25

even_q_node 30 26

even_q_node 30 27

even_q_node 30 28

even_q_node 30 29

even_q_node 30 30

even_q_node 30 31

end NavierStokes.Nonuniqueness.Exact.November
