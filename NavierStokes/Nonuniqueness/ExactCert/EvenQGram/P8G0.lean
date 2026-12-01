/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector at nodes `0` to `15` of panel `8`

## Motivation

The Gram matrix of the fields `q_j = Q ψ̄_j / λ̄_j` of (4.84) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the `1280` nodes of a radial rule. What does the kernel
give at these `16` nodes?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, and then reads the flag of the output.

## Main results

For each node `i` (one example each): `evenQLitP8N{i}`, `evenQP8N{i}` (the literal is
`evenQOut 8 i`) and `evenQFlagP8N{i}` (its flag is `1`).

## Relations

The command `even_q_node` and the program `evenQOut` are those of
`Exact/Forcing/EvenQPrograms.lean`; the node rows are level 8's literal `evenGramNodesP8`.
`Panel8.lean` adds the nodes of the panel.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-even-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

even_q_node 8 0

even_q_node 8 1

even_q_node 8 2

even_q_node 8 3

even_q_node 8 4

even_q_node 8 5

even_q_node 8 6

even_q_node 8 7

even_q_node 8 8

even_q_node 8 9

even_q_node 8 10

even_q_node 8 11

even_q_node 8 12

even_q_node 8 13

even_q_node 8 14

even_q_node 8 15

end NavierStokes.Nonuniqueness.Exact.November
