/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.OddQPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector at nodes `16` to `31` of panel `27`

## Motivation

The Gram matrix of the fields `Q ψ̄_j` of the `25` retained odd eigenfunctions is computed by a
rule on `1280` radial nodes. The odd family of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 43-44: (4.78), (4.81), (4.82), (4.87)) uses it through the fields `q_j = Q ψ̄_j / λ̄_j`. What
does the kernel give at these `16` nodes?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, and then reads the flag of the output.

## Main results

For each node `i` (one example each): `oddQLitP27N{i}`, `oddQP27N{i}` (the literal is
`oddQOut 27 i`) and `oddQFlagP27N{i}` (its flag is `1`).

## Relations

The command `sector_q_node` is of `Exact/Forcing/SectorQPrograms.lean`, the program `oddQOut`
of `Exact/Forcing/OddQPrograms.lean`; the node rows are level 8's literal `oddGramNodesP27`.
`Panel27.lean` adds the nodes of the panel.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

sector_q_node odd 1260 25 27 16

sector_q_node odd 1260 25 27 17

sector_q_node odd 1260 25 27 18

sector_q_node odd 1260 25 27 19

sector_q_node odd 1260 25 27 20

sector_q_node odd 1260 25 27 21

sector_q_node odd 1260 25 27 22

sector_q_node odd 1260 25 27 23

sector_q_node odd 1260 25 27 24

sector_q_node odd 1260 25 27 25

sector_q_node odd 1260 25 27 26

sector_q_node odd 1260 25 27 27

sector_q_node odd 1260 25 27 28

sector_q_node odd 1260 25 27 29

sector_q_node odd 1260 25 27 30

sector_q_node odd 1260 25 27 31

end NavierStokes.Nonuniqueness.Exact.November
