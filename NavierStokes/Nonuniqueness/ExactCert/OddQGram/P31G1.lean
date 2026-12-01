/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.OddQPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The kernel of the fields `Q ψ̄_a` of the odd sector at nodes `16` to `31` of panel `31`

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

For each node `i` (one example each): `oddQLitP31N{i}`, `oddQP31N{i}` (the literal is
`oddQOut 31 i`) and `oddQFlagP31N{i}` (its flag is `1`).

## Relations

The command `sector_q_node` is of `Exact/Forcing/SectorQPrograms.lean`, the program `oddQOut`
of `Exact/Forcing/OddQPrograms.lean`; the node rows are level 8's literal `oddGramNodesP31`.
`Panel31.lean` adds the nodes of the panel.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-q-gram.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

sector_q_node odd 1260 25 31 16

sector_q_node odd 1260 25 31 17

sector_q_node odd 1260 25 31 18

sector_q_node odd 1260 25 31 19

sector_q_node odd 1260 25 31 20

sector_q_node odd 1260 25 31 21

sector_q_node odd 1260 25 31 22

sector_q_node odd 1260 25 31 23

sector_q_node odd 1260 25 31 24

sector_q_node odd 1260 25 31 25

sector_q_node odd 1260 25 31 26

sector_q_node odd 1260 25 31 27

sector_q_node odd 1260 25 31 28

sector_q_node odd 1260 25 31 29

sector_q_node odd 1260 25 31 30

sector_q_node odd 1260 25 31 31

end NavierStokes.Nonuniqueness.Exact.November
