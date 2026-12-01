/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The kernel of the cross pairs of the block `4` at nodes `16` to `31` of panel `23`

## Motivation

The cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) is computed by a rule on `1280` radial nodes,
in five blocks of five stored fields `Φ_j`. What does the kernel give at these `16` nodes for the
stored fields `20` to `24`?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, tests the sums of the table rows of the five stored fields, and then reads
the flag of the output.

## Main results

For each node `i` (one example each): `oddCrossLitB4P23N{i}`, `oddCrossB4P23N{i}` (the literal is
`oddCrossOut 4 23 i`, and `oddCrossAbsOk 4 23 i` holds) and `oddCrossFlagB4P23N{i}` (its flag is
`1`).

## Relations

The command `odd_cross_node` and the programs `oddCrossOut`, `oddCrossAbsOk` are of
`Exact/OddFields/BallCrossPrograms.lean`; the node rows are level 8's literal `oddGramNodesP23`.
`November.oddCross_node_cs` (`Exact/OddFields/BallCrossNode.lean`) says what the output of a node
holds.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

odd_cross_node 4 23 16

odd_cross_node 4 23 17

odd_cross_node 4 23 18

odd_cross_node 4 23 19

odd_cross_node 4 23 20

odd_cross_node 4 23 21

odd_cross_node 4 23 22

odd_cross_node 4 23 23

odd_cross_node 4 23 24

odd_cross_node 4 23 25

odd_cross_node 4 23 26

odd_cross_node 4 23 27

odd_cross_node 4 23 28

odd_cross_node 4 23 29

odd_cross_node 4 23 30

odd_cross_node 4 23 31

end NavierStokes.Nonuniqueness.Exact.November
