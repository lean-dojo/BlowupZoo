/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The kernel of the cross pairs of the block `2` at nodes `0` to `15` of panel `35`

## Motivation

The cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) is computed by a rule on `1280` radial nodes,
in five blocks of five stored fields `Φ_j`. What does the kernel give at these `16` nodes for the
stored fields `10` to `14`?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, tests the sums of the table rows of the five stored fields, and then reads
the flag of the output.

## Main results

For each node `i` (one example each): `oddCrossLitB2P35N{i}`, `oddCrossB2P35N{i}` (the literal is
`oddCrossOut 2 35 i`, and `oddCrossAbsOk 2 35 i` holds) and `oddCrossFlagB2P35N{i}` (its flag is
`1`).

## Relations

The command `odd_cross_node` and the programs `oddCrossOut`, `oddCrossAbsOk` are of
`Exact/OddFields/BallCrossPrograms.lean`; the node rows are level 8's literal `oddGramNodesP35`.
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

odd_cross_node 2 35 0

odd_cross_node 2 35 1

odd_cross_node 2 35 2

odd_cross_node 2 35 3

odd_cross_node 2 35 4

odd_cross_node 2 35 5

odd_cross_node 2 35 6

odd_cross_node 2 35 7

odd_cross_node 2 35 8

odd_cross_node 2 35 9

odd_cross_node 2 35 10

odd_cross_node 2 35 11

odd_cross_node 2 35 12

odd_cross_node 2 35 13

odd_cross_node 2 35 14

odd_cross_node 2 35 15

end NavierStokes.Nonuniqueness.Exact.November
