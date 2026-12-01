/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The kernel of the cross pairs of the block `3` at nodes `0` to `15` of panel `25`

## Motivation

The cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) is computed by a rule on `1280` radial nodes,
in five blocks of five stored fields `Φ_j`. What does the kernel give at these `16` nodes for the
stored fields `15` to `19`?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. Nothing is trusted in that step: the kernel evaluates the same program on the same
inputs and compares, tests the sums of the table rows of the five stored fields, and then reads
the flag of the output.

## Main results

For each node `i` (one example each): `oddCrossLitB3P25N{i}`, `oddCrossB3P25N{i}` (the literal is
`oddCrossOut 3 25 i`, and `oddCrossAbsOk 3 25 i` holds) and `oddCrossFlagB3P25N{i}` (its flag is
`1`).

## Relations

The command `odd_cross_node` and the programs `oddCrossOut`, `oddCrossAbsOk` are of
`Exact/OddFields/BallCrossPrograms.lean`; the node rows are level 8's literal `oddGramNodesP25`.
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

odd_cross_node 3 25 0

odd_cross_node 3 25 1

odd_cross_node 3 25 2

odd_cross_node 3 25 3

odd_cross_node 3 25 4

odd_cross_node 3 25 5

odd_cross_node 3 25 6

odd_cross_node 3 25 7

odd_cross_node 3 25 8

odd_cross_node 3 25 9

odd_cross_node 3 25 10

odd_cross_node 3 25 11

odd_cross_node 3 25 12

odd_cross_node 3 25 13

odd_cross_node 3 25 14

odd_cross_node 3 25 15

end NavierStokes.Nonuniqueness.Exact.November
