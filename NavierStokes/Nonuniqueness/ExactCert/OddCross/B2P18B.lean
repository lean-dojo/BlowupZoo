/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The kernel of the cross pairs of the block `2` at nodes `16` to `31` of panel `18`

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

For each node `i` (one example each): `oddCrossLitB2P18N{i}`, `oddCrossB2P18N{i}` (the literal is
`oddCrossOut 2 18 i`, and `oddCrossAbsOk 2 18 i` holds) and `oddCrossFlagB2P18N{i}` (its flag is
`1`).

## Relations

The command `odd_cross_node` and the programs `oddCrossOut`, `oddCrossAbsOk` are of
`Exact/OddFields/BallCrossPrograms.lean`; the node rows are level 8's literal `oddGramNodesP18`.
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

odd_cross_node 2 18 16

odd_cross_node 2 18 17

odd_cross_node 2 18 18

odd_cross_node 2 18 19

odd_cross_node 2 18 20

odd_cross_node 2 18 21

odd_cross_node 2 18 22

odd_cross_node 2 18 23

odd_cross_node 2 18 24

odd_cross_node 2 18 25

odd_cross_node 2 18 26

odd_cross_node 2 18 27

odd_cross_node 2 18 28

odd_cross_node 2 18 29

odd_cross_node 2 18 30

odd_cross_node 2 18 31

end NavierStokes.Nonuniqueness.Exact.November
