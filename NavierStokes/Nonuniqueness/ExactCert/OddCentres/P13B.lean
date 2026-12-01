/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallBlockPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.BallBlockPrograms
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The kernel of the block of the eigenfunction at nodes `16` to `31` of panel `13`

## Motivation

The bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is tested with
the `25` numbers `μ_j - ⟨Q ψ̄_j, v̄⟩`. The pairings of the fields `Q ψ̄_j` with the stored
eigenfunction `v_raw` are computed by a rule on `1280` radial nodes, in one block of `30` fields
with `v_raw` as its one table field. What does the kernel give at these `16` nodes?

## The idea

For each node the output of the kernel is computed once by compiled code when this module is
elaborated. In the default profile nothing is trusted in that step: the kernel evaluates the same
program on the same inputs and compares, tests the sums of the table rows of the eigenfunction,
and then reads the flag of the output.

## Main results

For each node `i` (one example each): `eigenCrossLitP13N{i}`, `eigenCrossP13N{i}` (the literal is
`eigenCrossOut 13 i`, and `eigenCrossAbsOk 13 i` holds) and `eigenCrossFlagP13N{i}` (its flag is
`1`).

## Relations

The command `eigen_cross_node` and the programs `eigenCrossOut`, `eigenCrossAbsOk` are of
`Exact/OddFields/BallBlockPrograms.lean`; the node rows are level 8's literal `oddGramNodesP13`.
The twin for a block of the cross matrix `X` is `ExactCert/OddCross/B0P13A.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

eigen_cross_node 13 16

eigen_cross_node 13 17

eigen_cross_node 13 18

eigen_cross_node 13 19

eigen_cross_node 13 20

eigen_cross_node 13 21

eigen_cross_node 13 22

eigen_cross_node 13 23

eigen_cross_node 13 24

eigen_cross_node 13 25

eigen_cross_node 13 26

eigen_cross_node 13 27

eigen_cross_node 13 28

eigen_cross_node 13 29

eigen_cross_node 13 30

eigen_cross_node 13 31

end NavierStokes.Nonuniqueness.Exact.November
