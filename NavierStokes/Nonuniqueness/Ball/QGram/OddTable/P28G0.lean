/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The odd table kernel at nodes `0` to `31` of panel `28`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 28 0 10401 0x1e7bb0f9e5adf7dd

odd_table_node 28 1 10401 0x1372ed5e1f30ee91

odd_table_node 28 2 10401 0x31c3b0add8691f84

odd_table_node 28 3 10401 0xae0077662a03531c

odd_table_node 28 4 10401 0xf9301aa3d862e3b7

odd_table_node 28 5 10401 0xbdf55cb65f2ec1b5

odd_table_node 28 6 10401 0xc782063b467d0f6d

odd_table_node 28 7 10401 0x40f841252ed64f90

odd_table_node 28 8 10401 0xd5ad33fbcac8b98e

odd_table_node 28 9 10401 0xa1a46abfc4266c02

odd_table_node 28 10 10401 0xd2e0dc6bfad66491

odd_table_node 28 11 10401 0x39c71a6ef58578a3

odd_table_node 28 12 10401 0x3f9e35656e3ae459

odd_table_node 28 13 10401 0xc995218497b96110

odd_table_node 28 14 10401 0x6387b351799d7ba8

odd_table_node 28 15 10401 0x7de901c43bf89fdf

odd_table_node 28 16 10401 0xef7027364a147d0a

odd_table_node 28 17 10401 0x922a3b33d34ef3e2

odd_table_node 28 18 10401 0x02d6f3da22c14cf8

odd_table_node 28 19 10401 0xe253f2e47e40999f

odd_table_node 28 20 10401 0xf5b16547ee975dfc

odd_table_node 28 21 10401 0x9a6a415fa837ea0f

odd_table_node 28 22 10401 0x554c57e197fbac1c

odd_table_node 28 23 10401 0x9bce14cb20ac977d

odd_table_node 28 24 10401 0x312a6d351d57681e

odd_table_node 28 25 10401 0x6d9a0b2d5280acee

odd_table_node 28 26 10401 0xa6b2f37a77d7958b

odd_table_node 28 27 10401 0x97c331057e878932

odd_table_node 28 28 10401 0xc6defe751334f586

odd_table_node 28 29 10401 0xd66a6785558925ad

odd_table_node 28 30 10401 0x71719b68e5408e29

odd_table_node 28 31 10401 0x5c27e7bf7c27b2d8

end NavierStokes.Nonuniqueness.Ball
