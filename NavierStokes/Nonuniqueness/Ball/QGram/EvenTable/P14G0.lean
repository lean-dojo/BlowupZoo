/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14

/-!
# The even table kernel at nodes `0` to `15` of panel `14`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 14 0 6081 0xac916813975e9b77

even_table_node 14 1 6081 0x84e632cae91454a3

even_table_node 14 2 6081 0x40384c56331935dc

even_table_node 14 3 6081 0x7692b887cc2b698c

even_table_node 14 4 6081 0x0caecc4b63d36b48

even_table_node 14 5 6081 0x261f847a5be43c31

even_table_node 14 6 6081 0x5b50254845439154

even_table_node 14 7 6081 0x6904989bb97cb31b

even_table_node 14 8 6081 0x8d84eeb750490930

even_table_node 14 9 6081 0xe2bc29d3e0103752

even_table_node 14 10 6081 0x6a1f4e9af46e338a

even_table_node 14 11 6081 0xe8b768916d2ca731

even_table_node 14 12 6081 0xc11f2ba7104b2bda

even_table_node 14 13 6081 0x140263ae333e6e77

even_table_node 14 14 6081 0x69a07aecb2cb5d15

even_table_node 14 15 6081 0x20f9bad45574ef52

end NavierStokes.Nonuniqueness.Ball
