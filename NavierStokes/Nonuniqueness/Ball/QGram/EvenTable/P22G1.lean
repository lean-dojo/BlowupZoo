/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The even table kernel at nodes `16` to `31` of panel `22`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 22 16 6081 0x80e55cc51ad5218c

even_table_node 22 17 6081 0x8f48aca861cd6e9d

even_table_node 22 18 6081 0x3a3a68c9236f19cd

even_table_node 22 19 6081 0x90a925c05cb1e2ae

even_table_node 22 20 6081 0xe7d1cb181864a63c

even_table_node 22 21 6081 0xbaa008a96ef58693

even_table_node 22 22 6081 0x5d7072d994374c38

even_table_node 22 23 6081 0x489dd479317ca9d6

even_table_node 22 24 6081 0x023150e3b27e65d4

even_table_node 22 25 6081 0x82e50ea2ebd3554c

even_table_node 22 26 6081 0x755eb28f27be0d97

even_table_node 22 27 6081 0x3e00633ef74e056d

even_table_node 22 28 6081 0xef1bbfcf93ac4140

even_table_node 22 29 6081 0xcc8dcce5da39839e

even_table_node 22 30 6081 0x604f8283c53949d0

even_table_node 22 31 6081 0xe7cde21e8402375a

end NavierStokes.Nonuniqueness.Ball
