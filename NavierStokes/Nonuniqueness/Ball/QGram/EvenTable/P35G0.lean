/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The even table kernel at nodes `0` to `15` of panel `35`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 35 0 6081 0x1a487a410d012511

even_table_node 35 1 6081 0x99ae8e8b871e3597

even_table_node 35 2 6081 0x229452e5d36b1a53

even_table_node 35 3 6081 0x8a5c9a3a5ce70ecf

even_table_node 35 4 6081 0xb8cde80e0f95355d

even_table_node 35 5 6081 0x7e3e154b9305e62e

even_table_node 35 6 6081 0x05bff5a49f42692f

even_table_node 35 7 6081 0x7e07ad829b938a9f

even_table_node 35 8 6081 0xc6264861e96893af

even_table_node 35 9 6081 0xea5f9a9614e17f5c

even_table_node 35 10 6081 0x1a782536deda9b80

even_table_node 35 11 6081 0xe66d030f79a6031e

even_table_node 35 12 6081 0xcade7f17403abfe8

even_table_node 35 13 6081 0x8b35fe34dc0788a3

even_table_node 35 14 6081 0x8453cf26649c04dd

even_table_node 35 15 6081 0x8dc27b14abceffde

end NavierStokes.Nonuniqueness.Ball
