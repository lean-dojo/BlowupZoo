/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The even table kernel at nodes `16` to `31` of panel `10`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 10 16 6081 0xe709df5a1c7ae4fe

even_table_node 10 17 6081 0xd2115bc37360ca71

even_table_node 10 18 6081 0x4bcaece259c6ee0a

even_table_node 10 19 6081 0x4998a5d850d8a1bb

even_table_node 10 20 6081 0xdabdce70e4f97cc1

even_table_node 10 21 6081 0x801380b8fa57ee0c

even_table_node 10 22 6081 0x628c9dd93c9f3105

even_table_node 10 23 6081 0x5ec52d0d5fc34393

even_table_node 10 24 6081 0x201ca302a9850783

even_table_node 10 25 6081 0xdd2adedc84ac0421

even_table_node 10 26 6081 0x0b2b8550d9d3bcfc

even_table_node 10 27 6081 0xea88487bb7943572

even_table_node 10 28 6081 0xabc0aa8738b19757

even_table_node 10 29 6081 0xcaa8578fd6d06fb1

even_table_node 10 30 6081 0x80ae52d2d8ca72b9

even_table_node 10 31 6081 0xc5f18af18479d3fb

end NavierStokes.Nonuniqueness.Ball
