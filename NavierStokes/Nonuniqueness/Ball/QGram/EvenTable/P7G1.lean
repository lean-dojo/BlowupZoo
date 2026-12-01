/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The even table kernel at nodes `16` to `31` of panel `7`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 7 16 6081 0xfe7a775a98191fb2

even_table_node 7 17 6081 0x04e88240c83053d8

even_table_node 7 18 6081 0xc3ecaafcd348ea2e

even_table_node 7 19 6081 0x755defc52257bbd6

even_table_node 7 20 6081 0x470529534b755988

even_table_node 7 21 6081 0xcd43b801a19da2c0

even_table_node 7 22 6081 0xbf7f4b51186e6fde

even_table_node 7 23 6081 0x994fbff5edc0b3b2

even_table_node 7 24 6081 0x961ef8b0cfdb53db

even_table_node 7 25 6081 0x5caf9378d61ecec6

even_table_node 7 26 6081 0x8ea485e6ff62ea1d

even_table_node 7 27 6081 0x3f5257013ddbf016

even_table_node 7 28 6081 0x170946e87c8b59d1

even_table_node 7 29 6081 0xb9883bc7e87143bf

even_table_node 7 30 6081 0xcfad0afacc510b83

even_table_node 7 31 6081 0x98115824c3127e93

end NavierStokes.Nonuniqueness.Ball
