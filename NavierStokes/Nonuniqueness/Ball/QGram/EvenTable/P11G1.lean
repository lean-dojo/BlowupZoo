/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11

/-!
# The even table kernel at nodes `16` to `31` of panel `11`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 11 16 6081 0x3b02fb5b74f2c61e

even_table_node 11 17 6081 0x53cd9716de9e7f50

even_table_node 11 18 6081 0x1f488f58cbecd330

even_table_node 11 19 6081 0xae03c23295e8780f

even_table_node 11 20 6081 0x8b60f4cae9ded45c

even_table_node 11 21 6081 0x8ac1df2a9084778e

even_table_node 11 22 6081 0xb644611b288fbb67

even_table_node 11 23 6081 0xe024b0286e9eb04f

even_table_node 11 24 6081 0x90f58656688c11c7

even_table_node 11 25 6081 0x75887684779e105b

even_table_node 11 26 6081 0x925de445d67bbc5e

even_table_node 11 27 6081 0x44841afe1a00bb9c

even_table_node 11 28 6081 0xa0ecb8d2106c2682

even_table_node 11 29 6081 0xe40c22a0a93f890d

even_table_node 11 30 6081 0xc0ed5f8490db4436

even_table_node 11 31 6081 0xe907a0a8adb130bc

end NavierStokes.Nonuniqueness.Ball
