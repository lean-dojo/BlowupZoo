/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The even table kernel at nodes `16` to `31` of panel `15`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 15 16 6081 0xfb5a6ec798417a0b

even_table_node 15 17 6081 0x5610abe51a76bb51

even_table_node 15 18 6081 0x005b8816fd099ebf

even_table_node 15 19 6081 0x108f19f43157cc56

even_table_node 15 20 6081 0x2e02382ead6eabf3

even_table_node 15 21 6081 0x76faae11d0eaa9fb

even_table_node 15 22 6081 0x3b38ed450561f6eb

even_table_node 15 23 6081 0xe55a981d096856fb

even_table_node 15 24 6081 0x1ccf8c2d88016d0f

even_table_node 15 25 6081 0xda50ade89bfcdd6a

even_table_node 15 26 6081 0x63f479e4a1e86fa9

even_table_node 15 27 6081 0x04edc0404d89a893

even_table_node 15 28 6081 0xf564e970bd1d6aeb

even_table_node 15 29 6081 0xf804f1d315b3ceb9

even_table_node 15 30 6081 0x4edab790f306d2e4

even_table_node 15 31 6081 0x1a8f97503a94b604

end NavierStokes.Nonuniqueness.Ball
