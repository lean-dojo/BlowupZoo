/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The even table kernel at nodes `16` to `23` of panel `15`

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

end NavierStokes.Nonuniqueness.Ball
