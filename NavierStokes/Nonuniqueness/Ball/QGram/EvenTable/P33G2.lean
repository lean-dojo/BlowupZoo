/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The even table kernel at nodes `16` to `23` of panel `33`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 33 16 6081 0xf1f70014cb467d09

even_table_node 33 17 6081 0x1bf84ead0d8fd60e

even_table_node 33 18 6081 0x18f87a96a625e529

even_table_node 33 19 6081 0x6afa6ae0e156071e

even_table_node 33 20 6081 0x08572326fc951bc6

even_table_node 33 21 6081 0x9c6a48849f0854b1

even_table_node 33 22 6081 0xe8e7d3f902d30b9d

even_table_node 33 23 6081 0x8aa9524c652e9723

end NavierStokes.Nonuniqueness.Ball
