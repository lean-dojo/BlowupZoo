/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The even table kernel at nodes `24` to `31` of panel `31`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 31 24 6081 0xc9b7437f46828ba5

even_table_node 31 25 6081 0x233c637c45738c14

even_table_node 31 26 6081 0xf12eafa487ca3a03

even_table_node 31 27 6081 0xbc221e48855b594b

even_table_node 31 28 6081 0xc5649b27065ef9dd

even_table_node 31 29 6081 0x34842602132b67ff

even_table_node 31 30 6081 0x52b034a66fc0174f

even_table_node 31 31 6081 0x6d6b2ca9b8c82984

end NavierStokes.Nonuniqueness.Ball
