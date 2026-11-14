/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12

/-!
# The even table kernel at nodes `0` to `7` of panel `12`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 12 0 6081 0x8d8c0124d68bb4c9

even_table_node 12 1 6081 0x04617200a46831c9

even_table_node 12 2 6081 0x72278da3c7399d27

even_table_node 12 3 6081 0x7ddf07594ca7de88

even_table_node 12 4 6081 0x8b0adc8035fb05fb

even_table_node 12 5 6081 0x241de985c83a72df

even_table_node 12 6 6081 0xffe1666c9869f2b5

even_table_node 12 7 6081 0x2bb41c0c93062c76

end NavierStokes.Nonuniqueness.Ball
