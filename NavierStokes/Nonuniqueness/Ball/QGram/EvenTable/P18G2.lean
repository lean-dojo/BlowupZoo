/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The even table kernel at nodes `16` to `23` of panel `18`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 18 16 6081 0x5d37bba770d4e081

even_table_node 18 17 6081 0x009d50384bff7c55

even_table_node 18 18 6081 0x4ff313506f10cb40

even_table_node 18 19 6081 0xb1c717d060d20710

even_table_node 18 20 6081 0x76490b44b033ff38

even_table_node 18 21 6081 0x59f0f8e43ae514b0

even_table_node 18 22 6081 0x960d3fd10acf8ebc

even_table_node 18 23 6081 0x29cd06a87557ec0c

end NavierStokes.Nonuniqueness.Ball
