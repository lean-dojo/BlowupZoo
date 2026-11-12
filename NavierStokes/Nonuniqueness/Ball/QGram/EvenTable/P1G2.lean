/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1

/-!
# The even table kernel at nodes `16` to `23` of panel `1`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 1 16 6081 0xe0c7fc44e4d69348

even_table_node 1 17 6081 0xb7e35e85a7d8105d

even_table_node 1 18 6081 0x396dd7ab588cdc54

even_table_node 1 19 6081 0x41b4e4fec20027f9

even_table_node 1 20 6081 0x3c7f58c7a40e334a

even_table_node 1 21 6081 0xf53ab01071ba7eae

even_table_node 1 22 6081 0x4f4c8ba43065b1b7

even_table_node 1 23 6081 0xee38427396f110c6

end NavierStokes.Nonuniqueness.Ball
