/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The even table kernel at nodes `8` to `15` of panel `22`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 22 8 6081 0x56271c9c80605c1b

even_table_node 22 9 6081 0xac066e714d1457ee

even_table_node 22 10 6081 0x2ae8f57d6dade6b1

even_table_node 22 11 6081 0x34ad70c23f8762d7

even_table_node 22 12 6081 0x7515b2a9e8cc2ad9

even_table_node 22 13 6081 0xff142f8c67a98890

even_table_node 22 14 6081 0xaa3e0bc715bcfdbf

even_table_node 22 15 6081 0xa1e522a5882f2275

end NavierStokes.Nonuniqueness.Ball
