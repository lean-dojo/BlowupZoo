/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24

/-!
# The even table kernel at nodes `0` to `7` of panel `24`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 24 0 6081 0xe098e7b7bb5714a8

even_table_node 24 1 6081 0x82951d5115c93940

even_table_node 24 2 6081 0xb197d637e037f8e6

even_table_node 24 3 6081 0x8cb7de9ab9f55961

even_table_node 24 4 6081 0xa224064ea9cc023e

even_table_node 24 5 6081 0xb9987eddd0ef1b6b

even_table_node 24 6 6081 0xab58556a694162d2

even_table_node 24 7 6081 0x89fea84638ad1e9c

end NavierStokes.Nonuniqueness.Ball
