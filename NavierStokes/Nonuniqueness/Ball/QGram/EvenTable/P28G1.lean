/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28

/-!
# The even table kernel at nodes `8` to `15` of panel `28`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 28 8 6081 0x473fafcbded2c522

even_table_node 28 9 6081 0xb2c0aa20270fa0ac

even_table_node 28 10 6081 0x550edcc9fa93de21

even_table_node 28 11 6081 0x2874eb51c8d7295e

even_table_node 28 12 6081 0xa9d18a05c96fa762

even_table_node 28 13 6081 0x198c8a61098f02c5

even_table_node 28 14 6081 0xa2f6fa03b70673e7

even_table_node 28 15 6081 0x67d0171e5ea99bbf

end NavierStokes.Nonuniqueness.Ball
