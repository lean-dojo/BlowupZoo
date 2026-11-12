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
# The even table kernel at nodes `8` to `15` of panel `33`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 33 8 6081 0x8c53baa513945eac

even_table_node 33 9 6081 0xb793c1d2552d08e6

even_table_node 33 10 6081 0xf8aadc3550a45eed

even_table_node 33 11 6081 0xac7437450f854bf4

even_table_node 33 12 6081 0xb7e6cfcdca24acd3

even_table_node 33 13 6081 0x1af71f8ad4f62930

even_table_node 33 14 6081 0x6cf1f5c45ff89a38

even_table_node 33 15 6081 0x8f0a0480fb6b0714

end NavierStokes.Nonuniqueness.Ball
