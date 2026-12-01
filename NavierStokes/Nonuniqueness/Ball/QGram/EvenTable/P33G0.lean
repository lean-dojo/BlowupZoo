/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The even table kernel at nodes `0` to `15` of panel `33`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 33 0 6081 0x026d2f60573768c2

even_table_node 33 1 6081 0x028c428e5ba96d0f

even_table_node 33 2 6081 0x351fbe334649365b

even_table_node 33 3 6081 0x17a0505ede1b39de

even_table_node 33 4 6081 0xb4984efcea26c931

even_table_node 33 5 6081 0x323143c1a5fd9723

even_table_node 33 6 6081 0x17d29bc7d9282df7

even_table_node 33 7 6081 0xb5037dd27fada32d

even_table_node 33 8 6081 0x8c53baa513945eac

even_table_node 33 9 6081 0xb793c1d2552d08e6

even_table_node 33 10 6081 0xf8aadc3550a45eed

even_table_node 33 11 6081 0xac7437450f854bf4

even_table_node 33 12 6081 0xb7e6cfcdca24acd3

even_table_node 33 13 6081 0x1af71f8ad4f62930

even_table_node 33 14 6081 0x6cf1f5c45ff89a38

even_table_node 33 15 6081 0x8f0a0480fb6b0714

end NavierStokes.Nonuniqueness.Ball
