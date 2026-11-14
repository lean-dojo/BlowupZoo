/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The even table kernel at nodes `16` to `23` of panel `3`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 3 16 6081 0x42b3729cbfe29aeb

even_table_node 3 17 6081 0x175e2c2ef638a12a

even_table_node 3 18 6081 0x652e862e5ea07672

even_table_node 3 19 6081 0x023cf31206c7bd5d

even_table_node 3 20 6081 0xf736220cad2347d6

even_table_node 3 21 6081 0xb1285e5c60fe54ab

even_table_node 3 22 6081 0xf1fa0cf10b70884b

even_table_node 3 23 6081 0x7341899b1632ec89

end NavierStokes.Nonuniqueness.Ball
