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
# The even table kernel at nodes `8` to `15` of panel `31`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 31 8 6081 0x8284c5a215944d5a

even_table_node 31 9 6081 0xdeffc4e688a35e4f

even_table_node 31 10 6081 0x8d416f8aa477842b

even_table_node 31 11 6081 0x4e1ea4cbd1ef7229

even_table_node 31 12 6081 0x800c519c345d055b

even_table_node 31 13 6081 0xa15147aa6365495b

even_table_node 31 14 6081 0x10dfeb4c9035f9e5

even_table_node 31 15 6081 0x134c512422630cae

end NavierStokes.Nonuniqueness.Ball
