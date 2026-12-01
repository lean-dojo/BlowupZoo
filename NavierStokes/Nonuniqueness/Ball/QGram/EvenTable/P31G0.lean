/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The even table kernel at nodes `0` to `15` of panel `31`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 31 0 6081 0x14afe2abd88c452a

even_table_node 31 1 6081 0xbe706f625ff48ad3

even_table_node 31 2 6081 0xf37c207e55eb10da

even_table_node 31 3 6081 0x315f756f3290d78e

even_table_node 31 4 6081 0x680eb1239d1c75e6

even_table_node 31 5 6081 0xff900538a74b5e84

even_table_node 31 6 6081 0xab3aa161198a245e

even_table_node 31 7 6081 0x53a266c80bf9b0e1

even_table_node 31 8 6081 0x8284c5a215944d5a

even_table_node 31 9 6081 0xdeffc4e688a35e4f

even_table_node 31 10 6081 0x8d416f8aa477842b

even_table_node 31 11 6081 0x4e1ea4cbd1ef7229

even_table_node 31 12 6081 0x800c519c345d055b

even_table_node 31 13 6081 0xa15147aa6365495b

even_table_node 31 14 6081 0x10dfeb4c9035f9e5

even_table_node 31 15 6081 0x134c512422630cae

end NavierStokes.Nonuniqueness.Ball
