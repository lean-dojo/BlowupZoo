/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The even table kernel at nodes `8` to `15` of panel `39`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 39 8 6081 0xa297706d3fdb5c54

even_table_node 39 9 6081 0x4ef54833b89975a3

even_table_node 39 10 6081 0x8eafa10c355c7c9f

even_table_node 39 11 6081 0xd926f6d45d10de2d

even_table_node 39 12 6081 0x0d557179c1452ed1

even_table_node 39 13 6081 0xf00043fc2033a25e

even_table_node 39 14 6081 0x08b807583dba24bf

even_table_node 39 15 6081 0xed8e46b6104c8d01

end NavierStokes.Nonuniqueness.Ball
