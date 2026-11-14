/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The even table kernel at nodes `24` to `31` of panel `6`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 6 24 6081 0x50d3654fb4410450

even_table_node 6 25 6081 0xac992dc427dc6b7c

even_table_node 6 26 6081 0x35e23af2ad322189

even_table_node 6 27 6081 0x984187e79ef969e9

even_table_node 6 28 6081 0xe51ae2284ef5b6a8

even_table_node 6 29 6081 0x69e484d152382c2a

even_table_node 6 30 6081 0xe8426ae57f7f728b

even_table_node 6 31 6081 0x33aa74c2f35f741c

end NavierStokes.Nonuniqueness.Ball
