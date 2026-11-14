/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1

/-!
# The even table kernel at nodes `8` to `15` of panel `1`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 1 8 6081 0x36bc86be6664274f

even_table_node 1 9 6081 0x9647478af311e223

even_table_node 1 10 6081 0x097061f0bd4e195b

even_table_node 1 11 6081 0xb3f8261b1eb570d6

even_table_node 1 12 6081 0x2efd6fe25d5a8dbd

even_table_node 1 13 6081 0xbcacc0f3e130a4d9

even_table_node 1 14 6081 0xd2a86936508fb859

even_table_node 1 15 6081 0x109ee5088d6469d3

end NavierStokes.Nonuniqueness.Ball
