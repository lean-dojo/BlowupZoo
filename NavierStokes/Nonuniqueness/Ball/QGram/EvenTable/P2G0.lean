/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2

/-!
# The even table kernel at nodes `0` to `7` of panel `2`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 2 0 6081 0x548b42182ccf46ab

even_table_node 2 1 6081 0x25a3af2e05220ed5

even_table_node 2 2 6081 0x9ff2c24a604b33f7

even_table_node 2 3 6081 0x5ba9a960df12fb5a

even_table_node 2 4 6081 0x2f470ac8abf785d8

even_table_node 2 5 6081 0xda3d297df8d781e2

even_table_node 2 6 6081 0x7e8206c7e1f608a6

even_table_node 2 7 6081 0x487b721ffd9d2c99

end NavierStokes.Nonuniqueness.Ball
