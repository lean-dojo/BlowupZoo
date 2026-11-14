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
# The even table kernel at nodes `8` to `15` of panel `6`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 6 8 6081 0x34cfab07a281c262

even_table_node 6 9 6081 0x27c6770413aed99c

even_table_node 6 10 6081 0x842aad2cc7100fa5

even_table_node 6 11 6081 0xc01d2210437f7a0a

even_table_node 6 12 6081 0x8032c61697b58c3e

even_table_node 6 13 6081 0x393a55dfe18202af

even_table_node 6 14 6081 0x9ca6e6759abb665a

even_table_node 6 15 6081 0x50e7652510a3f23c

end NavierStokes.Nonuniqueness.Ball
