/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The even table kernel at nodes `0` to `15` of panel `6`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 6 0 6081 0x43fdc10ad3d490da

even_table_node 6 1 6081 0xc5ebb6731456671b

even_table_node 6 2 6081 0xc539cabc56ff8850

even_table_node 6 3 6081 0x2a8228dd0c940e35

even_table_node 6 4 6081 0x129d1fec0efe4dc6

even_table_node 6 5 6081 0x1b8d02be8f792936

even_table_node 6 6 6081 0x9d3371fdd0123e69

even_table_node 6 7 6081 0x2d05805cd7a24e97

even_table_node 6 8 6081 0x34cfab07a281c262

even_table_node 6 9 6081 0x27c6770413aed99c

even_table_node 6 10 6081 0x842aad2cc7100fa5

even_table_node 6 11 6081 0xc01d2210437f7a0a

even_table_node 6 12 6081 0x8032c61697b58c3e

even_table_node 6 13 6081 0x393a55dfe18202af

even_table_node 6 14 6081 0x9ca6e6759abb665a

even_table_node 6 15 6081 0x50e7652510a3f23c

end NavierStokes.Nonuniqueness.Ball
