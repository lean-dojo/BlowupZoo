/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4

/-!
# The even table kernel at nodes `16` to `31` of panel `4`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 4 16 6081 0x3fdc32f41d248be9

even_table_node 4 17 6081 0x3afa0e828a5fbe38

even_table_node 4 18 6081 0x01d436808283f783

even_table_node 4 19 6081 0xbf82b47eb395c390

even_table_node 4 20 6081 0xbe0f9819bb7c6dfe

even_table_node 4 21 6081 0x4ccb1691f97fdd43

even_table_node 4 22 6081 0x289a09f7c2026b5f

even_table_node 4 23 6081 0x796bc111c4733756

even_table_node 4 24 6081 0x67ea7f06ba67a454

even_table_node 4 25 6081 0x2baa155dcfff6995

even_table_node 4 26 6081 0x7c53c6b1fa7d3b5e

even_table_node 4 27 6081 0x78eed2eab75fcc59

even_table_node 4 28 6081 0x8b5c303a364ff24a

even_table_node 4 29 6081 0xc1a5578bde9e3713

even_table_node 4 30 6081 0xd263fa80d654ae6a

even_table_node 4 31 6081 0xe5b7917104db3a3a

end NavierStokes.Nonuniqueness.Ball
