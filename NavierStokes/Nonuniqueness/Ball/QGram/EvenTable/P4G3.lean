/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4

/-!
# The even table kernel at nodes `24` to `31` of panel `4`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 4 24 6081 0x67ea7f06ba67a454

even_table_node 4 25 6081 0x2baa155dcfff6995

even_table_node 4 26 6081 0x7c53c6b1fa7d3b5e

even_table_node 4 27 6081 0x78eed2eab75fcc59

even_table_node 4 28 6081 0x8b5c303a364ff24a

even_table_node 4 29 6081 0xc1a5578bde9e3713

even_table_node 4 30 6081 0xd263fa80d654ae6a

even_table_node 4 31 6081 0xe5b7917104db3a3a

end NavierStokes.Nonuniqueness.Ball
