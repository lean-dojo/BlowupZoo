/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24

/-!
# The odd table kernel at nodes `8` to `15` of panel `24`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 24 8 10401 0xafd087646f4c530c

odd_table_node 24 9 10401 0x0475a529189022d9

odd_table_node 24 10 10401 0x9adaf30b393febe1

odd_table_node 24 11 10401 0xc394babf2b977a6a

odd_table_node 24 12 10401 0xf3b6f3a3fd7cfa2c

odd_table_node 24 13 10401 0x6f086213a62dffe8

odd_table_node 24 14 10401 0xf5d922670c89f17c

odd_table_node 24 15 10401 0x08d2346811b65370

end NavierStokes.Nonuniqueness.Ball
