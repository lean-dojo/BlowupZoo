/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The odd table kernel at nodes `8` to `15` of panel `7`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 7 8 10401 0xf3a06e6aefa48636

odd_table_node 7 9 10401 0xee041716472b4ae9

odd_table_node 7 10 10401 0x8b7f2fa9558df599

odd_table_node 7 11 10401 0xd30b5cc149cd6e02

odd_table_node 7 12 10401 0x6f99e47d283bdec2

odd_table_node 7 13 10401 0xc4717c4eb907d247

odd_table_node 7 14 10401 0xf611e8fdd4f4ede8

odd_table_node 7 15 10401 0xd188c0fbcfad9608

end NavierStokes.Nonuniqueness.Ball
