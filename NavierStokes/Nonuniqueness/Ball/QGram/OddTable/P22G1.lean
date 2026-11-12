/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The odd table kernel at nodes `8` to `15` of panel `22`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 22 8 10401 0xe891d5792fb45688

odd_table_node 22 9 10401 0x765bfebac71e5173

odd_table_node 22 10 10401 0xe1dba8e57ab48d62

odd_table_node 22 11 10401 0x256ae54261964f3c

odd_table_node 22 12 10401 0x08f0adfd10c05440

odd_table_node 22 13 10401 0x45bfff4b6a5ecce7

odd_table_node 22 14 10401 0xa04251a3f39d6db8

odd_table_node 22 15 10401 0xa98c1fa0d58b7ab8

end NavierStokes.Nonuniqueness.Ball
