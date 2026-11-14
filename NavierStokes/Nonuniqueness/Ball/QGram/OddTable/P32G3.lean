/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The odd table kernel at nodes `24` to `31` of panel `32`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 32 24 10401 0x8cdd6c20aba511b5

odd_table_node 32 25 10401 0x5efdf89dec6aba0c

odd_table_node 32 26 10401 0xa2988beca6803862

odd_table_node 32 27 10401 0x7d7b04efa045c307

odd_table_node 32 28 10401 0x2a4fe563c0ba7485

odd_table_node 32 29 10401 0xd3798d91c92475be

odd_table_node 32 30 10401 0x58feaab121443f14

odd_table_node 32 31 10401 0x66ac926a3b35a0d6

end NavierStokes.Nonuniqueness.Ball
