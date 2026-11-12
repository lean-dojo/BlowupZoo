/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The odd table kernel at nodes `16` to `23` of panel `16`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 16 16 10401 0xecb246dbbfbbbf36

odd_table_node 16 17 10401 0x142163b6757621d9

odd_table_node 16 18 10401 0x6ee2d587f8c50596

odd_table_node 16 19 10401 0xc16d8a847761290c

odd_table_node 16 20 10401 0x13db96991f109762

odd_table_node 16 21 10401 0x347ee70625dae074

odd_table_node 16 22 10401 0x45844f5fd8c2b961

odd_table_node 16 23 10401 0xe3174bd60080cdb6

end NavierStokes.Nonuniqueness.Ball
