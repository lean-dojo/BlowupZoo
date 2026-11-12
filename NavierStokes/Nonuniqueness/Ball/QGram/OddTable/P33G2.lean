/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The odd table kernel at nodes `16` to `23` of panel `33`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 33 16 10401 0x12cc62cd908f09a3

odd_table_node 33 17 10401 0x09d246de94de506b

odd_table_node 33 18 10401 0x49baf9b7ec4320ca

odd_table_node 33 19 10401 0x18b1980a810819dc

odd_table_node 33 20 10401 0x3aee88ba74563a93

odd_table_node 33 21 10401 0x7a07511fd4c51a62

odd_table_node 33 22 10401 0xdb5fc30b946b573c

odd_table_node 33 23 10401 0x14336b4618d60e26

end NavierStokes.Nonuniqueness.Ball
