/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The odd table kernel at nodes `16` to `23` of panel `4`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 4 16 10401 0xa6cf4a6c338ea01f

odd_table_node 4 17 10401 0x6082c3ed64813ea7

odd_table_node 4 18 10401 0x50b3914ecf7b8f0c

odd_table_node 4 19 10401 0x2348fb1071de5c0f

odd_table_node 4 20 10401 0xc97e1368ca2b9d79

odd_table_node 4 21 10401 0x90f50c443e93ae22

odd_table_node 4 22 10401 0xeb3d56ef58af6511

odd_table_node 4 23 10401 0xdd5c5b12b73edbe7

end NavierStokes.Nonuniqueness.Ball
