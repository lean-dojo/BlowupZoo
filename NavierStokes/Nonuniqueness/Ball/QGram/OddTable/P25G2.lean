/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The odd table kernel at nodes `16` to `23` of panel `25`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 25 16 10401 0x79c0b35c4c1c8750

odd_table_node 25 17 10401 0xeff5399a9532688c

odd_table_node 25 18 10401 0xc14fce89a60b5e05

odd_table_node 25 19 10401 0x8a845ba2f207d4ef

odd_table_node 25 20 10401 0x7a1a41e0ea2aa35a

odd_table_node 25 21 10401 0x4abbedf799cc9247

odd_table_node 25 22 10401 0x5f053765bc4a528a

odd_table_node 25 23 10401 0xea0a18222ac7ca60

end NavierStokes.Nonuniqueness.Ball
