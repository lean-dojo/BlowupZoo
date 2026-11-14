/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The odd table kernel at nodes `16` to `23` of panel `35`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 35 16 10401 0x7a788a2e3e2ebe32

odd_table_node 35 17 10401 0xb03576d87fe53a88

odd_table_node 35 18 10401 0x6b4750c858c4c253

odd_table_node 35 19 10401 0xaee3e5a2f5496a75

odd_table_node 35 20 10401 0xec0932bba349b017

odd_table_node 35 21 10401 0xe600abd89848d4bf

odd_table_node 35 22 10401 0x4e0ff8e3076060e0

odd_table_node 35 23 10401 0x1e52a626bfae24a0

end NavierStokes.Nonuniqueness.Ball
