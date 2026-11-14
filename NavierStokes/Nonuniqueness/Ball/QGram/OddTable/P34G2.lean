/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The odd table kernel at nodes `16` to `23` of panel `34`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 34 16 10401 0x6b39584548dd9bce

odd_table_node 34 17 10401 0x06b0d17897187dac

odd_table_node 34 18 10401 0x09390a10d926c3b7

odd_table_node 34 19 10401 0x11f7e9a974bcbc86

odd_table_node 34 20 10401 0x21a9a8be9fc9e383

odd_table_node 34 21 10401 0x018233056c2f8cd1

odd_table_node 34 22 10401 0xdeecf8b353005ffd

odd_table_node 34 23 10401 0xf298328334bf6275

end NavierStokes.Nonuniqueness.Ball
