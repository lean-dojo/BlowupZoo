/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3

/-!
# The odd table kernel at nodes `16` to `23` of panel `3`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 3 16 10401 0x6afec39ac67b078e

odd_table_node 3 17 10401 0xa5196e61af03b023

odd_table_node 3 18 10401 0xfc2464e4b0fb5637

odd_table_node 3 19 10401 0x3c67a7bf4daf14ac

odd_table_node 3 20 10401 0x47fa42b7f506cc66

odd_table_node 3 21 10401 0xa434a4a300afcfaf

odd_table_node 3 22 10401 0x9e1ab02c1f071415

odd_table_node 3 23 10401 0x54d0a8f615e49331

end NavierStokes.Nonuniqueness.Ball
