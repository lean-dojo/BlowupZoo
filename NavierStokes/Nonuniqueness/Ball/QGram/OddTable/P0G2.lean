/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The odd table kernel at nodes `16` to `23` of panel `0`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 0 16 10401 0x8ef8d8034038964d

odd_table_node 0 17 10401 0xed7de7ed1bc7c885

odd_table_node 0 18 10401 0x7fe035afc8a0b081

odd_table_node 0 19 10401 0x54393aaf368722b8

odd_table_node 0 20 10401 0x081986edbfbfef41

odd_table_node 0 21 10401 0xf89ba77aa06fa940

odd_table_node 0 22 10401 0xe87fff540d0e3e07

odd_table_node 0 23 10401 0x838a8657be5f1a54

end NavierStokes.Nonuniqueness.Ball
