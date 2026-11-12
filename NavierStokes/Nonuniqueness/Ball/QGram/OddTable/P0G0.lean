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
# The odd table kernel at nodes `0` to `7` of panel `0`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 0 0 10401 0xc019ecacbbeba37d

odd_table_node 0 1 10401 0x982def59e01798d4

odd_table_node 0 2 10401 0x3c9ef66b3314d3d9

odd_table_node 0 3 10401 0x76b8b54c55c214a8

odd_table_node 0 4 10401 0x3adc4b8addc81e8a

odd_table_node 0 5 10401 0xa217b4e7725bb323

odd_table_node 0 6 10401 0xb157c99d3e234c0b

odd_table_node 0 7 10401 0x1b871ac6bff2537e

end NavierStokes.Nonuniqueness.Ball
