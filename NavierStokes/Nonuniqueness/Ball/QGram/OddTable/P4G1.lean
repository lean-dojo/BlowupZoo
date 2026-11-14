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
# The odd table kernel at nodes `8` to `15` of panel `4`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 4 8 10401 0x0b8fcd6b37e96a9d

odd_table_node 4 9 10401 0x55c1ee563fa7ea39

odd_table_node 4 10 10401 0xc44228763683a9d7

odd_table_node 4 11 10401 0x6949450328515a69

odd_table_node 4 12 10401 0x640f485c8a50eb7f

odd_table_node 4 13 10401 0x4cb54d4c1af64baa

odd_table_node 4 14 10401 0x6d4887b088df68a3

odd_table_node 4 15 10401 0xdbf5cb20ea162095

end NavierStokes.Nonuniqueness.Ball
