/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The odd table kernel at nodes `8` to `15` of panel `21`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 21 8 10401 0x5e652abe3f90e721

odd_table_node 21 9 10401 0xb444eccf52328f93

odd_table_node 21 10 10401 0xe79264b4ef86c679

odd_table_node 21 11 10401 0xfed018524841200b

odd_table_node 21 12 10401 0x4632d6c1e712bcbc

odd_table_node 21 13 10401 0x4922cfa334c36171

odd_table_node 21 14 10401 0xd0def9bd81b1e91f

odd_table_node 21 15 10401 0xfff444efd7956435

end NavierStokes.Nonuniqueness.Ball
