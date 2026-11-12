/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The odd table kernel at nodes `8` to `15` of panel `18`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 18 8 10401 0x185b9f25b3b2c2fc

odd_table_node 18 9 10401 0x21eb0881d072543d

odd_table_node 18 10 10401 0xc5ef9539636c414b

odd_table_node 18 11 10401 0x4e727fb39d0601ea

odd_table_node 18 12 10401 0x1c4683a278c94b29

odd_table_node 18 13 10401 0x925bb3176ad2bd0e

odd_table_node 18 14 10401 0x4b4ce69a32c685cc

odd_table_node 18 15 10401 0x50c6d8bce11ff054

end NavierStokes.Nonuniqueness.Ball
