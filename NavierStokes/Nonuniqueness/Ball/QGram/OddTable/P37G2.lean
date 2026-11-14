/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The odd table kernel at nodes `16` to `23` of panel `37`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 37 16 10401 0x394014d852d7d044

odd_table_node 37 17 10401 0x1759b5658177d032

odd_table_node 37 18 10401 0x7c29fc11e3686ef4

odd_table_node 37 19 10401 0x16a8d0ed2925aedf

odd_table_node 37 20 10401 0xfb0c0c6408997349

odd_table_node 37 21 10401 0x493d079b7582a5f7

odd_table_node 37 22 10401 0x52dfa08daf49d858

odd_table_node 37 23 10401 0x4b7b70117ec9fa23

end NavierStokes.Nonuniqueness.Ball
