/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The odd table kernel at nodes `16` to `23` of panel `14`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 14 16 10401 0x7a3dca215b7b7da3

odd_table_node 14 17 10401 0xcf6e9fae9faa0fa1

odd_table_node 14 18 10401 0xcb97c8be8240e096

odd_table_node 14 19 10401 0xc18cbb69dd35ea69

odd_table_node 14 20 10401 0xcdcc012b059f355a

odd_table_node 14 21 10401 0x28636d70750f7d67

odd_table_node 14 22 10401 0xfe54c7ff2ef34970

odd_table_node 14 23 10401 0xda33087b3094285e

end NavierStokes.Nonuniqueness.Ball
