/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The odd table kernel at nodes `8` to `15` of panel `15`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 15 8 10401 0xbabe4846d8f8621c

odd_table_node 15 9 10401 0x6375d3f206c80b29

odd_table_node 15 10 10401 0x06e494694772e586

odd_table_node 15 11 10401 0x95e06c1a72bbdbd1

odd_table_node 15 12 10401 0x51954808d601397b

odd_table_node 15 13 10401 0x3ac201746f13f88a

odd_table_node 15 14 10401 0x35ca81de8e95f296

odd_table_node 15 15 10401 0x25d2e9791f9a5c5f

end NavierStokes.Nonuniqueness.Ball
