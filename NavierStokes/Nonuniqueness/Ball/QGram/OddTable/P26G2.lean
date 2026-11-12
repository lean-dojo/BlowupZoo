/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The odd table kernel at nodes `16` to `23` of panel `26`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 26 16 10401 0xfa24da8f69071c79

odd_table_node 26 17 10401 0x3c245b52726c6574

odd_table_node 26 18 10401 0x0312d3cde0511edb

odd_table_node 26 19 10401 0x3c4880f42fe8f2c8

odd_table_node 26 20 10401 0x5c18ec271395f969

odd_table_node 26 21 10401 0x70cf7f365e248c9f

odd_table_node 26 22 10401 0xfe36222ae55ca1b0

odd_table_node 26 23 10401 0x754227152ce4def3

end NavierStokes.Nonuniqueness.Ball
