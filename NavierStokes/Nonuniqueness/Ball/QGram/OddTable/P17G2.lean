/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The odd table kernel at nodes `16` to `23` of panel `17`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 17 16 10401 0xb7a5445753c451f3

odd_table_node 17 17 10401 0x1939a3e87afa57cf

odd_table_node 17 18 10401 0xfd0bd1d5fd306b71

odd_table_node 17 19 10401 0x7efc581f5053d348

odd_table_node 17 20 10401 0x737c1a177bd0d8b8

odd_table_node 17 21 10401 0x21b4be2c4081a998

odd_table_node 17 22 10401 0x738a6f4f9469f1e0

odd_table_node 17 23 10401 0x8a6ce63edd628c62

end NavierStokes.Nonuniqueness.Ball
