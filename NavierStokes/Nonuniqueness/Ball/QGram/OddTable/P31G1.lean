/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The odd table kernel at nodes `8` to `15` of panel `31`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 31 8 10401 0xc4959ecbfe753e02

odd_table_node 31 9 10401 0xe590d08b35a68623

odd_table_node 31 10 10401 0x0adf8f1b9a4e897c

odd_table_node 31 11 10401 0x976320d529bd6fa0

odd_table_node 31 12 10401 0xe811960ca916a1e0

odd_table_node 31 13 10401 0xb2dc5a558bf2464c

odd_table_node 31 14 10401 0xdd1dc6b98293888b

odd_table_node 31 15 10401 0x76bbf1dc803706c3

end NavierStokes.Nonuniqueness.Ball
