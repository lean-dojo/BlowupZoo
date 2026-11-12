/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The odd table kernel at nodes `8` to `15` of panel `27`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 27 8 10401 0x2a7c654b6040f395

odd_table_node 27 9 10401 0x36b2fefebb2743cf

odd_table_node 27 10 10401 0xdcd61d3fbf955528

odd_table_node 27 11 10401 0x5facac145b7cce4d

odd_table_node 27 12 10401 0x98df2ebce3d49441

odd_table_node 27 13 10401 0x106fdd1229404189

odd_table_node 27 14 10401 0x42e4d6aa374a4a36

odd_table_node 27 15 10401 0x321030a36defe7c9

end NavierStokes.Nonuniqueness.Ball
