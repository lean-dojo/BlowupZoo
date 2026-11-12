/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27

/-!
# The even table kernel at nodes `16` to `23` of panel `27`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 27 16 6081 0x15ecc67d3509e53c

even_table_node 27 17 6081 0xe73b55cbdd37273b

even_table_node 27 18 6081 0x247e6a0956cccfa1

even_table_node 27 19 6081 0xfc96c46b7c802217

even_table_node 27 20 6081 0x946210fb296697a8

even_table_node 27 21 6081 0x19666225795e9f66

even_table_node 27 22 6081 0x4ba4b97eb3c3ce5c

even_table_node 27 23 6081 0x2f9efb1a78aaa970

end NavierStokes.Nonuniqueness.Ball
