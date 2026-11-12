/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20

/-!
# The even table kernel at nodes `24` to `31` of panel `20`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 20 24 6081 0xe5c8c5253026583f

even_table_node 20 25 6081 0x2d3ccf73502af817

even_table_node 20 26 6081 0x05bc4ee65661a9d0

even_table_node 20 27 6081 0xa4c02b2fe13c3dc3

even_table_node 20 28 6081 0x85ae8415018c6b6c

even_table_node 20 29 6081 0x2345c6d5e0c8172a

even_table_node 20 30 6081 0xb1bf27c315feaa7b

even_table_node 20 31 6081 0x2eeafeeba146f2ad

end NavierStokes.Nonuniqueness.Ball
