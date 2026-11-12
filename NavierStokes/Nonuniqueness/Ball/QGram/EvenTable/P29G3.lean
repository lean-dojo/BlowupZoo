/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The even table kernel at nodes `24` to `31` of panel `29`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 29 24 6081 0xb2cb56418a40d3c6

even_table_node 29 25 6081 0xbd138626ffa782b3

even_table_node 29 26 6081 0x5f007015e99f6e1f

even_table_node 29 27 6081 0x67c8fa2c4718105f

even_table_node 29 28 6081 0x5c38125d28beb464

even_table_node 29 29 6081 0x9b43bcdd47b0e12f

even_table_node 29 30 6081 0x915a9f9d912c8707

even_table_node 29 31 6081 0xae66aeccd8baed66

end NavierStokes.Nonuniqueness.Ball
