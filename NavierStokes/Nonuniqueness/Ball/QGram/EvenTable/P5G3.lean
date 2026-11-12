/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The even table kernel at nodes `24` to `31` of panel `5`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 5 24 6081 0x5499b7ddc0f3fb9e

even_table_node 5 25 6081 0xf146cd596ed9e5f1

even_table_node 5 26 6081 0x1a73c87a307dbfb4

even_table_node 5 27 6081 0x2759ba93d81013b8

even_table_node 5 28 6081 0xdbbc2845ccdedac9

even_table_node 5 29 6081 0x378d1549fc77244a

even_table_node 5 30 6081 0x321887b49554c4fa

even_table_node 5 31 6081 0xa916bd3c1183d5f5

end NavierStokes.Nonuniqueness.Ball
