/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13

/-!
# The even table kernel at nodes `24` to `31` of panel `13`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 13 24 6081 0x583c700acb245211

even_table_node 13 25 6081 0x92211bd94109bdb9

even_table_node 13 26 6081 0x7ba544e5805db9b6

even_table_node 13 27 6081 0x2fb3c3b2c44847d6

even_table_node 13 28 6081 0xdb73db1f284b6a04

even_table_node 13 29 6081 0xbd32d75aea4a8da7

even_table_node 13 30 6081 0xe354709d80ee0496

even_table_node 13 31 6081 0x08f251d44ba0e151

end NavierStokes.Nonuniqueness.Ball
