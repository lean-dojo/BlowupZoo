/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26

/-!
# The even table kernel at nodes `24` to `31` of panel `26`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 26 24 6081 0xe96e4ca6957edd5c

even_table_node 26 25 6081 0x7336266ae575194b

even_table_node 26 26 6081 0xc5ab9f9c104dbef2

even_table_node 26 27 6081 0xd037db93e7af82e2

even_table_node 26 28 6081 0x07779f12200f0bee

even_table_node 26 29 6081 0xd1c72dc3fa8e68bf

even_table_node 26 30 6081 0x22fd79dc4cb14b47

even_table_node 26 31 6081 0x7b15a4df517875f4

end NavierStokes.Nonuniqueness.Ball
