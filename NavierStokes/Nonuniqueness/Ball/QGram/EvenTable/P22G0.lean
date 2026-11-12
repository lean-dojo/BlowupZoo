/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The even table kernel at nodes `0` to `7` of panel `22`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 22 0 6081 0xd279ad3bb457ade6

even_table_node 22 1 6081 0x3741df865ddf4898

even_table_node 22 2 6081 0x7e642b1e819dc04a

even_table_node 22 3 6081 0x8d531accea730867

even_table_node 22 4 6081 0xd4aca229bf525ed8

even_table_node 22 5 6081 0xaff26690da0cb596

even_table_node 22 6 6081 0xa8cc73084e16eb9d

even_table_node 22 7 6081 0x6ca2e42b96702dd6

end NavierStokes.Nonuniqueness.Ball
