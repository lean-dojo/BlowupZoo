/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11

/-!
# The even table kernel at nodes `8` to `15` of panel `11`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 11 8 6081 0xd5f40cdc3585e4ab

even_table_node 11 9 6081 0x707fe09ec2814653

even_table_node 11 10 6081 0x1e8e303da8d80167

even_table_node 11 11 6081 0xa34cf1760e94e309

even_table_node 11 12 6081 0xa274ff076c6758b2

even_table_node 11 13 6081 0x8bf0d043194a27e1

even_table_node 11 14 6081 0xbd7c69697704eab8

even_table_node 11 15 6081 0xc63a980f995ca997

end NavierStokes.Nonuniqueness.Ball
