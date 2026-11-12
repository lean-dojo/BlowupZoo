/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14

/-!
# The even table kernel at nodes `0` to `7` of panel `14`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 14 0 6081 0xac916813975e9b77

even_table_node 14 1 6081 0x84e632cae91454a3

even_table_node 14 2 6081 0x40384c56331935dc

even_table_node 14 3 6081 0x7692b887cc2b698c

even_table_node 14 4 6081 0x0caecc4b63d36b48

even_table_node 14 5 6081 0x261f847a5be43c31

even_table_node 14 6 6081 0x5b50254845439154

even_table_node 14 7 6081 0x6904989bb97cb31b

end NavierStokes.Nonuniqueness.Ball
