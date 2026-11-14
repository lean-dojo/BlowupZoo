/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12

/-!
# The even table kernel at nodes `8` to `15` of panel `12`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 12 8 6081 0xfc04d849ffe1f535

even_table_node 12 9 6081 0x29561053cf1470bd

even_table_node 12 10 6081 0xe342aa201cf7ed20

even_table_node 12 11 6081 0x6f097ffdac9e80d7

even_table_node 12 12 6081 0x0b6dae5be5062800

even_table_node 12 13 6081 0xd664c1eee1be29dd

even_table_node 12 14 6081 0x25ced84a2a46cf67

even_table_node 12 15 6081 0xf0335f791558012b

end NavierStokes.Nonuniqueness.Ball
