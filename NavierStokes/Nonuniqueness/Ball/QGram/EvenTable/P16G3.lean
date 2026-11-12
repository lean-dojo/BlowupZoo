/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The even table kernel at nodes `24` to `31` of panel `16`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 16 24 6081 0xf4b4c4cc4fa1fcaf

even_table_node 16 25 6081 0x73a25fc1bc2c7d03

even_table_node 16 26 6081 0xd272852e2b6eb651

even_table_node 16 27 6081 0x924b0bfe43630211

even_table_node 16 28 6081 0x086185e55c63f8d9

even_table_node 16 29 6081 0x378d50c0aab998e3

even_table_node 16 30 6081 0x31052176f7c2cbda

even_table_node 16 31 6081 0x01382c0fd8377fbd

end NavierStokes.Nonuniqueness.Ball
