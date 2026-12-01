/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The even table kernel at nodes `16` to `31` of panel `16`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 16 16 6081 0xcef6637a79406c16

even_table_node 16 17 6081 0x25ccdf99fd307e3f

even_table_node 16 18 6081 0x2e2d97ff3d34b9d0

even_table_node 16 19 6081 0x1a0e492025713d7c

even_table_node 16 20 6081 0x413fc3f117d1b5ca

even_table_node 16 21 6081 0x51450abd6417d4dc

even_table_node 16 22 6081 0xbbe01b185c9134e0

even_table_node 16 23 6081 0x5b1fc34c0eb5fc8a

even_table_node 16 24 6081 0xf4b4c4cc4fa1fcaf

even_table_node 16 25 6081 0x73a25fc1bc2c7d03

even_table_node 16 26 6081 0xd272852e2b6eb651

even_table_node 16 27 6081 0x924b0bfe43630211

even_table_node 16 28 6081 0x086185e55c63f8d9

even_table_node 16 29 6081 0x378d50c0aab998e3

even_table_node 16 30 6081 0x31052176f7c2cbda

even_table_node 16 31 6081 0x01382c0fd8377fbd

end NavierStokes.Nonuniqueness.Ball
