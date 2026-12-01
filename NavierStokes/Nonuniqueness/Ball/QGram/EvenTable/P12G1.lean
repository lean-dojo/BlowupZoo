/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12

/-!
# The even table kernel at nodes `16` to `31` of panel `12`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 12 16 6081 0x475f7a565bf8546d

even_table_node 12 17 6081 0x83d20ec3e30928b0

even_table_node 12 18 6081 0xae26bafc0eefee2f

even_table_node 12 19 6081 0xa983e7b97310f83a

even_table_node 12 20 6081 0x34316453184e4899

even_table_node 12 21 6081 0x5934d7461b3d0535

even_table_node 12 22 6081 0xf7b3c18727289c37

even_table_node 12 23 6081 0x391c4d2c211dab62

even_table_node 12 24 6081 0xeb3aa4518a28c877

even_table_node 12 25 6081 0x7df702284df4782a

even_table_node 12 26 6081 0xc6370c32806a7ee9

even_table_node 12 27 6081 0xa49cd78058a909de

even_table_node 12 28 6081 0x81ce8e46cd342eab

even_table_node 12 29 6081 0x1adcae4d30ff64fd

even_table_node 12 30 6081 0xd7bc6be4057738b4

even_table_node 12 31 6081 0x7a4c0975b64446d0

end NavierStokes.Nonuniqueness.Ball
