/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9

/-!
# The even table kernel at nodes `16` to `31` of panel `9`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 9 16 6081 0x3ae40d9e9524f4b5

even_table_node 9 17 6081 0x322de2d23a9515be

even_table_node 9 18 6081 0x92c3ed16bce0e3b0

even_table_node 9 19 6081 0xe6e28a6243af105b

even_table_node 9 20 6081 0x394d11cf76b7293e

even_table_node 9 21 6081 0x0d200b463b80e643

even_table_node 9 22 6081 0xb4245f37553eaaa8

even_table_node 9 23 6081 0xc86846644e3b93ef

even_table_node 9 24 6081 0x07155163d15c7038

even_table_node 9 25 6081 0xe90b19c465c1ebe8

even_table_node 9 26 6081 0x4433e748bc5e2578

even_table_node 9 27 6081 0x9b96088bedbc21c8

even_table_node 9 28 6081 0x59aa9ffe3ff44107

even_table_node 9 29 6081 0xd18d1dfaf6d4ba5b

even_table_node 9 30 6081 0xc3b21d9b1a524999

even_table_node 9 31 6081 0x11fa8e27b3491b02

end NavierStokes.Nonuniqueness.Ball
