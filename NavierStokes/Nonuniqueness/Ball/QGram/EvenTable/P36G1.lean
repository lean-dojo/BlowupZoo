/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The even table kernel at nodes `16` to `31` of panel `36`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 36 16 6081 0xa7e2792c2d4900b6

even_table_node 36 17 6081 0x3aeb621181ef97ed

even_table_node 36 18 6081 0x7fa34b302e6c77b0

even_table_node 36 19 6081 0x2cf483ff5a06fdc7

even_table_node 36 20 6081 0xe08b4599308f180e

even_table_node 36 21 6081 0x54368a9933d1f1e9

even_table_node 36 22 6081 0xecdf04f88bf29de5

even_table_node 36 23 6081 0x818012cabda9a38f

even_table_node 36 24 6081 0x3ba84fa6b46f5bb6

even_table_node 36 25 6081 0xf5f07d443cfb840d

even_table_node 36 26 6081 0x9aee3c5ab3937581

even_table_node 36 27 6081 0xd29b51e3c8fe9036

even_table_node 36 28 6081 0x5e0c6c9737ce646c

even_table_node 36 29 6081 0x6eb94944de3b8a7e

even_table_node 36 30 6081 0x6deb3c956f18f563

even_table_node 36 31 6081 0xf207fb87a0253e6c

end NavierStokes.Nonuniqueness.Ball
