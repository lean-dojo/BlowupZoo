/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The even table kernel at nodes `0` to `15` of panel `7`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 7 0 6081 0xecd2b8006fb5fb10

even_table_node 7 1 6081 0xe8657e52b0d380e6

even_table_node 7 2 6081 0x4ed1e1261b00cd79

even_table_node 7 3 6081 0x3372b37bafb746c0

even_table_node 7 4 6081 0xd6d175e0d2e44b6a

even_table_node 7 5 6081 0x93ebb82cb8178972

even_table_node 7 6 6081 0x3db7cde9feab5e57

even_table_node 7 7 6081 0x9307aeef78ae1121

even_table_node 7 8 6081 0xb50d06e32e7a7d12

even_table_node 7 9 6081 0xec98117128291eb7

even_table_node 7 10 6081 0x440c44876280e04c

even_table_node 7 11 6081 0xb536b69f5c1a960c

even_table_node 7 12 6081 0xe2ced0eee58d0352

even_table_node 7 13 6081 0x1e15fd440e3e1e6f

even_table_node 7 14 6081 0x640c9e8e2c87da44

even_table_node 7 15 6081 0x5d03f711cca90e7d

end NavierStokes.Nonuniqueness.Ball
