/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The even table kernel at nodes `16` to `31` of panel `33`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 33 16 6081 0xf1f70014cb467d09

even_table_node 33 17 6081 0x1bf84ead0d8fd60e

even_table_node 33 18 6081 0x18f87a96a625e529

even_table_node 33 19 6081 0x6afa6ae0e156071e

even_table_node 33 20 6081 0x08572326fc951bc6

even_table_node 33 21 6081 0x9c6a48849f0854b1

even_table_node 33 22 6081 0xe8e7d3f902d30b9d

even_table_node 33 23 6081 0x8aa9524c652e9723

even_table_node 33 24 6081 0x20e36622aae43145

even_table_node 33 25 6081 0x2296eaa41854a8f9

even_table_node 33 26 6081 0xa923e67640a22d68

even_table_node 33 27 6081 0xb9e5097fe1acd464

even_table_node 33 28 6081 0x02abd0a0a1e7c129

even_table_node 33 29 6081 0xb22e49e8efbc00c9

even_table_node 33 30 6081 0x6047b450ce9cec41

even_table_node 33 31 6081 0x689867b144d79255

end NavierStokes.Nonuniqueness.Ball
