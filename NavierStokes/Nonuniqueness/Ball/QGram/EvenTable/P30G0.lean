/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The even table kernel at nodes `0` to `15` of panel `30`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 30 0 6081 0x78f101ef34de5a97

even_table_node 30 1 6081 0x98e1f76db72b8e4b

even_table_node 30 2 6081 0xa499e5f75eef380b

even_table_node 30 3 6081 0x71e57f422210ca5b

even_table_node 30 4 6081 0xcc5f9a852a1d48cf

even_table_node 30 5 6081 0x8b3a4c6bfbdd0ec3

even_table_node 30 6 6081 0x2eef19b11ccb5222

even_table_node 30 7 6081 0x997026313a0d26df

even_table_node 30 8 6081 0x0a83b564b2035d81

even_table_node 30 9 6081 0xd7020965dada15dc

even_table_node 30 10 6081 0x53c65fba09c0f09d

even_table_node 30 11 6081 0xa62d796e2ea956f1

even_table_node 30 12 6081 0x9ec274a5d23b86c3

even_table_node 30 13 6081 0xb3fe77833930616e

even_table_node 30 14 6081 0xfb63e445324786b4

even_table_node 30 15 6081 0xcf7f0d72789e4d8a

end NavierStokes.Nonuniqueness.Ball
