/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The even table kernel at nodes `16` to `31` of panel `5`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 5 16 6081 0xbe4b4d34b04f9c2a

even_table_node 5 17 6081 0x6e15ab9cb96d2d7b

even_table_node 5 18 6081 0x196dc93756053d55

even_table_node 5 19 6081 0x926e85f621ca6ae3

even_table_node 5 20 6081 0xa053f30d9dc22b02

even_table_node 5 21 6081 0xeeef2781eb25f98a

even_table_node 5 22 6081 0x6b3ecd107c0c4f19

even_table_node 5 23 6081 0x066bbf402dfad44c

even_table_node 5 24 6081 0x5499b7ddc0f3fb9e

even_table_node 5 25 6081 0xf146cd596ed9e5f1

even_table_node 5 26 6081 0x1a73c87a307dbfb4

even_table_node 5 27 6081 0x2759ba93d81013b8

even_table_node 5 28 6081 0xdbbc2845ccdedac9

even_table_node 5 29 6081 0x378d1549fc77244a

even_table_node 5 30 6081 0x321887b49554c4fa

even_table_node 5 31 6081 0xa916bd3c1183d5f5

end NavierStokes.Nonuniqueness.Ball
