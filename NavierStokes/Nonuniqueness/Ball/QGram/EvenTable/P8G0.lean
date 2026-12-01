/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The even table kernel at nodes `0` to `15` of panel `8`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 8 0 6081 0x332d9679ad60fe70

even_table_node 8 1 6081 0xadfdf25462ef873f

even_table_node 8 2 6081 0x33a8066e31ded4d4

even_table_node 8 3 6081 0x7a53dee31dc50ca7

even_table_node 8 4 6081 0xe2909bcba6106eee

even_table_node 8 5 6081 0xe6cb6913a00e9ef5

even_table_node 8 6 6081 0xbb7bf181e25323de

even_table_node 8 7 6081 0x8e128d861498b0bf

even_table_node 8 8 6081 0x1f7a8f35a73be690

even_table_node 8 9 6081 0xd76b14a0b14bef3f

even_table_node 8 10 6081 0xd26680104e7ac215

even_table_node 8 11 6081 0x10413890e226e5c8

even_table_node 8 12 6081 0x39b2d0775a8ba326

even_table_node 8 13 6081 0x7638e5801da776dd

even_table_node 8 14 6081 0xf10cc3f6a0781c78

even_table_node 8 15 6081 0x104a466544de9bfa

end NavierStokes.Nonuniqueness.Ball
