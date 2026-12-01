/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The even table kernel at nodes `0` to `15` of panel `29`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 29 0 6081 0xa8347bca46e32f93

even_table_node 29 1 6081 0x294bbde199c9ce4a

even_table_node 29 2 6081 0xee575047aa57472a

even_table_node 29 3 6081 0x83678f4367b298ca

even_table_node 29 4 6081 0xb6fc322ec0cf538e

even_table_node 29 5 6081 0x9dc281e204843d82

even_table_node 29 6 6081 0x0353e3bb1f0c9c29

even_table_node 29 7 6081 0x52c47368b9ec813a

even_table_node 29 8 6081 0x2d253e0780997c6f

even_table_node 29 9 6081 0x0822f8d5a2b5105d

even_table_node 29 10 6081 0x41b9dc461f195136

even_table_node 29 11 6081 0xab7646edd8db6644

even_table_node 29 12 6081 0x424d696e1f2a1d72

even_table_node 29 13 6081 0xfc8607b2b707192a

even_table_node 29 14 6081 0xad582e7ef73ad77b

even_table_node 29 15 6081 0x32f4295073ed4119

end NavierStokes.Nonuniqueness.Ball
