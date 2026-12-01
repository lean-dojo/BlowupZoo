/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17

/-!
# The even table kernel at nodes `16` to `31` of panel `17`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 17 16 6081 0x293bda65cc155916

even_table_node 17 17 6081 0xf5d4c82a683d75f8

even_table_node 17 18 6081 0x386cc897fb6ce09a

even_table_node 17 19 6081 0xbd56bb5812bd8354

even_table_node 17 20 6081 0xdc36f074c7caff9b

even_table_node 17 21 6081 0x5b3f45406d755ee7

even_table_node 17 22 6081 0x94302175e3684293

even_table_node 17 23 6081 0xa75db02863bab653

even_table_node 17 24 6081 0x36f4971fa08c5a0f

even_table_node 17 25 6081 0x84f6d68d8ac76653

even_table_node 17 26 6081 0x180e35990c97979a

even_table_node 17 27 6081 0x86391e2777e010bf

even_table_node 17 28 6081 0xf961a74c7ef6a671

even_table_node 17 29 6081 0x4a1fdbd9b98164e2

even_table_node 17 30 6081 0x455d2a48494e34df

even_table_node 17 31 6081 0xe212f138027cab98

end NavierStokes.Nonuniqueness.Ball
