/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The even table kernel at nodes `0` to `15` of panel `32`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 32 0 6081 0x103b6010ca304a6c

even_table_node 32 1 6081 0xb303e4203fe55494

even_table_node 32 2 6081 0x4bdaf32f7bf883cd

even_table_node 32 3 6081 0x12f268660c8dce83

even_table_node 32 4 6081 0x67c9a7e11f487297

even_table_node 32 5 6081 0xe2584aa578ed8576

even_table_node 32 6 6081 0xb7febd45dec4eb41

even_table_node 32 7 6081 0xdc41839dbb77809b

even_table_node 32 8 6081 0x697df517639407de

even_table_node 32 9 6081 0x2639da66d7f3fe38

even_table_node 32 10 6081 0x62da19c8906a2723

even_table_node 32 11 6081 0x5bf62835a21c0135

even_table_node 32 12 6081 0xffec3fa6eb076ad9

even_table_node 32 13 6081 0x7ed0733918ce93fc

even_table_node 32 14 6081 0x35c3029663e5c79a

even_table_node 32 15 6081 0xb0328385fc92ffbe

end NavierStokes.Nonuniqueness.Ball
