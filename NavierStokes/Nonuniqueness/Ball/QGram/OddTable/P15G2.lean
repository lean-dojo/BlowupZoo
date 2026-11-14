/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The odd table kernel at nodes `16` to `23` of panel `15`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 15 16 10401 0xcd8862e1c810d629

odd_table_node 15 17 10401 0x754fabf361c7076c

odd_table_node 15 18 10401 0xb5b9015bb5f3e09b

odd_table_node 15 19 10401 0x29f3d62f85d0270a

odd_table_node 15 20 10401 0xd8bdc2a82e7c67a3

odd_table_node 15 21 10401 0xf8f130ff688d5fbd

odd_table_node 15 22 10401 0xc67518d5fa395ede

odd_table_node 15 23 10401 0x6659af6df4738d48

end NavierStokes.Nonuniqueness.Ball
