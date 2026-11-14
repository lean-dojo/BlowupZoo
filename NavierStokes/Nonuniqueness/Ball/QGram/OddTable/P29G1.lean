/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The odd table kernel at nodes `8` to `15` of panel `29`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 29 8 10401 0x83b9be4ee0c6e20a

odd_table_node 29 9 10401 0xea3b50befd55cc2d

odd_table_node 29 10 10401 0x33df555a1ed60618

odd_table_node 29 11 10401 0xd69dbf137e354f0b

odd_table_node 29 12 10401 0x76d51d6be3e5d64b

odd_table_node 29 13 10401 0xe3c44398da73975f

odd_table_node 29 14 10401 0x219a60b6e8ce929d

odd_table_node 29 15 10401 0x2cda88c884ea654f

end NavierStokes.Nonuniqueness.Ball
