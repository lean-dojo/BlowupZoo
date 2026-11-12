/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The odd table kernel at nodes `0` to `7` of panel `17`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 17 0 10401 0x374f5e23fb509594

odd_table_node 17 1 10401 0x5202b5bbbca1e5bc

odd_table_node 17 2 10401 0xf6b9b7c98553fbe9

odd_table_node 17 3 10401 0xbab5783bc0df95d4

odd_table_node 17 4 10401 0xa6ca1c28ffba097e

odd_table_node 17 5 10401 0x3385caa3c6971725

odd_table_node 17 6 10401 0x2655e3d1b5c98e82

odd_table_node 17 7 10401 0x636980cb3f16cb64

end NavierStokes.Nonuniqueness.Ball
