/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3

/-!
# The odd table kernel at nodes `8` to `15` of panel `3`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 3 8 10401 0x97d54a3e4cdb7f67

odd_table_node 3 9 10401 0xf361c14e335e7a74

odd_table_node 3 10 10401 0xe453d11a658431d8

odd_table_node 3 11 10401 0x7c5c959bd968168f

odd_table_node 3 12 10401 0xa9ffeb86d21ef97d

odd_table_node 3 13 10401 0x5224e0dec822d1fb

odd_table_node 3 14 10401 0xc976600415092ad4

odd_table_node 3 15 10401 0x2a2e4401c2d5cdf3

end NavierStokes.Nonuniqueness.Ball
