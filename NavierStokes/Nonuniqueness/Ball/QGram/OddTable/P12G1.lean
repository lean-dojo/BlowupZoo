/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The odd table kernel at nodes `8` to `15` of panel `12`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 12 8 10401 0x0c08b860505bc9c6

odd_table_node 12 9 10401 0x4089b5c6f6511300

odd_table_node 12 10 10401 0x697a3fad36b813d4

odd_table_node 12 11 10401 0x8aaaa5ac5071d4d2

odd_table_node 12 12 10401 0x614a854c029280df

odd_table_node 12 13 10401 0xfcc3745881c78f9b

odd_table_node 12 14 10401 0x9749743ce53ba832

odd_table_node 12 15 10401 0x8bd7f18c10620b62

end NavierStokes.Nonuniqueness.Ball
