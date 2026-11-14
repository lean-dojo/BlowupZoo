/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The odd table kernel at nodes `0` to `7` of panel `19`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 19 0 10401 0xfcc9cdbe48a0318a

odd_table_node 19 1 10401 0x7a3704b58c44d290

odd_table_node 19 2 10401 0xf6b7581a24a67ff5

odd_table_node 19 3 10401 0xa7e883c76b651b71

odd_table_node 19 4 10401 0x329535315275684c

odd_table_node 19 5 10401 0x3ef11b268f79ba52

odd_table_node 19 6 10401 0xbcbfcfc5c6ebfed8

odd_table_node 19 7 10401 0xd37a5d0e2159137c

end NavierStokes.Nonuniqueness.Ball
