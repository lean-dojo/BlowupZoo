/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The odd table kernel at nodes `0` to `7` of panel `38`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 38 0 10401 0x654139d7dc1d240f

odd_table_node 38 1 10401 0x2b282f74c6d3abae

odd_table_node 38 2 10401 0x67de9cc9c676bde9

odd_table_node 38 3 10401 0xbae09acae2ab04f3

odd_table_node 38 4 10401 0x176a57f740c18881

odd_table_node 38 5 10401 0x480aca8f16550b6a

odd_table_node 38 6 10401 0x40796d4ff3a91300

odd_table_node 38 7 10401 0x4785567494c58726

end NavierStokes.Nonuniqueness.Ball
