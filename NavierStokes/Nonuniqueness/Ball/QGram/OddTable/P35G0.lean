/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The odd table kernel at nodes `0` to `7` of panel `35`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 35 0 10401 0x8d6b5093fecff5cc

odd_table_node 35 1 10401 0x43e1dc4cdd20deb4

odd_table_node 35 2 10401 0xeb87363576f2d1fc

odd_table_node 35 3 10401 0x3011ffb31d5b625d

odd_table_node 35 4 10401 0xabbf9d79c0e261ee

odd_table_node 35 5 10401 0x24feea0c443b12d2

odd_table_node 35 6 10401 0xbaf5e3c64672bc55

odd_table_node 35 7 10401 0x182bbab366d1688f

end NavierStokes.Nonuniqueness.Ball
