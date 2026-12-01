/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11

/-!
# The odd table kernel at nodes `0` to `31` of panel `11`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 11 0 10401 0x3e112b76886955a0

odd_table_node 11 1 10401 0xabb1e714566aa8a0

odd_table_node 11 2 10401 0x833240c8260316fe

odd_table_node 11 3 10401 0x281a46dfcd852511

odd_table_node 11 4 10401 0x1e5a5c545d2ef512

odd_table_node 11 5 10401 0xb7b8e36917562b60

odd_table_node 11 6 10401 0x42298295018b1ec3

odd_table_node 11 7 10401 0xf93012bfb4735da4

odd_table_node 11 8 10401 0x771f5707284a2b83

odd_table_node 11 9 10401 0x1ff652cde61f61e6

odd_table_node 11 10 10401 0x513455b7b290ce32

odd_table_node 11 11 10401 0xba00815f1c36e963

odd_table_node 11 12 10401 0x7812265a9b131742

odd_table_node 11 13 10401 0x5d63a4eec427e75c

odd_table_node 11 14 10401 0xba081679f5e7d9e9

odd_table_node 11 15 10401 0x5aeea75ffa0c3f68

odd_table_node 11 16 10401 0x68352c74bfdcef08

odd_table_node 11 17 10401 0x29d2cf4878d2f04d

odd_table_node 11 18 10401 0xf5d08ff2459edc4f

odd_table_node 11 19 10401 0x3c638515a857e25b

odd_table_node 11 20 10401 0x2a4d3fc0295aeb37

odd_table_node 11 21 10401 0x69024dd34faf9e86

odd_table_node 11 22 10401 0xa644396bc518fc5a

odd_table_node 11 23 10401 0xa762f583ce647598

odd_table_node 11 24 10401 0x54902b47fb269098

odd_table_node 11 25 10401 0x4783806c5aa318a9

odd_table_node 11 26 10401 0x7d575b348e50217f

odd_table_node 11 27 10401 0xcfb8ca99bdc1fde5

odd_table_node 11 28 10401 0xd4d02930b3eefc0c

odd_table_node 11 29 10401 0x71ad8e5c3b4721ca

odd_table_node 11 30 10401 0x116761a66e13eef0

odd_table_node 11 31 10401 0x7623836fcadf3d7c

end NavierStokes.Nonuniqueness.Ball
