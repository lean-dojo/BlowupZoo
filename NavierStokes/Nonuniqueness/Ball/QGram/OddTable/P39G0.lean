/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The odd table kernel at nodes `0` to `31` of panel `39`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 39 0 10401 0xcf043e2411554f0f

odd_table_node 39 1 10401 0x821cc99005090dfa

odd_table_node 39 2 10401 0xfda7091bac16f9e3

odd_table_node 39 3 10401 0x74b8d1d18b493338

odd_table_node 39 4 10401 0x2583c677763c07fd

odd_table_node 39 5 10401 0x52377ac5369fd80d

odd_table_node 39 6 10401 0x97fa28d7b2e339e2

odd_table_node 39 7 10401 0xd281a563cd12b09b

odd_table_node 39 8 10401 0x964f3019053012fc

odd_table_node 39 9 10401 0x8bf8725aa42633d5

odd_table_node 39 10 10401 0x497eba779f1ec0c0

odd_table_node 39 11 10401 0x69a3859f5d1662c1

odd_table_node 39 12 10401 0xfd37493b43310433

odd_table_node 39 13 10401 0xaa4b97694440f9ac

odd_table_node 39 14 10401 0x9ab3f396914960b0

odd_table_node 39 15 10401 0x8d8fc4e53ba04883

odd_table_node 39 16 10401 0xc3b2e61e28ff6abd

odd_table_node 39 17 10401 0x2b62dd8dc50f3ee7

odd_table_node 39 18 10401 0x40265a2bf75ae626

odd_table_node 39 19 10401 0x78d839d4a1dd0511

odd_table_node 39 20 10401 0xa7aa111e30426279

odd_table_node 39 21 10401 0x6f6de1d4a84c6266

odd_table_node 39 22 10401 0x65e0ba324f59fe69

odd_table_node 39 23 10401 0xabe44d9e9b051ae3

odd_table_node 39 24 10401 0xad047cca684bda01

odd_table_node 39 25 10401 0xd82d389161644679

odd_table_node 39 26 10401 0x336930cc64d75ecc

odd_table_node 39 27 10401 0xc00f3388e90195aa

odd_table_node 39 28 10401 0x2e0f6d2e9ae64c54

odd_table_node 39 29 10401 0x7b712a921b852704

odd_table_node 39 30 10401 0x3e966cbadf58940f

odd_table_node 39 31 10401 0xcad8dc9cdc205013

end NavierStokes.Nonuniqueness.Ball
