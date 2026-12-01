/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The odd table kernel at nodes `0` to `31` of panel `12`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 12 0 10401 0xd81f23fe7c415ffb

odd_table_node 12 1 10401 0x964e41eed255e127

odd_table_node 12 2 10401 0x5d604f02bd403d53

odd_table_node 12 3 10401 0xe9daca01462a7db0

odd_table_node 12 4 10401 0x997a2e37c60a66c0

odd_table_node 12 5 10401 0xd86db045862436ae

odd_table_node 12 6 10401 0x38a8914b88533f8e

odd_table_node 12 7 10401 0x8bb5f3860b72269c

odd_table_node 12 8 10401 0x0c08b860505bc9c6

odd_table_node 12 9 10401 0x4089b5c6f6511300

odd_table_node 12 10 10401 0x697a3fad36b813d4

odd_table_node 12 11 10401 0x8aaaa5ac5071d4d2

odd_table_node 12 12 10401 0x614a854c029280df

odd_table_node 12 13 10401 0xfcc3745881c78f9b

odd_table_node 12 14 10401 0x9749743ce53ba832

odd_table_node 12 15 10401 0x8bd7f18c10620b62

odd_table_node 12 16 10401 0x89a35957b60961bf

odd_table_node 12 17 10401 0x9031cfc0401f22e0

odd_table_node 12 18 10401 0xa9d41cd1c081e467

odd_table_node 12 19 10401 0x92302bceaeeb58ae

odd_table_node 12 20 10401 0x1c4c0d183b2a7948

odd_table_node 12 21 10401 0x5ab5677c92d302af

odd_table_node 12 22 10401 0x8f07750cd58cc33d

odd_table_node 12 23 10401 0x29e8088ce10f1a0c

odd_table_node 12 24 10401 0x2c00ac7c3484c71b

odd_table_node 12 25 10401 0x55c61167296bec3b

odd_table_node 12 26 10401 0xf35039b8ae3147c6

odd_table_node 12 27 10401 0x4600734dbf4bab67

odd_table_node 12 28 10401 0x9f9d906eead6dad1

odd_table_node 12 29 10401 0x3b0abe5c40905605

odd_table_node 12 30 10401 0xc8fdf8522fa3b591

odd_table_node 12 31 10401 0xe5716b39209b51a8

end NavierStokes.Nonuniqueness.Ball
