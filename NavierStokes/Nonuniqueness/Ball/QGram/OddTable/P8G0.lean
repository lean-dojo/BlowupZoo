/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The odd table kernel at nodes `0` to `31` of panel `8`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 8 0 10401 0x9d49e7ac9661013f

odd_table_node 8 1 10401 0x0498b7a14796652f

odd_table_node 8 2 10401 0xed233831dbe00676

odd_table_node 8 3 10401 0x8e36de3e2e3cab73

odd_table_node 8 4 10401 0xb8ce18bedfd354dd

odd_table_node 8 5 10401 0xe50483b968d1dd56

odd_table_node 8 6 10401 0x3bffdfab88ee8d01

odd_table_node 8 7 10401 0xf7fc5c67c6747ed8

odd_table_node 8 8 10401 0xfbf40d3ae1c5f769

odd_table_node 8 9 10401 0xe5a3c35e9a9f8e4f

odd_table_node 8 10 10401 0x5fd665454a7e29f2

odd_table_node 8 11 10401 0x3fc42fbe02c65ffe

odd_table_node 8 12 10401 0xcc372480d168a53c

odd_table_node 8 13 10401 0xc33fb4e1a3b3a5b4

odd_table_node 8 14 10401 0x58e3c427d91917ef

odd_table_node 8 15 10401 0x6152f9e17a76af0b

odd_table_node 8 16 10401 0x37ff8eb0d8d98ff8

odd_table_node 8 17 10401 0x2f0ca87103d53f48

odd_table_node 8 18 10401 0x6968305317ece34a

odd_table_node 8 19 10401 0xaf69be2171b97e1f

odd_table_node 8 20 10401 0xac685da6f4cbf113

odd_table_node 8 21 10401 0x22711db2e31cd129

odd_table_node 8 22 10401 0xd7d5779a19f63aef

odd_table_node 8 23 10401 0x5744e1ff2a7d7d67

odd_table_node 8 24 10401 0xb2c03fc6bea1fc53

odd_table_node 8 25 10401 0x1307289bdcee7148

odd_table_node 8 26 10401 0x7de81a05fb6a3f0b

odd_table_node 8 27 10401 0x873a9751efcc93cc

odd_table_node 8 28 10401 0x7eb513fcff11f9ec

odd_table_node 8 29 10401 0x43d95cccf396dc36

odd_table_node 8 30 10401 0x816e110b32dd2a75

odd_table_node 8 31 10401 0x379280a226957d13

end NavierStokes.Nonuniqueness.Ball
