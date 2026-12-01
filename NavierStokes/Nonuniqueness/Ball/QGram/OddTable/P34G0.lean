/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The odd table kernel at nodes `0` to `31` of panel `34`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 34 0 10401 0x6d0cc022f67affc0

odd_table_node 34 1 10401 0x763645266734d67e

odd_table_node 34 2 10401 0xae48a64970b5dc6f

odd_table_node 34 3 10401 0xeb6dba0553a7c55e

odd_table_node 34 4 10401 0xf66b85543fba6902

odd_table_node 34 5 10401 0xc69a6d5401928712

odd_table_node 34 6 10401 0xc3549de984e5b5d9

odd_table_node 34 7 10401 0x1a32f73c7323aa73

odd_table_node 34 8 10401 0x4f15d0f6ada40a74

odd_table_node 34 9 10401 0x5fc4e101fc64632a

odd_table_node 34 10 10401 0x2f7177266a9c6412

odd_table_node 34 11 10401 0x683dce7282f6f96b

odd_table_node 34 12 10401 0x0ea9b8aadcb09937

odd_table_node 34 13 10401 0x034101b6f5353338

odd_table_node 34 14 10401 0x0c0f7ef6d861224c

odd_table_node 34 15 10401 0x019ff6dc8f00ac48

odd_table_node 34 16 10401 0x6b39584548dd9bce

odd_table_node 34 17 10401 0x06b0d17897187dac

odd_table_node 34 18 10401 0x09390a10d926c3b7

odd_table_node 34 19 10401 0x11f7e9a974bcbc86

odd_table_node 34 20 10401 0x21a9a8be9fc9e383

odd_table_node 34 21 10401 0x018233056c2f8cd1

odd_table_node 34 22 10401 0xdeecf8b353005ffd

odd_table_node 34 23 10401 0xf298328334bf6275

odd_table_node 34 24 10401 0xd41898ce14cba628

odd_table_node 34 25 10401 0xfa9c84808bcc9898

odd_table_node 34 26 10401 0xf88af6474223b29f

odd_table_node 34 27 10401 0x3c37d9d114c24c70

odd_table_node 34 28 10401 0x3528523b04b0d2cc

odd_table_node 34 29 10401 0xdc63daa4426ba64d

odd_table_node 34 30 10401 0xb9c6dc93723d12ba

odd_table_node 34 31 10401 0xc29d983671996d37

end NavierStokes.Nonuniqueness.Ball
