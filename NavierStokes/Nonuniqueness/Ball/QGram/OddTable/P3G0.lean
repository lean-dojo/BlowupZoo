/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3

/-!
# The odd table kernel at nodes `0` to `31` of panel `3`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 3 0 10401 0xbb59d69429498ab6

odd_table_node 3 1 10401 0x30100f04b118fda8

odd_table_node 3 2 10401 0xa8a0a843b0077fdf

odd_table_node 3 3 10401 0x08080ee03288b5b1

odd_table_node 3 4 10401 0xce63216f99d70e43

odd_table_node 3 5 10401 0xf8fed3e3f05cab2d

odd_table_node 3 6 10401 0xa06a97e6b49120d1

odd_table_node 3 7 10401 0xa74e7d5a47beefeb

odd_table_node 3 8 10401 0x97d54a3e4cdb7f67

odd_table_node 3 9 10401 0xf361c14e335e7a74

odd_table_node 3 10 10401 0xe453d11a658431d8

odd_table_node 3 11 10401 0x7c5c959bd968168f

odd_table_node 3 12 10401 0xa9ffeb86d21ef97d

odd_table_node 3 13 10401 0x5224e0dec822d1fb

odd_table_node 3 14 10401 0xc976600415092ad4

odd_table_node 3 15 10401 0x2a2e4401c2d5cdf3

odd_table_node 3 16 10401 0x6afec39ac67b078e

odd_table_node 3 17 10401 0xa5196e61af03b023

odd_table_node 3 18 10401 0xfc2464e4b0fb5637

odd_table_node 3 19 10401 0x3c67a7bf4daf14ac

odd_table_node 3 20 10401 0x47fa42b7f506cc66

odd_table_node 3 21 10401 0xa434a4a300afcfaf

odd_table_node 3 22 10401 0x9e1ab02c1f071415

odd_table_node 3 23 10401 0x54d0a8f615e49331

odd_table_node 3 24 10401 0x2f423be0e59c2c2e

odd_table_node 3 25 10401 0x734aa2cd9e16f9c5

odd_table_node 3 26 10401 0xa706dd47582b378a

odd_table_node 3 27 10401 0xec67ce5b1a824150

odd_table_node 3 28 10401 0x938ee59c8823682b

odd_table_node 3 29 10401 0x170958ce375ef9a5

odd_table_node 3 30 10401 0x6c8ab958deb5c925

odd_table_node 3 31 10401 0xb5c6bde7c74608e3

end NavierStokes.Nonuniqueness.Ball
