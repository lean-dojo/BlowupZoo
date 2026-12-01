/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The odd table kernel at nodes `0` to `31` of panel `19`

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

odd_table_node 19 8 10401 0x7f03d2cf7bb09296

odd_table_node 19 9 10401 0xe8019f5bbaded0e0

odd_table_node 19 10 10401 0xae31fd2858b05d42

odd_table_node 19 11 10401 0x19396e8958b1fbd8

odd_table_node 19 12 10401 0xdb01c66c27f095b9

odd_table_node 19 13 10401 0xe1f15fed6c271567

odd_table_node 19 14 10401 0x6f161bc33a074c08

odd_table_node 19 15 10401 0x01845cbb7c8550bc

odd_table_node 19 16 10401 0x15cfc777125de755

odd_table_node 19 17 10401 0xbc656997b9e49b2d

odd_table_node 19 18 10401 0x1dc5cd8c39e1a68b

odd_table_node 19 19 10401 0x0515b2e1e907af79

odd_table_node 19 20 10401 0xf68102041ac498a9

odd_table_node 19 21 10401 0x255e66765cab58fc

odd_table_node 19 22 10401 0x8b8a76e2d6ede71b

odd_table_node 19 23 10401 0x115248980df78a47

odd_table_node 19 24 10401 0xc886d9805a45af19

odd_table_node 19 25 10401 0x4ab6458fb9878e1c

odd_table_node 19 26 10401 0xc732921832d97b0b

odd_table_node 19 27 10401 0x5e196d8c7aeb5759

odd_table_node 19 28 10401 0xe24f9fb2f12b3171

odd_table_node 19 29 10401 0x40077c7add32fabe

odd_table_node 19 30 10401 0x4ac9db1fd9f49a29

odd_table_node 19 31 10401 0x03def55e77bddf81

end NavierStokes.Nonuniqueness.Ball
