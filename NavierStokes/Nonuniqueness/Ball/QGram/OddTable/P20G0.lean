/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The odd table kernel at nodes `0` to `31` of panel `20`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 20 0 10401 0x2bc4f5790f7c0b25

odd_table_node 20 1 10401 0x65ab510bdeaed3ad

odd_table_node 20 2 10401 0x6a3bbec31bfea9a4

odd_table_node 20 3 10401 0x386a0cb26f9c37b1

odd_table_node 20 4 10401 0x71408ff596f0ce88

odd_table_node 20 5 10401 0x0dd54899af61151e

odd_table_node 20 6 10401 0x3a0b3a0425f25cc3

odd_table_node 20 7 10401 0xa000734dffe3f9f2

odd_table_node 20 8 10401 0x24efa78c70b05c12

odd_table_node 20 9 10401 0xebd4974c3fd8a0df

odd_table_node 20 10 10401 0xa56caf3c5c364381

odd_table_node 20 11 10401 0x3a2634049d6bfa4f

odd_table_node 20 12 10401 0x06a93f7f6daff92b

odd_table_node 20 13 10401 0xb83eaa4fcce76f7b

odd_table_node 20 14 10401 0xb48a0897dc750cca

odd_table_node 20 15 10401 0x720f5ce848249fb5

odd_table_node 20 16 10401 0x62e6a79d82b2d330

odd_table_node 20 17 10401 0xa3c1e5c3eb681ed0

odd_table_node 20 18 10401 0x106737ad9b5bfd38

odd_table_node 20 19 10401 0x2f44df5e3daa18b5

odd_table_node 20 20 10401 0x9815d2ed59269aad

odd_table_node 20 21 10401 0x7e83350ba109d1ae

odd_table_node 20 22 10401 0x6c1e00d984ca184b

odd_table_node 20 23 10401 0x8a265084c53f0c65

odd_table_node 20 24 10401 0x7e83e3b02497cfc5

odd_table_node 20 25 10401 0xf7db4a193c9dd8b1

odd_table_node 20 26 10401 0x4025348ff1c4f4e7

odd_table_node 20 27 10401 0x4507ba8bc355a04b

odd_table_node 20 28 10401 0xd44b4ba72546db21

odd_table_node 20 29 10401 0xc2abfe87d34f411f

odd_table_node 20 30 10401 0x3e2f9fc19e3b0af0

odd_table_node 20 31 10401 0x407243d0b60f09e4

end NavierStokes.Nonuniqueness.Ball
