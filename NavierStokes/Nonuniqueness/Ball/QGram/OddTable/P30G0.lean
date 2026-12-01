/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30

/-!
# The odd table kernel at nodes `0` to `31` of panel `30`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 30 0 10401 0x11565113f94e5b9a

odd_table_node 30 1 10401 0x95c039f4c7fc5c41

odd_table_node 30 2 10401 0xb14733d326082413

odd_table_node 30 3 10401 0x552bd16693a89b51

odd_table_node 30 4 10401 0x492c19d8ae8c50c8

odd_table_node 30 5 10401 0xfd87f71f78f43327

odd_table_node 30 6 10401 0x5bc3c83849fd5898

odd_table_node 30 7 10401 0x5645136d23d97420

odd_table_node 30 8 10401 0x7d6d1af9cbbaf573

odd_table_node 30 9 10401 0x03129179132beab8

odd_table_node 30 10 10401 0x83bc2e68a9b3b5d5

odd_table_node 30 11 10401 0x88e5b47d8ce8ea1c

odd_table_node 30 12 10401 0xf4413b83896811f2

odd_table_node 30 13 10401 0xc1679e53483ba39b

odd_table_node 30 14 10401 0x948f1f693c12544c

odd_table_node 30 15 10401 0x106a434f0b6ed746

odd_table_node 30 16 10401 0xba686216617cd5f2

odd_table_node 30 17 10401 0x43b4d6429912451b

odd_table_node 30 18 10401 0xe2e3d07233978d4e

odd_table_node 30 19 10401 0x88175bc5770a4c15

odd_table_node 30 20 10401 0x19f487c19d4ea1ba

odd_table_node 30 21 10401 0x85157cc6347b2319

odd_table_node 30 22 10401 0x2a007dc457e3c3f1

odd_table_node 30 23 10401 0xac921adb611d02bb

odd_table_node 30 24 10401 0x27f91324c68a2f02

odd_table_node 30 25 10401 0xc4630d463073c82c

odd_table_node 30 26 10401 0x3b83592086e9d62c

odd_table_node 30 27 10401 0x6ccf9e4f009345f7

odd_table_node 30 28 10401 0x5089b0164e1fad45

odd_table_node 30 29 10401 0xae072cb91700eba0

odd_table_node 30 30 10401 0xf8a5b170ec76db6d

odd_table_node 30 31 10401 0x5fffa2d15107749e

end NavierStokes.Nonuniqueness.Ball
