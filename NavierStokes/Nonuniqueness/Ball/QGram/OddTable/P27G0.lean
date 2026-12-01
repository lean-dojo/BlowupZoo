/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The odd table kernel at nodes `0` to `31` of panel `27`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 27 0 10401 0x4856f3ac1150d188

odd_table_node 27 1 10401 0x77a34d9c46796dfb

odd_table_node 27 2 10401 0x69712e1f065ee8b5

odd_table_node 27 3 10401 0x6c1c5606095b54c7

odd_table_node 27 4 10401 0xe3fa6829735e4289

odd_table_node 27 5 10401 0x64a39e70766cb51b

odd_table_node 27 6 10401 0x5f6649d7d2ca0929

odd_table_node 27 7 10401 0x7516c25b6cd91418

odd_table_node 27 8 10401 0x2a7c654b6040f395

odd_table_node 27 9 10401 0x36b2fefebb2743cf

odd_table_node 27 10 10401 0xdcd61d3fbf955528

odd_table_node 27 11 10401 0x5facac145b7cce4d

odd_table_node 27 12 10401 0x98df2ebce3d49441

odd_table_node 27 13 10401 0x106fdd1229404189

odd_table_node 27 14 10401 0x42e4d6aa374a4a36

odd_table_node 27 15 10401 0x321030a36defe7c9

odd_table_node 27 16 10401 0xb364141b72f86100

odd_table_node 27 17 10401 0xface1c76a9bbd765

odd_table_node 27 18 10401 0x151709ba7ffce966

odd_table_node 27 19 10401 0x6fdaa214baab5891

odd_table_node 27 20 10401 0x5b1b4b1d74456295

odd_table_node 27 21 10401 0x3aa04b65d771df17

odd_table_node 27 22 10401 0x2c2e6c47af7231f5

odd_table_node 27 23 10401 0xdc70b657963000b6

odd_table_node 27 24 10401 0xb45412837e27aac6

odd_table_node 27 25 10401 0xa12944941f8a6a68

odd_table_node 27 26 10401 0x7dd83b3f5eb2eeab

odd_table_node 27 27 10401 0x08d641df15d2ce0c

odd_table_node 27 28 10401 0x064cf6ab59a5d628

odd_table_node 27 29 10401 0xa19882bda1a27222

odd_table_node 27 30 10401 0x3e939e38055884d2

odd_table_node 27 31 10401 0xcd4451401f8fb580

end NavierStokes.Nonuniqueness.Ball
