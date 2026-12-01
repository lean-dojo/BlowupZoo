/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The odd table kernel at nodes `0` to `31` of panel `10`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 10 0 10401 0xa1c40114695cfafa

odd_table_node 10 1 10401 0xe9fc376e69e5dd54

odd_table_node 10 2 10401 0x95837a790789b8c0

odd_table_node 10 3 10401 0x21c2a5d1573bb69b

odd_table_node 10 4 10401 0xc1955724a8ed18cf

odd_table_node 10 5 10401 0x239f722fa304e47d

odd_table_node 10 6 10401 0xcfdeefce939d9d1e

odd_table_node 10 7 10401 0x7af6c0f7e42b6de1

odd_table_node 10 8 10401 0xbc729ec60bd665d7

odd_table_node 10 9 10401 0xd536d42cdcbf8b3c

odd_table_node 10 10 10401 0xa8d1a4a1426f0361

odd_table_node 10 11 10401 0x7f5f3b00d6ac3cc3

odd_table_node 10 12 10401 0x8c52a3cb145fd612

odd_table_node 10 13 10401 0xba77552bba6030ef

odd_table_node 10 14 10401 0x208b35d603d163b0

odd_table_node 10 15 10401 0x1bc43a882691ba1c

odd_table_node 10 16 10401 0x00c2db935ca58c80

odd_table_node 10 17 10401 0x019106f7803d133c

odd_table_node 10 18 10401 0x284986286fbb1296

odd_table_node 10 19 10401 0x443b482227cb2cda

odd_table_node 10 20 10401 0xec464c1b5cd08f41

odd_table_node 10 21 10401 0x7fe67b8167439ec5

odd_table_node 10 22 10401 0xd1b20ff297311f38

odd_table_node 10 23 10401 0xf5677555a7dc55cf

odd_table_node 10 24 10401 0xec99e1324af3e185

odd_table_node 10 25 10401 0x6e62ff73c0459522

odd_table_node 10 26 10401 0x4f485ce1b4f3f92a

odd_table_node 10 27 10401 0x1ddc45fcaa75c9f6

odd_table_node 10 28 10401 0xf991254d02da729c

odd_table_node 10 29 10401 0x2c33937783428986

odd_table_node 10 30 10401 0x5527edf13933b724

odd_table_node 10 31 10401 0x651d76d27fcbb421

end NavierStokes.Nonuniqueness.Ball
