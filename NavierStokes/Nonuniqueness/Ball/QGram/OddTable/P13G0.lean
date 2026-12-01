/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The odd table kernel at nodes `0` to `31` of panel `13`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 13 0 10401 0xc596f8a731d0a4b0

odd_table_node 13 1 10401 0x58171b260759d899

odd_table_node 13 2 10401 0xa27093b377edebf3

odd_table_node 13 3 10401 0xa3a274d8318acd7a

odd_table_node 13 4 10401 0x4084f1f53e9b1370

odd_table_node 13 5 10401 0xd2afd65099db61a0

odd_table_node 13 6 10401 0x7bb100f0a6318200

odd_table_node 13 7 10401 0xe8d03adc84339396

odd_table_node 13 8 10401 0x7345ac5358aea751

odd_table_node 13 9 10401 0xbd4b36a0bf5f9f1e

odd_table_node 13 10 10401 0x85712ab321e13d32

odd_table_node 13 11 10401 0x425721227ae82c52

odd_table_node 13 12 10401 0x3e999e34daa89d3d

odd_table_node 13 13 10401 0x245f7605e0916580

odd_table_node 13 14 10401 0x8961ed10c790c963

odd_table_node 13 15 10401 0xe902e54c13170e4c

odd_table_node 13 16 10401 0x38883b6cb2fbb517

odd_table_node 13 17 10401 0x24d1e69682aba62f

odd_table_node 13 18 10401 0x870095a223b2de45

odd_table_node 13 19 10401 0xebf24e9f8541d218

odd_table_node 13 20 10401 0x55116b9747bb1e6d

odd_table_node 13 21 10401 0x8cdb51dac4f0c956

odd_table_node 13 22 10401 0x5946ccefb4816bb5

odd_table_node 13 23 10401 0x00caecb2b0062b51

odd_table_node 13 24 10401 0xf532eedf48e55efa

odd_table_node 13 25 10401 0xea68201bd46f86c8

odd_table_node 13 26 10401 0x2c03f6dab0ffe2bd

odd_table_node 13 27 10401 0x51973a528ca654df

odd_table_node 13 28 10401 0xbc8e00033e176bcf

odd_table_node 13 29 10401 0x82e60218953cb587

odd_table_node 13 30 10401 0xe84403477a649400

odd_table_node 13 31 10401 0xeb61da1f53b3b59c

end NavierStokes.Nonuniqueness.Ball
