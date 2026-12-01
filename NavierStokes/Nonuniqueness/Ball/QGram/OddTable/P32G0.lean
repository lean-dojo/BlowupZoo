/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The odd table kernel at nodes `0` to `31` of panel `32`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 32 0 10401 0x83f99dbf90187c88

odd_table_node 32 1 10401 0xfab81decf75e2022

odd_table_node 32 2 10401 0x337be468a6dcc095

odd_table_node 32 3 10401 0x9683da79724b12ce

odd_table_node 32 4 10401 0x3af03d32f03b34fb

odd_table_node 32 5 10401 0xe5ff8d004dc29935

odd_table_node 32 6 10401 0x00949f9d0cdc4ae1

odd_table_node 32 7 10401 0xfebded3bc73fc44c

odd_table_node 32 8 10401 0xf65cfba0ff21c3ca

odd_table_node 32 9 10401 0x2f3125270bc5db10

odd_table_node 32 10 10401 0x1b9384686a8eda21

odd_table_node 32 11 10401 0xaf9cb5cef8d50e1e

odd_table_node 32 12 10401 0xaf102a5ff7321cfe

odd_table_node 32 13 10401 0xacf0929502574d1b

odd_table_node 32 14 10401 0xe501e794729bcb4c

odd_table_node 32 15 10401 0x3e33a05c6740d80a

odd_table_node 32 16 10401 0x953832be029aa9d6

odd_table_node 32 17 10401 0x86de0c9a11150dcc

odd_table_node 32 18 10401 0x2a925caa1970ce9a

odd_table_node 32 19 10401 0x640e665be7b06493

odd_table_node 32 20 10401 0xe7ce7bce08d13307

odd_table_node 32 21 10401 0x5c37d31d698e3322

odd_table_node 32 22 10401 0x7ff17cc6ab594ea8

odd_table_node 32 23 10401 0x6c99086a61015f1b

odd_table_node 32 24 10401 0x8cdd6c20aba511b5

odd_table_node 32 25 10401 0x5efdf89dec6aba0c

odd_table_node 32 26 10401 0xa2988beca6803862

odd_table_node 32 27 10401 0x7d7b04efa045c307

odd_table_node 32 28 10401 0x2a4fe563c0ba7485

odd_table_node 32 29 10401 0xd3798d91c92475be

odd_table_node 32 30 10401 0x58feaab121443f14

odd_table_node 32 31 10401 0x66ac926a3b35a0d6

end NavierStokes.Nonuniqueness.Ball
