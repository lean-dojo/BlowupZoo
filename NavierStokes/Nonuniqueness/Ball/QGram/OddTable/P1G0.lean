/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The odd table kernel at nodes `0` to `31` of panel `1`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 1 0 10401 0x33d740beda88a6b2

odd_table_node 1 1 10401 0xcb8a16f41c87effe

odd_table_node 1 2 10401 0xefe247fe8e1123db

odd_table_node 1 3 10401 0xb1da734ddac225b7

odd_table_node 1 4 10401 0x8f0edc1f12339116

odd_table_node 1 5 10401 0x3219d38227b77b5c

odd_table_node 1 6 10401 0x05f0a669eeac75b4

odd_table_node 1 7 10401 0xa813fa087a3b23ff

odd_table_node 1 8 10401 0x44142a3d0683ec2f

odd_table_node 1 9 10401 0xb849a8d01717800e

odd_table_node 1 10 10401 0x7bad1b093ec886fd

odd_table_node 1 11 10401 0x66cd317400f1b3db

odd_table_node 1 12 10401 0xc7f2ebeac3c0e3d6

odd_table_node 1 13 10401 0x7086a7f6800c6f1f

odd_table_node 1 14 10401 0x860273f94a0a282b

odd_table_node 1 15 10401 0x7b6dfac799bc4256

odd_table_node 1 16 10401 0x5359d1ef2d28a46d

odd_table_node 1 17 10401 0x700f092eec41925f

odd_table_node 1 18 10401 0xb9200a30361c3234

odd_table_node 1 19 10401 0x240174b24803be9f

odd_table_node 1 20 10401 0x272511843d6dfe5d

odd_table_node 1 21 10401 0x1ec276265acaadb7

odd_table_node 1 22 10401 0x26a26282a500265f

odd_table_node 1 23 10401 0x346ff37e381807aa

odd_table_node 1 24 10401 0x0ab66a81704bd4f2

odd_table_node 1 25 10401 0x7c34701f9250e79d

odd_table_node 1 26 10401 0x67c9a202c7315614

odd_table_node 1 27 10401 0x548472e92aa51071

odd_table_node 1 28 10401 0x4b79daca12333bb9

odd_table_node 1 29 10401 0x85a2f55dbc06ad71

odd_table_node 1 30 10401 0x294ad7621c617788

odd_table_node 1 31 10401 0x1e9b25ed964379ce

end NavierStokes.Nonuniqueness.Ball
