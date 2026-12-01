/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The odd table kernel at nodes `0` to `31` of panel `16`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 16 0 10401 0x013abe4285fd3128

odd_table_node 16 1 10401 0x35e01a8fe7fba226

odd_table_node 16 2 10401 0xd5796df7d2e9a722

odd_table_node 16 3 10401 0xc109fe75f5521ceb

odd_table_node 16 4 10401 0x0e5eb6f51affdc49

odd_table_node 16 5 10401 0xb464d62fd39eab06

odd_table_node 16 6 10401 0x712ecb23c8e06251

odd_table_node 16 7 10401 0xd59437604d66cce3

odd_table_node 16 8 10401 0xe9bf1ec7a5c10b60

odd_table_node 16 9 10401 0x2b9b2d18b4f2ecc8

odd_table_node 16 10 10401 0x430fb49518cf445c

odd_table_node 16 11 10401 0xa171ada6eed82ec3

odd_table_node 16 12 10401 0xf1eb7cf9ff0990f6

odd_table_node 16 13 10401 0xcceba434bd0686ee

odd_table_node 16 14 10401 0x9b381b399ddcc851

odd_table_node 16 15 10401 0x96facde56debce75

odd_table_node 16 16 10401 0xecb246dbbfbbbf36

odd_table_node 16 17 10401 0x142163b6757621d9

odd_table_node 16 18 10401 0x6ee2d587f8c50596

odd_table_node 16 19 10401 0xc16d8a847761290c

odd_table_node 16 20 10401 0x13db96991f109762

odd_table_node 16 21 10401 0x347ee70625dae074

odd_table_node 16 22 10401 0x45844f5fd8c2b961

odd_table_node 16 23 10401 0xe3174bd60080cdb6

odd_table_node 16 24 10401 0xa294dc132856e439

odd_table_node 16 25 10401 0xc51f9404ca50d384

odd_table_node 16 26 10401 0x1335d85f818aad14

odd_table_node 16 27 10401 0xcfde5fce3274b1d8

odd_table_node 16 28 10401 0xdeac53b3e7f0e690

odd_table_node 16 29 10401 0x4c1f8791160deb89

odd_table_node 16 30 10401 0xf5cd3167e58a1f5d

odd_table_node 16 31 10401 0xb75529d999602139

end NavierStokes.Nonuniqueness.Ball
