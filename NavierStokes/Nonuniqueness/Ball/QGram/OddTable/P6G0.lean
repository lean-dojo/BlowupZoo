/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The odd table kernel at nodes `0` to `31` of panel `6`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 6 0 10401 0x80ed017d9e68d190

odd_table_node 6 1 10401 0x6f8f9c013ada5eb6

odd_table_node 6 2 10401 0x3b91baa814400043

odd_table_node 6 3 10401 0x09d89dfe2337c8b4

odd_table_node 6 4 10401 0x4a4b1d2adeea8860

odd_table_node 6 5 10401 0x342d5d75264552d1

odd_table_node 6 6 10401 0xaf7dd98cabf476b0

odd_table_node 6 7 10401 0x9279f7e8729ce00d

odd_table_node 6 8 10401 0x214e19e346c23354

odd_table_node 6 9 10401 0xf67ae9767d74ce86

odd_table_node 6 10 10401 0xf7d610c2d8ae56b0

odd_table_node 6 11 10401 0x46f1d281b864ebe0

odd_table_node 6 12 10401 0x6f905de7420a22c0

odd_table_node 6 13 10401 0x31968f7606bb37a1

odd_table_node 6 14 10401 0x7f835d0282238ec8

odd_table_node 6 15 10401 0xf181710eb4cc2255

odd_table_node 6 16 10401 0xf729089bed619e37

odd_table_node 6 17 10401 0xf2c31a9c511c7049

odd_table_node 6 18 10401 0xab790fd06a6c80c6

odd_table_node 6 19 10401 0xa9117401c40cd451

odd_table_node 6 20 10401 0xf82c843812c9f11f

odd_table_node 6 21 10401 0x45841301dd1bc3dc

odd_table_node 6 22 10401 0xf926b133c22f0d23

odd_table_node 6 23 10401 0xfdd8df261d690f51

odd_table_node 6 24 10401 0x536d5ded013ee7da

odd_table_node 6 25 10401 0x1f8a0ba0e6691ae0

odd_table_node 6 26 10401 0xc1b641af68b65f77

odd_table_node 6 27 10401 0x5f567a6423ba5cf8

odd_table_node 6 28 10401 0x39b8749b2994b028

odd_table_node 6 29 10401 0xfff81d2f823a315c

odd_table_node 6 30 10401 0xa4a25b59fa066b59

odd_table_node 6 31 10401 0x0aac77dc6a60080c

end NavierStokes.Nonuniqueness.Ball
