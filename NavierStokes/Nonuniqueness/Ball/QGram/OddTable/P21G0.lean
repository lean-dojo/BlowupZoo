/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The odd table kernel at nodes `0` to `31` of panel `21`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 21 0 10401 0xcc799cf30355b600

odd_table_node 21 1 10401 0x42019a01c6238782

odd_table_node 21 2 10401 0x1f5a02d8bc427f3c

odd_table_node 21 3 10401 0xd0436679170567ed

odd_table_node 21 4 10401 0x7c61841c44d6d9cf

odd_table_node 21 5 10401 0x6cd4aac92f6fd1d4

odd_table_node 21 6 10401 0x6ab511cdbec1fd7a

odd_table_node 21 7 10401 0x3e56466b2e26d37b

odd_table_node 21 8 10401 0x5e652abe3f90e721

odd_table_node 21 9 10401 0xb444eccf52328f93

odd_table_node 21 10 10401 0xe79264b4ef86c679

odd_table_node 21 11 10401 0xfed018524841200b

odd_table_node 21 12 10401 0x4632d6c1e712bcbc

odd_table_node 21 13 10401 0x4922cfa334c36171

odd_table_node 21 14 10401 0xd0def9bd81b1e91f

odd_table_node 21 15 10401 0xfff444efd7956435

odd_table_node 21 16 10401 0x1b3f72465e5cbfcc

odd_table_node 21 17 10401 0x83ac56af592cd135

odd_table_node 21 18 10401 0x4ca604e5b8d289ab

odd_table_node 21 19 10401 0x305963ea80da3977

odd_table_node 21 20 10401 0x4718c418e9116d86

odd_table_node 21 21 10401 0x39a7335b96b69eae

odd_table_node 21 22 10401 0xaa783ed23c6a4003

odd_table_node 21 23 10401 0x43024ebdf4fdb513

odd_table_node 21 24 10401 0xc7c339441fc696c8

odd_table_node 21 25 10401 0x2062355c476b6357

odd_table_node 21 26 10401 0xad3a147e16ea912f

odd_table_node 21 27 10401 0x2395f1dadab8066b

odd_table_node 21 28 10401 0xfd1c3cb291e04e85

odd_table_node 21 29 10401 0x6ee13851d7f2144f

odd_table_node 21 30 10401 0xcdee08d585f6ab72

odd_table_node 21 31 10401 0x536ac507ecb3ec1a

end NavierStokes.Nonuniqueness.Ball
