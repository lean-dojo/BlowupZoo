/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5

/-!
# The odd table kernel at nodes `0` to `31` of panel `5`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 5 0 10401 0x5534a1ce5ce9f4b5

odd_table_node 5 1 10401 0x1be6fec983782d39

odd_table_node 5 2 10401 0x76ec11d047bef165

odd_table_node 5 3 10401 0x2aa8a3e0c060f2ad

odd_table_node 5 4 10401 0x79de025825b26689

odd_table_node 5 5 10401 0x416ee2f22d0ba4ec

odd_table_node 5 6 10401 0xbbdc3a963684f325

odd_table_node 5 7 10401 0xf056427eb78a6949

odd_table_node 5 8 10401 0x29f8471a8bcf8c75

odd_table_node 5 9 10401 0x61c8237b03094c12

odd_table_node 5 10 10401 0xef8de37a778ca77b

odd_table_node 5 11 10401 0xaa3afc636a9c6c3f

odd_table_node 5 12 10401 0x4b817fae4f19f1ca

odd_table_node 5 13 10401 0xd16cdbc149d697d7

odd_table_node 5 14 10401 0x9d49c8a21b8eccb7

odd_table_node 5 15 10401 0xc9195cd4891a90e7

odd_table_node 5 16 10401 0x8d68adda44b11969

odd_table_node 5 17 10401 0x6648d605539b68ee

odd_table_node 5 18 10401 0xad078d6846338680

odd_table_node 5 19 10401 0x2a310bae95674502

odd_table_node 5 20 10401 0xd3b20b76ea46ae0c

odd_table_node 5 21 10401 0xbcf1b953613a4aad

odd_table_node 5 22 10401 0xd8e749c75bde4456

odd_table_node 5 23 10401 0xb378822ef0f13d51

odd_table_node 5 24 10401 0xeb22b2e13c36e329

odd_table_node 5 25 10401 0x3c04042228dedab5

odd_table_node 5 26 10401 0x2bfafe53127723cc

odd_table_node 5 27 10401 0x396e7960cadb6bd5

odd_table_node 5 28 10401 0x0177b99f1383e932

odd_table_node 5 29 10401 0x95f41e9e0f1d527d

odd_table_node 5 30 10401 0xc32ea9a9a55c224c

odd_table_node 5 31 10401 0x0fe05e79cb2b72dc

end NavierStokes.Nonuniqueness.Ball
