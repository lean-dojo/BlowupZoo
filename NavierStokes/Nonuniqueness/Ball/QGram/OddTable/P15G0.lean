/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The odd table kernel at nodes `0` to `31` of panel `15`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 15 0 10401 0x06969a159940fd32

odd_table_node 15 1 10401 0xefedf3d426b7f3de

odd_table_node 15 2 10401 0x553d49f0e2308228

odd_table_node 15 3 10401 0x5beaa70dc64c022a

odd_table_node 15 4 10401 0x591a10fa7ceb51b6

odd_table_node 15 5 10401 0xd27e9af201009d01

odd_table_node 15 6 10401 0x4b381e31fbd81d09

odd_table_node 15 7 10401 0x5f69df4eb837757d

odd_table_node 15 8 10401 0xbabe4846d8f8621c

odd_table_node 15 9 10401 0x6375d3f206c80b29

odd_table_node 15 10 10401 0x06e494694772e586

odd_table_node 15 11 10401 0x95e06c1a72bbdbd1

odd_table_node 15 12 10401 0x51954808d601397b

odd_table_node 15 13 10401 0x3ac201746f13f88a

odd_table_node 15 14 10401 0x35ca81de8e95f296

odd_table_node 15 15 10401 0x25d2e9791f9a5c5f

odd_table_node 15 16 10401 0xcd8862e1c810d629

odd_table_node 15 17 10401 0x754fabf361c7076c

odd_table_node 15 18 10401 0xb5b9015bb5f3e09b

odd_table_node 15 19 10401 0x29f3d62f85d0270a

odd_table_node 15 20 10401 0xd8bdc2a82e7c67a3

odd_table_node 15 21 10401 0xf8f130ff688d5fbd

odd_table_node 15 22 10401 0xc67518d5fa395ede

odd_table_node 15 23 10401 0x6659af6df4738d48

odd_table_node 15 24 10401 0x7a5d81e6968e67e4

odd_table_node 15 25 10401 0x3d65ad80900acf79

odd_table_node 15 26 10401 0xb975e8da124d806c

odd_table_node 15 27 10401 0xcc39050a298d2901

odd_table_node 15 28 10401 0x1cff9b3a29eb5308

odd_table_node 15 29 10401 0x5efd9b3d6dcf9067

odd_table_node 15 30 10401 0xbdf19aaf95f1ee41

odd_table_node 15 31 10401 0xd15b909773964605

end NavierStokes.Nonuniqueness.Ball
