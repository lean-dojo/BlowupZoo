/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The odd table kernel at nodes `0` to `31` of panel `0`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 0 0 10401 0xc019ecacbbeba37d

odd_table_node 0 1 10401 0x982def59e01798d4

odd_table_node 0 2 10401 0x3c9ef66b3314d3d9

odd_table_node 0 3 10401 0x76b8b54c55c214a8

odd_table_node 0 4 10401 0x3adc4b8addc81e8a

odd_table_node 0 5 10401 0xa217b4e7725bb323

odd_table_node 0 6 10401 0xb157c99d3e234c0b

odd_table_node 0 7 10401 0x1b871ac6bff2537e

odd_table_node 0 8 10401 0x281d89ad3337576c

odd_table_node 0 9 10401 0x862dea9d94a8f399

odd_table_node 0 10 10401 0xade42a43103f7bdc

odd_table_node 0 11 10401 0xb7449cca2344c268

odd_table_node 0 12 10401 0x0ee9c2529e44f1be

odd_table_node 0 13 10401 0x2d57c8d8efe60212

odd_table_node 0 14 10401 0x19599f833dcf793d

odd_table_node 0 15 10401 0x41480319d1d6ae8c

odd_table_node 0 16 10401 0x8ef8d8034038964d

odd_table_node 0 17 10401 0xed7de7ed1bc7c885

odd_table_node 0 18 10401 0x7fe035afc8a0b081

odd_table_node 0 19 10401 0x54393aaf368722b8

odd_table_node 0 20 10401 0x081986edbfbfef41

odd_table_node 0 21 10401 0xf89ba77aa06fa940

odd_table_node 0 22 10401 0xe87fff540d0e3e07

odd_table_node 0 23 10401 0x838a8657be5f1a54

odd_table_node 0 24 10401 0xc7c1af67167481f2

odd_table_node 0 25 10401 0x419ba8c7a30cd0f5

odd_table_node 0 26 10401 0xac3152c5229c34f3

odd_table_node 0 27 10401 0x2d89531370886c0e

odd_table_node 0 28 10401 0x31fe504ee22a6171

odd_table_node 0 29 10401 0x8c61eb1eb15dc860

odd_table_node 0 30 10401 0x391472fbb90308e4

odd_table_node 0 31 10401 0x89ef6b6fa0c35a2e

end NavierStokes.Nonuniqueness.Ball
