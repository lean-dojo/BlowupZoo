/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The odd table kernel at nodes `0` to `31` of panel `4`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 4 0 10401 0xd02bd6561151f2f3

odd_table_node 4 1 10401 0x2cd1ec659c53bf54

odd_table_node 4 2 10401 0xa3709d1017ae32fb

odd_table_node 4 3 10401 0x69061b60036b0d4c

odd_table_node 4 4 10401 0xe090ee15fb5569ca

odd_table_node 4 5 10401 0x83bf5f5178a40d2a

odd_table_node 4 6 10401 0xc324879c88498bfb

odd_table_node 4 7 10401 0x66701f43b0088fef

odd_table_node 4 8 10401 0x0b8fcd6b37e96a9d

odd_table_node 4 9 10401 0x55c1ee563fa7ea39

odd_table_node 4 10 10401 0xc44228763683a9d7

odd_table_node 4 11 10401 0x6949450328515a69

odd_table_node 4 12 10401 0x640f485c8a50eb7f

odd_table_node 4 13 10401 0x4cb54d4c1af64baa

odd_table_node 4 14 10401 0x6d4887b088df68a3

odd_table_node 4 15 10401 0xdbf5cb20ea162095

odd_table_node 4 16 10401 0xa6cf4a6c338ea01f

odd_table_node 4 17 10401 0x6082c3ed64813ea7

odd_table_node 4 18 10401 0x50b3914ecf7b8f0c

odd_table_node 4 19 10401 0x2348fb1071de5c0f

odd_table_node 4 20 10401 0xc97e1368ca2b9d79

odd_table_node 4 21 10401 0x90f50c443e93ae22

odd_table_node 4 22 10401 0xeb3d56ef58af6511

odd_table_node 4 23 10401 0xdd5c5b12b73edbe7

odd_table_node 4 24 10401 0xc0a914ae4941d9de

odd_table_node 4 25 10401 0xf9f2b4d3b8029ef7

odd_table_node 4 26 10401 0xc1c7db0d6bd1cdde

odd_table_node 4 27 10401 0xfefbe27d82b3d37b

odd_table_node 4 28 10401 0x83f64acc9af34a53

odd_table_node 4 29 10401 0xf0592313118eb946

odd_table_node 4 30 10401 0x7946dab13f37fb6b

odd_table_node 4 31 10401 0xcfbffac040249ba6

end NavierStokes.Nonuniqueness.Ball
