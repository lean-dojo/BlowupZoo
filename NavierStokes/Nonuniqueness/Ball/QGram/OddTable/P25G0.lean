/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The odd table kernel at nodes `0` to `31` of panel `25`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 25 0 10401 0x85ef65bad785020c

odd_table_node 25 1 10401 0x567a0d8d6ce581b2

odd_table_node 25 2 10401 0x0fa92a1da4c0a633

odd_table_node 25 3 10401 0x9314307e8bb1542b

odd_table_node 25 4 10401 0x67c02b1562c81c4c

odd_table_node 25 5 10401 0x05aa87b3d731a9f7

odd_table_node 25 6 10401 0x391e6bca0fb1d47a

odd_table_node 25 7 10401 0x16fe7653b3cfa1f2

odd_table_node 25 8 10401 0x94d8ca1b308a114d

odd_table_node 25 9 10401 0xec8d34b484e732bc

odd_table_node 25 10 10401 0xb8a8dcdb94f20ca1

odd_table_node 25 11 10401 0x7d5291f10de784a1

odd_table_node 25 12 10401 0x4b1190c3693e113a

odd_table_node 25 13 10401 0xe7e1d4c4815ae382

odd_table_node 25 14 10401 0xdb6c3ba2feef0e1b

odd_table_node 25 15 10401 0x04bb82e95937b5d4

odd_table_node 25 16 10401 0x79c0b35c4c1c8750

odd_table_node 25 17 10401 0xeff5399a9532688c

odd_table_node 25 18 10401 0xc14fce89a60b5e05

odd_table_node 25 19 10401 0x8a845ba2f207d4ef

odd_table_node 25 20 10401 0x7a1a41e0ea2aa35a

odd_table_node 25 21 10401 0x4abbedf799cc9247

odd_table_node 25 22 10401 0x5f053765bc4a528a

odd_table_node 25 23 10401 0xea0a18222ac7ca60

odd_table_node 25 24 10401 0x2ed935233a2aa60c

odd_table_node 25 25 10401 0xda70824ac5f4ccf3

odd_table_node 25 26 10401 0x940ced49f4b89e11

odd_table_node 25 27 10401 0x03409f03c426f6c6

odd_table_node 25 28 10401 0x18042abf180de558

odd_table_node 25 29 10401 0x37ebdc5deb152943

odd_table_node 25 30 10401 0x9ce7c39b53c61870

odd_table_node 25 31 10401 0x5997e595469f2e2c

end NavierStokes.Nonuniqueness.Ball
