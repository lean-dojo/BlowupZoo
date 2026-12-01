/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9

/-!
# The odd table kernel at nodes `0` to `31` of panel `9`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 9 0 10401 0x8ff9f37abb405fed

odd_table_node 9 1 10401 0x2dd3abc808e4e72c

odd_table_node 9 2 10401 0x3b79d3ac0ecc2699

odd_table_node 9 3 10401 0x99bae71f7d3f82a7

odd_table_node 9 4 10401 0x1e731627c3fe26a2

odd_table_node 9 5 10401 0xde2e7e407b5d1b77

odd_table_node 9 6 10401 0x3029e53c3c80da40

odd_table_node 9 7 10401 0x73eccf008ba80d15

odd_table_node 9 8 10401 0x3c1369da8742abef

odd_table_node 9 9 10401 0x6ad1d0b405bf443b

odd_table_node 9 10 10401 0x14346053ba42bc95

odd_table_node 9 11 10401 0x777edfde1b848109

odd_table_node 9 12 10401 0xf309e678f4e8c3ed

odd_table_node 9 13 10401 0xda8a1ebedfaefeea

odd_table_node 9 14 10401 0x96aa3bef1e1a8594

odd_table_node 9 15 10401 0x1b83e251dce4b82d

odd_table_node 9 16 10401 0x3c42393ed057ad6a

odd_table_node 9 17 10401 0x7c43ec87a999db17

odd_table_node 9 18 10401 0x6ce98cd65b9c925a

odd_table_node 9 19 10401 0x534b4a173f982f06

odd_table_node 9 20 10401 0x3d58ebc581f41a27

odd_table_node 9 21 10401 0x8ff6e714e7ca97e3

odd_table_node 9 22 10401 0x7befbbd1b69fc56b

odd_table_node 9 23 10401 0x83cf3f6d32b1c926

odd_table_node 9 24 10401 0xc301b97aadb15d4d

odd_table_node 9 25 10401 0xf31bd9c41b4f8fa3

odd_table_node 9 26 10401 0x953a4be9e7d2c3d1

odd_table_node 9 27 10401 0x48e6ec9bed246afb

odd_table_node 9 28 10401 0x63f9c9a21f567e42

odd_table_node 9 29 10401 0x9e833783e4b06610

odd_table_node 9 30 10401 0x026d0de50d0042ca

odd_table_node 9 31 10401 0x11797cbb7361df88

end NavierStokes.Nonuniqueness.Ball
