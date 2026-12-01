/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The odd table kernel at nodes `0` to `31` of panel `29`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 29 0 10401 0x53a985901d4d1851

odd_table_node 29 1 10401 0x0e91242bff68dfd2

odd_table_node 29 2 10401 0x7708819315062dd9

odd_table_node 29 3 10401 0x27bace1aa500c374

odd_table_node 29 4 10401 0x3915515eb0c087a1

odd_table_node 29 5 10401 0x1e9f494ed881b5e2

odd_table_node 29 6 10401 0x64b4aed5d9b5d2c6

odd_table_node 29 7 10401 0x7852e4e532d67d7e

odd_table_node 29 8 10401 0x83b9be4ee0c6e20a

odd_table_node 29 9 10401 0xea3b50befd55cc2d

odd_table_node 29 10 10401 0x33df555a1ed60618

odd_table_node 29 11 10401 0xd69dbf137e354f0b

odd_table_node 29 12 10401 0x76d51d6be3e5d64b

odd_table_node 29 13 10401 0xe3c44398da73975f

odd_table_node 29 14 10401 0x219a60b6e8ce929d

odd_table_node 29 15 10401 0x2cda88c884ea654f

odd_table_node 29 16 10401 0xaa403fcd9b737e09

odd_table_node 29 17 10401 0x228f79522e8aa4f6

odd_table_node 29 18 10401 0x88b4ba20b453fba6

odd_table_node 29 19 10401 0x5186c58d0a22e3d9

odd_table_node 29 20 10401 0xe1b1ab3dd535240e

odd_table_node 29 21 10401 0x412c70bd33ed6b46

odd_table_node 29 22 10401 0x73ae9c920555cc75

odd_table_node 29 23 10401 0xe565757250305037

odd_table_node 29 24 10401 0xba19748a6857e82b

odd_table_node 29 25 10401 0x6f26af497d8a4391

odd_table_node 29 26 10401 0x5f11870413b4bd3b

odd_table_node 29 27 10401 0xc9064861703fbbfe

odd_table_node 29 28 10401 0x34f36fd2116de791

odd_table_node 29 29 10401 0x4f14b9f2f34c9c3d

odd_table_node 29 30 10401 0x3286947e90db67f1

odd_table_node 29 31 10401 0x190ee3b2068529e3

end NavierStokes.Nonuniqueness.Ball
