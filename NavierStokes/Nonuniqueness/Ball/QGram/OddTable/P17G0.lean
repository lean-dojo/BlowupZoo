/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The odd table kernel at nodes `0` to `31` of panel `17`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 17 0 10401 0x374f5e23fb509594

odd_table_node 17 1 10401 0x5202b5bbbca1e5bc

odd_table_node 17 2 10401 0xf6b9b7c98553fbe9

odd_table_node 17 3 10401 0xbab5783bc0df95d4

odd_table_node 17 4 10401 0xa6ca1c28ffba097e

odd_table_node 17 5 10401 0x3385caa3c6971725

odd_table_node 17 6 10401 0x2655e3d1b5c98e82

odd_table_node 17 7 10401 0x636980cb3f16cb64

odd_table_node 17 8 10401 0x806497e9810d79ca

odd_table_node 17 9 10401 0x16282122604c29db

odd_table_node 17 10 10401 0xd0c0a749dd043da7

odd_table_node 17 11 10401 0xab7416737c32e631

odd_table_node 17 12 10401 0x6d94c7078290c31e

odd_table_node 17 13 10401 0x10cdf35b855de017

odd_table_node 17 14 10401 0xca5156fdfa644f09

odd_table_node 17 15 10401 0xecaf419bb196e783

odd_table_node 17 16 10401 0xb7a5445753c451f3

odd_table_node 17 17 10401 0x1939a3e87afa57cf

odd_table_node 17 18 10401 0xfd0bd1d5fd306b71

odd_table_node 17 19 10401 0x7efc581f5053d348

odd_table_node 17 20 10401 0x737c1a177bd0d8b8

odd_table_node 17 21 10401 0x21b4be2c4081a998

odd_table_node 17 22 10401 0x738a6f4f9469f1e0

odd_table_node 17 23 10401 0x8a6ce63edd628c62

odd_table_node 17 24 10401 0x7306366712f35a14

odd_table_node 17 25 10401 0x43f55e91c6dddb39

odd_table_node 17 26 10401 0x55d82b6e5b62ae86

odd_table_node 17 27 10401 0xa4d6a4a50333fea0

odd_table_node 17 28 10401 0x656f67a714cc3994

odd_table_node 17 29 10401 0x97b0da2f87b441f6

odd_table_node 17 30 10401 0xa93dac4b57deb31d

odd_table_node 17 31 10401 0x953edc3d43070b40

end NavierStokes.Nonuniqueness.Ball
