/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The odd table kernel at nodes `0` to `31` of panel `14`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 14 0 10401 0xa80a7aebe9a39fc4

odd_table_node 14 1 10401 0xb1fdaf7f6232caaa

odd_table_node 14 2 10401 0x8b44432fa51f2903

odd_table_node 14 3 10401 0xf104e5af1b6914ea

odd_table_node 14 4 10401 0xb9ff24c3153fe300

odd_table_node 14 5 10401 0xb722baf5310daf48

odd_table_node 14 6 10401 0x0e5a052a06378a50

odd_table_node 14 7 10401 0xa15f32fa9c5989df

odd_table_node 14 8 10401 0x50fe97561646054b

odd_table_node 14 9 10401 0x19cdb1472af36883

odd_table_node 14 10 10401 0x41c5b8f93a5b051b

odd_table_node 14 11 10401 0x4a06e196ebd6aead

odd_table_node 14 12 10401 0x791f36babdc848ef

odd_table_node 14 13 10401 0xd87442c3f2307f7b

odd_table_node 14 14 10401 0x3d1abff1d913c41e

odd_table_node 14 15 10401 0xed4f110f18d0b816

odd_table_node 14 16 10401 0x7a3dca215b7b7da3

odd_table_node 14 17 10401 0xcf6e9fae9faa0fa1

odd_table_node 14 18 10401 0xcb97c8be8240e096

odd_table_node 14 19 10401 0xc18cbb69dd35ea69

odd_table_node 14 20 10401 0xcdcc012b059f355a

odd_table_node 14 21 10401 0x28636d70750f7d67

odd_table_node 14 22 10401 0xfe54c7ff2ef34970

odd_table_node 14 23 10401 0xda33087b3094285e

odd_table_node 14 24 10401 0x86741f1b369b38c8

odd_table_node 14 25 10401 0x8b88f0b568fae58f

odd_table_node 14 26 10401 0x0f95f1b32caaa9b1

odd_table_node 14 27 10401 0x3db846efe6ef167d

odd_table_node 14 28 10401 0x0cdbfbbbe12653c4

odd_table_node 14 29 10401 0x77af3b8c93f7f12a

odd_table_node 14 30 10401 0xe2383d046191c1b3

odd_table_node 14 31 10401 0x263ea81eff553c8d

end NavierStokes.Nonuniqueness.Ball
