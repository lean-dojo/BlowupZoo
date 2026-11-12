/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The odd table kernel at nodes `8` to `15` of panel `14`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 14 8 10401 0x50fe97561646054b

odd_table_node 14 9 10401 0x19cdb1472af36883

odd_table_node 14 10 10401 0x41c5b8f93a5b051b

odd_table_node 14 11 10401 0x4a06e196ebd6aead

odd_table_node 14 12 10401 0x791f36babdc848ef

odd_table_node 14 13 10401 0xd87442c3f2307f7b

odd_table_node 14 14 10401 0x3d1abff1d913c41e

odd_table_node 14 15 10401 0xed4f110f18d0b816

end NavierStokes.Nonuniqueness.Ball
