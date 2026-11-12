/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The odd table kernel at nodes `8` to `15` of panel `23`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 23 8 10401 0x55ba921ee24abc58

odd_table_node 23 9 10401 0xf2433b8aaf7b3eed

odd_table_node 23 10 10401 0x79814d67ca415fb2

odd_table_node 23 11 10401 0x8a4b6205f3293d1e

odd_table_node 23 12 10401 0x3e538766e727f1fc

odd_table_node 23 13 10401 0x9e51796b0d4c492e

odd_table_node 23 14 10401 0xdef20d7c1959880e

odd_table_node 23 15 10401 0x224da37712c7a590

end NavierStokes.Nonuniqueness.Ball
