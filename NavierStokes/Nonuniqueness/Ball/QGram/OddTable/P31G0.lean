/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The odd table kernel at nodes `0` to `31` of panel `31`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 31 0 10401 0x7a92ca26ee489b43

odd_table_node 31 1 10401 0x6cf172eff4dda315

odd_table_node 31 2 10401 0xea41e10587cfdb74

odd_table_node 31 3 10401 0xc05b313963f972e5

odd_table_node 31 4 10401 0x3eab5fad9985ce7e

odd_table_node 31 5 10401 0x8448166356cf8e52

odd_table_node 31 6 10401 0x87004b5f464aed65

odd_table_node 31 7 10401 0x8e6f4d243ec55e74

odd_table_node 31 8 10401 0xc4959ecbfe753e02

odd_table_node 31 9 10401 0xe590d08b35a68623

odd_table_node 31 10 10401 0x0adf8f1b9a4e897c

odd_table_node 31 11 10401 0x976320d529bd6fa0

odd_table_node 31 12 10401 0xe811960ca916a1e0

odd_table_node 31 13 10401 0xb2dc5a558bf2464c

odd_table_node 31 14 10401 0xdd1dc6b98293888b

odd_table_node 31 15 10401 0x76bbf1dc803706c3

odd_table_node 31 16 10401 0xfefe51d588429014

odd_table_node 31 17 10401 0x94cee8929fd8033d

odd_table_node 31 18 10401 0xf5629154c516f64c

odd_table_node 31 19 10401 0x55c59f76821e4b8d

odd_table_node 31 20 10401 0x27c9bb20441c4105

odd_table_node 31 21 10401 0x816814d9620f13e5

odd_table_node 31 22 10401 0xa4a21d3c72730307

odd_table_node 31 23 10401 0xd4678edaa26b90c1

odd_table_node 31 24 10401 0x55a744c1018156fa

odd_table_node 31 25 10401 0x200390147566422a

odd_table_node 31 26 10401 0x101a1f487353fb54

odd_table_node 31 27 10401 0x9c3d1d87a86f062f

odd_table_node 31 28 10401 0x8112d792d6c2b2fc

odd_table_node 31 29 10401 0xb0eb14c0a1daad1f

odd_table_node 31 30 10401 0x79d4a18ceb1ebf76

odd_table_node 31 31 10401 0x64ab4c3142e64d4d

end NavierStokes.Nonuniqueness.Ball
