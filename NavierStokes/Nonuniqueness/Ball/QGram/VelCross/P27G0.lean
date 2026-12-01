/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 27 0 20001 0xc56031d0fd3a1342

vel_cross_node residualKernel 27 1 20001 0x6d3f0455b8b16fb3

vel_cross_node residualKernel 27 2 20001 0x57d36be46d01d910

vel_cross_node residualKernel 27 3 20001 0x42098faea692e332

vel_cross_node residualKernel 27 4 20001 0x7e48b8c92a24c9b2

vel_cross_node residualKernel 27 5 20001 0x082caef4df8e2827

vel_cross_node residualKernel 27 6 20001 0xcce6a39c74d9bce8

vel_cross_node residualKernel 27 7 20001 0xd9f1886633125ad6

vel_cross_node residualKernel 27 8 20001 0x48f65822665e87c3

vel_cross_node residualKernel 27 9 20001 0x042de2606531058e

vel_cross_node residualKernel 27 10 20001 0xdbbaabcaceadfe1f

vel_cross_node residualKernel 27 11 20001 0x4ce9ddb8c6ee261d

vel_cross_node residualKernel 27 12 20001 0x8bdeb4a0199c6297

vel_cross_node residualKernel 27 13 20001 0xd4369f3dd54a001c

vel_cross_node residualKernel 27 14 20001 0xdacc4194baee998f

vel_cross_node residualKernel 27 15 20001 0x16857e032d5d0ee0

end NavierStokes.Nonuniqueness.Ball
