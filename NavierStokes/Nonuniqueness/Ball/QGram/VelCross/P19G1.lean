/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 19 16 20001 0x8b92989914264f24

vel_cross_node residualKernel 19 17 20001 0x66e166bc10d02b1d

vel_cross_node residualKernel 19 18 20001 0xdadeaa3e5757ff58

vel_cross_node residualKernel 19 19 20001 0x435abbab361b3c66

vel_cross_node residualKernel 19 20 20001 0xae4a64ebda3462b4

vel_cross_node residualKernel 19 21 20001 0x1a2b4be580764f90

vel_cross_node residualKernel 19 22 20001 0xd23716749f964e5b

vel_cross_node residualKernel 19 23 20001 0xbed11d55cf96fcd5

vel_cross_node residualKernel 19 24 20001 0x6a0e2fd1bce968e3

vel_cross_node residualKernel 19 25 20001 0xd1e32b228ef8757d

vel_cross_node residualKernel 19 26 20001 0xa3482a21de76d463

vel_cross_node residualKernel 19 27 20001 0x1c41f21219ee14cb

vel_cross_node residualKernel 19 28 20001 0xdf9e6ace6df5a8e0

vel_cross_node residualKernel 19 29 20001 0x2b2804e6be3ae8ed

vel_cross_node residualKernel 19 30 20001 0xccaa9965f86e1896

vel_cross_node residualKernel 19 31 20001 0x55b8915e4c75bbb9

end NavierStokes.Nonuniqueness.Ball
