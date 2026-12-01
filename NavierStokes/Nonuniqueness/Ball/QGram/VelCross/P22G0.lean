/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 22 0 20001 0xc3b28fe2eeed2588

vel_cross_node residualKernel 22 1 20001 0xf9fb157de175af7e

vel_cross_node residualKernel 22 2 20001 0x71d49f792002d474

vel_cross_node residualKernel 22 3 20001 0x739024f20f9194a0

vel_cross_node residualKernel 22 4 20001 0x37920af06441eb41

vel_cross_node residualKernel 22 5 20001 0x5198fdf41b723786

vel_cross_node residualKernel 22 6 20001 0x73508f4620d8fd33

vel_cross_node residualKernel 22 7 20001 0xa7e9e8a70bf7b0e4

vel_cross_node residualKernel 22 8 20001 0x8cb10931cac306b6

vel_cross_node residualKernel 22 9 20001 0xa0c9da89ada10db4

vel_cross_node residualKernel 22 10 20001 0x6065aee04bf64e25

vel_cross_node residualKernel 22 11 20001 0xac828c41219a5557

vel_cross_node residualKernel 22 12 20001 0xd4f63f89d37f10e6

vel_cross_node residualKernel 22 13 20001 0x4d4eefcb9d40da0a

vel_cross_node residualKernel 22 14 20001 0x8ba17e3b1e37138a

vel_cross_node residualKernel 22 15 20001 0xd056525a42d61d95

end NavierStokes.Nonuniqueness.Ball
