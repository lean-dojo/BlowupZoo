/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 35 8 20001 0x71b3b769407b4fb8

vel_cross_node residualKernel 35 9 20001 0x0ac676b116b14d90

vel_cross_node residualKernel 35 10 20001 0xa4132f5c364c1eb8

vel_cross_node residualKernel 35 11 20001 0x6e0c35e6e80e7f68

vel_cross_node residualKernel 35 12 20001 0xd44e6ebc47d43e7d

vel_cross_node residualKernel 35 13 20001 0xb07a324af28d5fef

vel_cross_node residualKernel 35 14 20001 0x41ce65ff2b445e3c

vel_cross_node residualKernel 35 15 20001 0x62f33656c91f98f7

end NavierStokes.Nonuniqueness.Ball
