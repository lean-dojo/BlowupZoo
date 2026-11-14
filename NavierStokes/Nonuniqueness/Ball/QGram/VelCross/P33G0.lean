/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 33 0 20001 0x66920a4b363216aa

vel_cross_node residualKernel 33 1 20001 0x6ee739c20c027132

vel_cross_node residualKernel 33 2 20001 0x97b65db316b1739d

vel_cross_node residualKernel 33 3 20001 0x3cf480ce4f537f5d

vel_cross_node residualKernel 33 4 20001 0x342286a09adb7c93

vel_cross_node residualKernel 33 5 20001 0xc576825be0514b12

vel_cross_node residualKernel 33 6 20001 0x982bde72f335f45a

vel_cross_node residualKernel 33 7 20001 0x09b66a21e3e59fae

end NavierStokes.Nonuniqueness.Ball
