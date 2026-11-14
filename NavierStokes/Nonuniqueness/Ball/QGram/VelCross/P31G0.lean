/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 31 0 20001 0xa76fa1bd27d0bc43

vel_cross_node residualKernel 31 1 20001 0x05a145741f54d5c6

vel_cross_node residualKernel 31 2 20001 0x8457e7afa8677e1d

vel_cross_node residualKernel 31 3 20001 0x92f4a0124a824c08

vel_cross_node residualKernel 31 4 20001 0x49ba53ce1a6d98c5

vel_cross_node residualKernel 31 5 20001 0xd2eca6fcd1fb771c

vel_cross_node residualKernel 31 6 20001 0x76f5add5682df035

vel_cross_node residualKernel 31 7 20001 0xe73335f05ca793ba

end NavierStokes.Nonuniqueness.Ball
