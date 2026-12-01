/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `31`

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

vel_cross_node residualKernel 31 8 20001 0x14d68f5039a21aab

vel_cross_node residualKernel 31 9 20001 0x228fec9abf50214d

vel_cross_node residualKernel 31 10 20001 0x863c818659268c92

vel_cross_node residualKernel 31 11 20001 0x2ead5741d26635fc

vel_cross_node residualKernel 31 12 20001 0x61f1a99c18ea200d

vel_cross_node residualKernel 31 13 20001 0x3690fbb92747fd05

vel_cross_node residualKernel 31 14 20001 0x41658cae52ec5dbf

vel_cross_node residualKernel 31 15 20001 0xc4a4f10d0688d9fb

end NavierStokes.Nonuniqueness.Ball
