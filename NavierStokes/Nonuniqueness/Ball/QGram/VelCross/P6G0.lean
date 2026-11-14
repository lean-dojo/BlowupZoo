/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 6 0 20001 0x15cd5a88107cbff9

vel_cross_node residualKernel 6 1 20001 0x8b42367218bb047c

vel_cross_node residualKernel 6 2 20001 0xcad65e40cc3edcd2

vel_cross_node residualKernel 6 3 20001 0x799b31492d0200a8

vel_cross_node residualKernel 6 4 20001 0x61acf7c386a53f95

vel_cross_node residualKernel 6 5 20001 0x19a16f1adc805182

vel_cross_node residualKernel 6 6 20001 0x00f44610561b282b

vel_cross_node residualKernel 6 7 20001 0xd2cca3632f6e6021

end NavierStokes.Nonuniqueness.Ball
