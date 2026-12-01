/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 28 0 20001 0x73f0e5ac66a7ea01

vel_cross_node residualKernel 28 1 20001 0xcf0435d90aad8dc1

vel_cross_node residualKernel 28 2 20001 0x55f83dc5a830f74a

vel_cross_node residualKernel 28 3 20001 0x373c08a81cc8173b

vel_cross_node residualKernel 28 4 20001 0xf10d1d50da7c0267

vel_cross_node residualKernel 28 5 20001 0xca6dd639e0deee07

vel_cross_node residualKernel 28 6 20001 0x097de5c6ca1115ee

vel_cross_node residualKernel 28 7 20001 0x4c245123d988e425

vel_cross_node residualKernel 28 8 20001 0x21498be5fe07f8f2

vel_cross_node residualKernel 28 9 20001 0x620ba9474121f213

vel_cross_node residualKernel 28 10 20001 0x0ef91d8d33b6859f

vel_cross_node residualKernel 28 11 20001 0x867267b78ae72df9

vel_cross_node residualKernel 28 12 20001 0xca4adb1165e6c975

vel_cross_node residualKernel 28 13 20001 0xfc0872c9313bb269

vel_cross_node residualKernel 28 14 20001 0xd171d3fd6e06d6d2

vel_cross_node residualKernel 28 15 20001 0x6150f54ec069fa3a

end NavierStokes.Nonuniqueness.Ball
