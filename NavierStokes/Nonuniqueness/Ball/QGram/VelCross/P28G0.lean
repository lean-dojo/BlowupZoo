/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `28`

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

end NavierStokes.Nonuniqueness.Ball
