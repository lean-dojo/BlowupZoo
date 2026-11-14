/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 26 0 20001 0xf970985ec5624d01

vel_cross_node residualKernel 26 1 20001 0xde5bba3605f25db0

vel_cross_node residualKernel 26 2 20001 0xb4f7432752f74f9f

vel_cross_node residualKernel 26 3 20001 0x38e4028df2dbf710

vel_cross_node residualKernel 26 4 20001 0x85217cad538b860d

vel_cross_node residualKernel 26 5 20001 0x6e3412569dfb0cd5

vel_cross_node residualKernel 26 6 20001 0xbcfee8271036c163

vel_cross_node residualKernel 26 7 20001 0x0b48e068dba89c84

end NavierStokes.Nonuniqueness.Ball
