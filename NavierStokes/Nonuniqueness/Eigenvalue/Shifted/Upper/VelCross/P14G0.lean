/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 14 0 20001 0x05b9ec1570387473

vel_cross_node velKernel 14 1 20001 0xffc48c445ad7aac4

vel_cross_node velKernel 14 2 20001 0x6da73170880f91ae

vel_cross_node velKernel 14 3 20001 0xba63eb2eb26cceff

vel_cross_node velKernel 14 4 20001 0xaa4d53c35ab792ee

vel_cross_node velKernel 14 5 20001 0xdbe75e1dfd6b3cd7

vel_cross_node velKernel 14 6 20001 0x0183a16ce1cb25c4

vel_cross_node velKernel 14 7 20001 0xd50b3ffc045981cc

end NavierStokes.Nonuniqueness.Shifted.Upper
