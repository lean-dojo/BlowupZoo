/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 8 20001 0xb62bd3d25a086cef

vel_cross_node velKernel 5 9 20001 0x437c980fe1145a25

vel_cross_node velKernel 5 10 20001 0x71e93cb8d588f457

vel_cross_node velKernel 5 11 20001 0x096035f5ae58e06f

vel_cross_node velKernel 5 12 20001 0xafc4b3388a7ea1c8

vel_cross_node velKernel 5 13 20001 0x09e4608cada46c79

vel_cross_node velKernel 5 14 20001 0x9b970f97d323aebe

vel_cross_node velKernel 5 15 20001 0x1f045947ee101afa

end NavierStokes.Nonuniqueness.Shifted.Upper
