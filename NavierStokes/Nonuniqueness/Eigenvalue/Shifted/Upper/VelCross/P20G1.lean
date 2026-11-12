/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 8 20001 0x8465927937146d51

vel_cross_node velKernel 20 9 20001 0x98e2246db5e935cf

vel_cross_node velKernel 20 10 20001 0x81827b79cc5ce48f

vel_cross_node velKernel 20 11 20001 0xd298f964d541823f

vel_cross_node velKernel 20 12 20001 0x8702ccd3d5fb3c42

vel_cross_node velKernel 20 13 20001 0x6078c3b882c09fff

vel_cross_node velKernel 20 14 20001 0xf2f04e14adf70fb3

vel_cross_node velKernel 20 15 20001 0x320aad1965c02d9f

end NavierStokes.Nonuniqueness.Shifted.Upper
