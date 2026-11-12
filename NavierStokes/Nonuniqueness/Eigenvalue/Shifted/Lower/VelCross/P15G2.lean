/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 16 20001 0x42ef7a1ef00ae406

vel_cross_node velKernel 15 17 20001 0x6498842758e80972

vel_cross_node velKernel 15 18 20001 0x6146f94786b3384b

vel_cross_node velKernel 15 19 20001 0xfb778e63797137da

vel_cross_node velKernel 15 20 20001 0x29f7dc1791a916ec

vel_cross_node velKernel 15 21 20001 0x1d11865daf658cae

vel_cross_node velKernel 15 22 20001 0x52659b18c7e7cd5e

vel_cross_node velKernel 15 23 20001 0xa3678100aa5beea9

end NavierStokes.Nonuniqueness.Shifted.Lower
