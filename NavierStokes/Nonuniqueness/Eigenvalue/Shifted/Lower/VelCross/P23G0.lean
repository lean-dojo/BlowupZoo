/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 23 0 20001 0x1db64f26f1e38582

vel_cross_node velKernel 23 1 20001 0x80b9340da942339b

vel_cross_node velKernel 23 2 20001 0x8ab32d142949102e

vel_cross_node velKernel 23 3 20001 0x520f6530525a9d86

vel_cross_node velKernel 23 4 20001 0xc4dbe69e4af68501

vel_cross_node velKernel 23 5 20001 0x22c9c3ea7899045d

vel_cross_node velKernel 23 6 20001 0xce47659cbf237bc5

vel_cross_node velKernel 23 7 20001 0xfbf84f72f47fa90f

end NavierStokes.Nonuniqueness.Shifted.Lower
