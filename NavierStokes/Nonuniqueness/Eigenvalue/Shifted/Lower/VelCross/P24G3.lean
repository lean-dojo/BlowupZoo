/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 24 24 20001 0x118adad3b28a07e3

vel_cross_node velKernel 24 25 20001 0x711372fcdc7450bf

vel_cross_node velKernel 24 26 20001 0x798a8fdc4d951383

vel_cross_node velKernel 24 27 20001 0x1beac6c25f7a7684

vel_cross_node velKernel 24 28 20001 0xb9e6008fe7d2b73c

vel_cross_node velKernel 24 29 20001 0x84a30e317602a31c

vel_cross_node velKernel 24 30 20001 0xd0905542043c31a9

vel_cross_node velKernel 24 31 20001 0xd91a2f9dcc2ca7c0

end NavierStokes.Nonuniqueness.Shifted.Lower
