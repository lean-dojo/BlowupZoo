/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 8 20001 0x3b3e76af4fb750f0

vel_cross_node velKernel 13 9 20001 0xee401df017df45e1

vel_cross_node velKernel 13 10 20001 0xcc60aa82696716b9

vel_cross_node velKernel 13 11 20001 0x805db220d12c2518

vel_cross_node velKernel 13 12 20001 0xcb8de9d3731f0167

vel_cross_node velKernel 13 13 20001 0xc42de02619e7ac3d

vel_cross_node velKernel 13 14 20001 0x30b8667e787e2e6a

vel_cross_node velKernel 13 15 20001 0x2dad473b5191aeed

end NavierStokes.Nonuniqueness.Shifted.Lower
