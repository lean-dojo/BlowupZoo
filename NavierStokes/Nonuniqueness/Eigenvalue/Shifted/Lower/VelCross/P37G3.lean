/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 24 20001 0xf0ce9857748cd4f1

vel_cross_node velKernel 37 25 20001 0xba797c8f4ae44d31

vel_cross_node velKernel 37 26 20001 0x52ad6ca72e259887

vel_cross_node velKernel 37 27 20001 0x6a925fb360386fbd

vel_cross_node velKernel 37 28 20001 0x9dba76d0f0ff5b4c

vel_cross_node velKernel 37 29 20001 0x5c403d81e843c9cb

vel_cross_node velKernel 37 30 20001 0x0796d3c874cb438f

vel_cross_node velKernel 37 31 20001 0xc4360e10bed8b838

end NavierStokes.Nonuniqueness.Shifted.Lower
