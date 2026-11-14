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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 16 20001 0xb50dfdbb23495fc4

vel_cross_node velKernel 37 17 20001 0xd65452232f6aaced

vel_cross_node velKernel 37 18 20001 0xd89899e3a03045bd

vel_cross_node velKernel 37 19 20001 0x7feb0ab9dad48788

vel_cross_node velKernel 37 20 20001 0xe69e3d7739f027c5

vel_cross_node velKernel 37 21 20001 0xf592fa27755b5c9a

vel_cross_node velKernel 37 22 20001 0x6fc9bcd70f3c5a85

vel_cross_node velKernel 37 23 20001 0xca8df3ab3fcb3355

end NavierStokes.Nonuniqueness.Shifted.Lower
