/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 16 20001 0xa083e0af8a6887db

vel_cross_node velKernel 38 17 20001 0xfce2887ede800699

vel_cross_node velKernel 38 18 20001 0x3be1201a8706554c

vel_cross_node velKernel 38 19 20001 0x29879901b89b965f

vel_cross_node velKernel 38 20 20001 0x35c058150fe2d173

vel_cross_node velKernel 38 21 20001 0x448eda28fc50db59

vel_cross_node velKernel 38 22 20001 0x73d0d3d17e87ebff

vel_cross_node velKernel 38 23 20001 0x2ecf6c295929e195

end NavierStokes.Nonuniqueness.Shifted.Lower
