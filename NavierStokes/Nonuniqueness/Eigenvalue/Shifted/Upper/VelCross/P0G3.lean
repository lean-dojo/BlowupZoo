/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 0 24 20001 0x6671b8d5efa96bc9

vel_cross_node velKernel 0 25 20001 0xe9bdc382c0ebfd2a

vel_cross_node velKernel 0 26 20001 0x3e87eb790bad8d09

vel_cross_node velKernel 0 27 20001 0x9e4f6f0899e8b748

vel_cross_node velKernel 0 28 20001 0x848719c9b974e186

vel_cross_node velKernel 0 29 20001 0xb206952daaaf1062

vel_cross_node velKernel 0 30 20001 0x4478363871588061

vel_cross_node velKernel 0 31 20001 0x74c04d8f4a2338ee

end NavierStokes.Nonuniqueness.Shifted.Upper
