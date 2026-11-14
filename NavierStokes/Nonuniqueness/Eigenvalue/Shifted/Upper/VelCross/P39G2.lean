/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 16 20001 0x7f7c77f963c1a597

vel_cross_node velKernel 39 17 20001 0x6adf182b00e475df

vel_cross_node velKernel 39 18 20001 0xd93c7e4419294eff

vel_cross_node velKernel 39 19 20001 0xc27c3a03f892b21a

vel_cross_node velKernel 39 20 20001 0x941b6220f54190da

vel_cross_node velKernel 39 21 20001 0xb3b39c295e8d6d71

vel_cross_node velKernel 39 22 20001 0x90c4b54b1f082efc

vel_cross_node velKernel 39 23 20001 0xa5e1f8264a23a389

end NavierStokes.Nonuniqueness.Shifted.Upper
