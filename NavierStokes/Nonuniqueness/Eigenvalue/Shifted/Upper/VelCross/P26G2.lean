/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 16 20001 0xf17a0f6cf1db8b43

vel_cross_node velKernel 26 17 20001 0xdb9cf53140d9d1a3

vel_cross_node velKernel 26 18 20001 0x5edfc40fd3ac81fa

vel_cross_node velKernel 26 19 20001 0x7129d6b71e1534df

vel_cross_node velKernel 26 20 20001 0x234feff072bf7448

vel_cross_node velKernel 26 21 20001 0x4feea0db037f0f96

vel_cross_node velKernel 26 22 20001 0x711c4fe0f2235c75

vel_cross_node velKernel 26 23 20001 0xc4005a4ee23448ff

end NavierStokes.Nonuniqueness.Shifted.Upper
