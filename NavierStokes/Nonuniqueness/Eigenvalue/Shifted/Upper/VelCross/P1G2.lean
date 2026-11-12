/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 1 16 20001 0x00eecf4e87da0825

vel_cross_node velKernel 1 17 20001 0xf6ebee06fa588c6b

vel_cross_node velKernel 1 18 20001 0x863dfacd8a1d3d9f

vel_cross_node velKernel 1 19 20001 0x0830e2e154485407

vel_cross_node velKernel 1 20 20001 0x896a878f1fc3afcc

vel_cross_node velKernel 1 21 20001 0x1e9d12254e5fc03f

vel_cross_node velKernel 1 22 20001 0xa13826188d95c633

vel_cross_node velKernel 1 23 20001 0x34ccf50dcaa9d039

end NavierStokes.Nonuniqueness.Shifted.Upper
