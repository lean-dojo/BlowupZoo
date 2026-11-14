/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 16 20001 0xac117d7dc9718fdb

vel_cross_node velKernel 7 17 20001 0xa6468d2df39c3e74

vel_cross_node velKernel 7 18 20001 0x202418bb03c6304c

vel_cross_node velKernel 7 19 20001 0xb4cac3e9facb2067

vel_cross_node velKernel 7 20 20001 0xeb341f3781e8fc83

vel_cross_node velKernel 7 21 20001 0xe9e8df05fd8d3cd0

vel_cross_node velKernel 7 22 20001 0x53b8cb94485afcbc

vel_cross_node velKernel 7 23 20001 0x97fe10099ac57f81

end NavierStokes.Nonuniqueness.Shifted.Upper
