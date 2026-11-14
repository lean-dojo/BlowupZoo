/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 35 16 20001 0x0e88f920b5112440

vel_cross_node velKernel 35 17 20001 0xde510e6c7d60ba02

vel_cross_node velKernel 35 18 20001 0xf76436c1248cec77

vel_cross_node velKernel 35 19 20001 0x7d30ce1ab5da06b5

vel_cross_node velKernel 35 20 20001 0xb0f97e0e997d1758

vel_cross_node velKernel 35 21 20001 0xd992246b98dcbdf0

vel_cross_node velKernel 35 22 20001 0xa39895bf10ea873b

vel_cross_node velKernel 35 23 20001 0x685e285b920e9b86

end NavierStokes.Nonuniqueness.Shifted.Upper
