/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 11 24 20001 0x303f59d81ce19bb1

vel_cross_node velKernel 11 25 20001 0x4242f4fb01793776

vel_cross_node velKernel 11 26 20001 0x9b2e3eac72842d44

vel_cross_node velKernel 11 27 20001 0x65102bda17f09ce6

vel_cross_node velKernel 11 28 20001 0x894c1b5908dc923e

vel_cross_node velKernel 11 29 20001 0x488c275f69c60e2b

vel_cross_node velKernel 11 30 20001 0x064dae194691bd79

vel_cross_node velKernel 11 31 20001 0x5bbee4d42770cf1b

end NavierStokes.Nonuniqueness.Shifted.Upper
