/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 0 20001 0x691df6049dbe7bd0

vel_cross_node velKernel 34 1 20001 0x80df732111e53ea6

vel_cross_node velKernel 34 2 20001 0x36bc79efdc20c4e2

vel_cross_node velKernel 34 3 20001 0xa23e0e73376e096f

vel_cross_node velKernel 34 4 20001 0x52a1b840bf6f3e1d

vel_cross_node velKernel 34 5 20001 0xe4a1df0ce805a0db

vel_cross_node velKernel 34 6 20001 0xb9919459b53ae581

vel_cross_node velKernel 34 7 20001 0xd6248d58dc0c015a

end NavierStokes.Nonuniqueness.Shifted.Lower
