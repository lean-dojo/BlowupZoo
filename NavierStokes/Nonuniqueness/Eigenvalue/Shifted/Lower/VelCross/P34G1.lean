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
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 8 20001 0x18f0d14919933374

vel_cross_node velKernel 34 9 20001 0x1f7142b1ba6d4e6c

vel_cross_node velKernel 34 10 20001 0x536f8b5189adb9db

vel_cross_node velKernel 34 11 20001 0x30904d4aab378207

vel_cross_node velKernel 34 12 20001 0xe5fdb05e2f886a69

vel_cross_node velKernel 34 13 20001 0x5a664f75aa3e19f6

vel_cross_node velKernel 34 14 20001 0x0c3a1efdaced25f7

vel_cross_node velKernel 34 15 20001 0xc995c1c4de646ff2

end NavierStokes.Nonuniqueness.Shifted.Lower
