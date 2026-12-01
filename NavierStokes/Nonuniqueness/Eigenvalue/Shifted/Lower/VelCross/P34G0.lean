/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `34`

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

vel_cross_node velKernel 34 8 20001 0x18f0d14919933374

vel_cross_node velKernel 34 9 20001 0x1f7142b1ba6d4e6c

vel_cross_node velKernel 34 10 20001 0x536f8b5189adb9db

vel_cross_node velKernel 34 11 20001 0x30904d4aab378207

vel_cross_node velKernel 34 12 20001 0xe5fdb05e2f886a69

vel_cross_node velKernel 34 13 20001 0x5a664f75aa3e19f6

vel_cross_node velKernel 34 14 20001 0x0c3a1efdaced25f7

vel_cross_node velKernel 34 15 20001 0xc995c1c4de646ff2

end NavierStokes.Nonuniqueness.Shifted.Lower
