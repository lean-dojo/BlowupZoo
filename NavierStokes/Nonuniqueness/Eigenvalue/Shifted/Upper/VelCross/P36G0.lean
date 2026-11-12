/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 0 20001 0xbb6230606b5da5b2

vel_cross_node velKernel 36 1 20001 0x315137556ee4d45e

vel_cross_node velKernel 36 2 20001 0x50de72b96c9919d5

vel_cross_node velKernel 36 3 20001 0x88cacaac701f1f58

vel_cross_node velKernel 36 4 20001 0x72294aca38c1ef41

vel_cross_node velKernel 36 5 20001 0x7c7901eed6c0d055

vel_cross_node velKernel 36 6 20001 0xf80696eb750bc60f

vel_cross_node velKernel 36 7 20001 0x48b556a289783aeb

end NavierStokes.Nonuniqueness.Shifted.Upper
