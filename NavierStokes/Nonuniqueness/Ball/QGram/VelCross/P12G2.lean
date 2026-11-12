/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 12 16 20001 0x4e05c7264de3c6a7

vel_cross_node residualKernel 12 17 20001 0x9674c8482271ed71

vel_cross_node residualKernel 12 18 20001 0x655d8fd8dce22959

vel_cross_node residualKernel 12 19 20001 0x09b502abbb8556e8

vel_cross_node residualKernel 12 20 20001 0xae8b896bba76c4f3

vel_cross_node residualKernel 12 21 20001 0x40fce00852f92d4d

vel_cross_node residualKernel 12 22 20001 0xef151490321bf6ab

vel_cross_node residualKernel 12 23 20001 0xff0fc85f62071ed2

end NavierStokes.Nonuniqueness.Ball
