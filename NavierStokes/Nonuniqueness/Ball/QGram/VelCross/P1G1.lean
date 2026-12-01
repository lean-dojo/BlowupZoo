/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 1 16 20001 0x1b6ae0f1689df215

vel_cross_node residualKernel 1 17 20001 0x2d0189333c22f621

vel_cross_node residualKernel 1 18 20001 0x5ca00eccad0f58a9

vel_cross_node residualKernel 1 19 20001 0x7b6c25fe8ef6e884

vel_cross_node residualKernel 1 20 20001 0xe455c363c98d025b

vel_cross_node residualKernel 1 21 20001 0x385567c84e84289e

vel_cross_node residualKernel 1 22 20001 0xab11a150b5f6543f

vel_cross_node residualKernel 1 23 20001 0xba36901e7922043f

vel_cross_node residualKernel 1 24 20001 0x9ba8d6be710dd989

vel_cross_node residualKernel 1 25 20001 0xec3d81bd42b8ef31

vel_cross_node residualKernel 1 26 20001 0xff805fd87b6288a3

vel_cross_node residualKernel 1 27 20001 0xb70e39b877beba34

vel_cross_node residualKernel 1 28 20001 0xe89c73592514c184

vel_cross_node residualKernel 1 29 20001 0x62bbff4af82f4a83

vel_cross_node residualKernel 1 30 20001 0x0d2731dc3b689040

vel_cross_node residualKernel 1 31 20001 0x003cf624e9bd33a5

end NavierStokes.Nonuniqueness.Ball
