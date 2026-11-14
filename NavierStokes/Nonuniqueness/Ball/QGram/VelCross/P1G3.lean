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

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 1 24 20001 0x9ba8d6be710dd989

vel_cross_node residualKernel 1 25 20001 0xec3d81bd42b8ef31

vel_cross_node residualKernel 1 26 20001 0xff805fd87b6288a3

vel_cross_node residualKernel 1 27 20001 0xb70e39b877beba34

vel_cross_node residualKernel 1 28 20001 0xe89c73592514c184

vel_cross_node residualKernel 1 29 20001 0x62bbff4af82f4a83

vel_cross_node residualKernel 1 30 20001 0x0d2731dc3b689040

vel_cross_node residualKernel 1 31 20001 0x003cf624e9bd33a5

end NavierStokes.Nonuniqueness.Ball
