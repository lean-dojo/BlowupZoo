/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 4 16 20001 0xfdb75067a5fa79c3

vel_cross_node residualKernel 4 17 20001 0xbad81c3f66f51317

vel_cross_node residualKernel 4 18 20001 0x75051e52f0770141

vel_cross_node residualKernel 4 19 20001 0xfc0aeed064125d01

vel_cross_node residualKernel 4 20 20001 0x146be0300e54ef9d

vel_cross_node residualKernel 4 21 20001 0xb8d62872e149c486

vel_cross_node residualKernel 4 22 20001 0x4018b8d0ef99a07c

vel_cross_node residualKernel 4 23 20001 0xaff0dda11f805286

end NavierStokes.Nonuniqueness.Ball
