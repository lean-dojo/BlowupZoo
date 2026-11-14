/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 16 0 20001 0xa772e6271f64026b

vel_cross_node residualKernel 16 1 20001 0x668f3c8b715f5aff

vel_cross_node residualKernel 16 2 20001 0xf64f2844319e2d1e

vel_cross_node residualKernel 16 3 20001 0xbb1e7be1859bbd33

vel_cross_node residualKernel 16 4 20001 0xda8100357c91bd46

vel_cross_node residualKernel 16 5 20001 0x420ae1fc50d4d909

vel_cross_node residualKernel 16 6 20001 0xf6fc21f146d17ce6

vel_cross_node residualKernel 16 7 20001 0x81b3d3d718eff189

end NavierStokes.Nonuniqueness.Ball
