/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `16`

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

vel_cross_node residualKernel 16 8 20001 0xa8720168fb16a272

vel_cross_node residualKernel 16 9 20001 0x6a767d6105347f7a

vel_cross_node residualKernel 16 10 20001 0x2144cd5b5831ab85

vel_cross_node residualKernel 16 11 20001 0x3e882a0d3a2c921d

vel_cross_node residualKernel 16 12 20001 0x881da04d221ec54c

vel_cross_node residualKernel 16 13 20001 0x4d5d1c06c70ef4d6

vel_cross_node residualKernel 16 14 20001 0x857a958d2f3fd74a

vel_cross_node residualKernel 16 15 20001 0x5a6313f2a5e777ef

end NavierStokes.Nonuniqueness.Ball
