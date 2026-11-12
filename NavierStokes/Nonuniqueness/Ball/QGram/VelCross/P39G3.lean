/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 39 24 20001 0x1bf699c56f898e77

vel_cross_node residualKernel 39 25 20001 0x8689c8ee7f0236fe

vel_cross_node residualKernel 39 26 20001 0x02abafade7e95799

vel_cross_node residualKernel 39 27 20001 0x4c09dc739d264d00

vel_cross_node residualKernel 39 28 20001 0x408d698ab2df6254

vel_cross_node residualKernel 39 29 20001 0xf6946d853267a172

vel_cross_node residualKernel 39 30 20001 0x49a233255c4fe092

vel_cross_node residualKernel 39 31 20001 0x67bef92b153e0bae

end NavierStokes.Nonuniqueness.Ball
