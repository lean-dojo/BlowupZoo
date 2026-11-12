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
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 12 8 20001 0xb76f47095a97b8fc

vel_cross_node residualKernel 12 9 20001 0xd245a0c2141b1694

vel_cross_node residualKernel 12 10 20001 0xc38c37ce38bec85d

vel_cross_node residualKernel 12 11 20001 0x9247a476ab3fe1d9

vel_cross_node residualKernel 12 12 20001 0x798928249bbba8ec

vel_cross_node residualKernel 12 13 20001 0xe063763cb9db9b5e

vel_cross_node residualKernel 12 14 20001 0xd791bf391c2c90ce

vel_cross_node residualKernel 12 15 20001 0xe63c119400290f9e

end NavierStokes.Nonuniqueness.Ball
