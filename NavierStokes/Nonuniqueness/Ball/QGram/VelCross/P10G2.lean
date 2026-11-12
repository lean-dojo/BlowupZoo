/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 10 16 20001 0xad4af709ec4df29b

vel_cross_node residualKernel 10 17 20001 0x67ec424153c9b400

vel_cross_node residualKernel 10 18 20001 0xa962be2916b7f915

vel_cross_node residualKernel 10 19 20001 0x0b37fda981087fb7

vel_cross_node residualKernel 10 20 20001 0x93b2f9cfe6d9febd

vel_cross_node residualKernel 10 21 20001 0xe4e678547f95ba17

vel_cross_node residualKernel 10 22 20001 0xef36c947db02190f

vel_cross_node residualKernel 10 23 20001 0x841e3af38c51364f

end NavierStokes.Nonuniqueness.Ball
