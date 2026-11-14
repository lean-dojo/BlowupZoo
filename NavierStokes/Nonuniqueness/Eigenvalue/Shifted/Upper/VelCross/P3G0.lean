/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 3 0 20001 0x48594ccfd4ee7c33

vel_cross_node velKernel 3 1 20001 0xd1417740f1560b68

vel_cross_node velKernel 3 2 20001 0x892583ab895c6035

vel_cross_node velKernel 3 3 20001 0x7926515aed33daba

vel_cross_node velKernel 3 4 20001 0x0e5fe1f96c5756b4

vel_cross_node velKernel 3 5 20001 0x24fe300421074fa5

vel_cross_node velKernel 3 6 20001 0xb64288c5c5bae293

vel_cross_node velKernel 3 7 20001 0x4e12ae301cab4799

end NavierStokes.Nonuniqueness.Shifted.Upper
