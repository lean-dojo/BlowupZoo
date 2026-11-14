/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `23`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 23 8 20001 0x9eb26a69e29d2cb9

vel_cross_node velKernel 23 9 20001 0x70b9624212c621b2

vel_cross_node velKernel 23 10 20001 0xcce56c18d62e0005

vel_cross_node velKernel 23 11 20001 0x518b78bb2ae3e9da

vel_cross_node velKernel 23 12 20001 0x505686bc97222e99

vel_cross_node velKernel 23 13 20001 0x5724a5df3e334520

vel_cross_node velKernel 23 14 20001 0x92e1d2a11c59c814

vel_cross_node velKernel 23 15 20001 0x83156ee4f4822848

end NavierStokes.Nonuniqueness.Shifted.Upper
