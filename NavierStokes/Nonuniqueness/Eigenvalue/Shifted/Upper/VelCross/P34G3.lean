/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 24 20001 0x5555dd0b3a7cfd00

vel_cross_node velKernel 34 25 20001 0x1e4993d9d5ab1ea3

vel_cross_node velKernel 34 26 20001 0x6913707c04194d0c

vel_cross_node velKernel 34 27 20001 0xdb4730ed2e0eef3a

vel_cross_node velKernel 34 28 20001 0x0a894ea822b14562

vel_cross_node velKernel 34 29 20001 0x9575a64e8986a875

vel_cross_node velKernel 34 30 20001 0x2ba5e2dd54ff11ab

vel_cross_node velKernel 34 31 20001 0xd11385f46be89c8c

end NavierStokes.Nonuniqueness.Shifted.Upper
