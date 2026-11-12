/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 0 20001 0x1c12b61a79e5868d

vel_cross_node velKernel 27 1 20001 0x94fdda182b11d929

vel_cross_node velKernel 27 2 20001 0xa9e32e9c9eb33f76

vel_cross_node velKernel 27 3 20001 0x679437c5023c63ab

vel_cross_node velKernel 27 4 20001 0xbcece1c200b91d90

vel_cross_node velKernel 27 5 20001 0xd5e380713356a866

vel_cross_node velKernel 27 6 20001 0x77870bd4ede69b1b

vel_cross_node velKernel 27 7 20001 0xa4d0b3fab07b6e44

end NavierStokes.Nonuniqueness.Shifted.Upper
