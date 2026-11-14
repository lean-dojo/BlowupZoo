/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 0 20001 0xa4e2c2b392dc94ac

vel_cross_node velKernel 13 1 20001 0xc6b0a2ee0bc271dd

vel_cross_node velKernel 13 2 20001 0x25e000e342623e1a

vel_cross_node velKernel 13 3 20001 0xeb45ff19574e8d8b

vel_cross_node velKernel 13 4 20001 0x160850b2f686280e

vel_cross_node velKernel 13 5 20001 0x9d996a3eafcd84e4

vel_cross_node velKernel 13 6 20001 0x4c72cfdfc8edffdd

vel_cross_node velKernel 13 7 20001 0xb6a1d71ed5d21120

end NavierStokes.Nonuniqueness.Shifted.Lower
