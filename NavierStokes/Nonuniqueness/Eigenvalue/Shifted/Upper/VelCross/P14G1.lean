/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 14 8 20001 0x7adf06a0635b3726

vel_cross_node velKernel 14 9 20001 0xf8b1f5ca1836a594

vel_cross_node velKernel 14 10 20001 0x03f561be3d39be6e

vel_cross_node velKernel 14 11 20001 0xc67021cd95e000c2

vel_cross_node velKernel 14 12 20001 0x84ac0c5ddd8f660c

vel_cross_node velKernel 14 13 20001 0x9e0c2c2fc2b35aad

vel_cross_node velKernel 14 14 20001 0x62ad23a50e778432

vel_cross_node velKernel 14 15 20001 0x626da90ccb96c2b8

end NavierStokes.Nonuniqueness.Shifted.Upper
