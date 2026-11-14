/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 9 8 20001 0xe3a310cb1d93ce31

vel_cross_node velKernel 9 9 20001 0x32fabe620462bb43

vel_cross_node velKernel 9 10 20001 0x89323fdb2db1a713

vel_cross_node velKernel 9 11 20001 0x83c2ac34626bb4eb

vel_cross_node velKernel 9 12 20001 0x1ce63c994a60272c

vel_cross_node velKernel 9 13 20001 0xede50f06f83bd4c2

vel_cross_node velKernel 9 14 20001 0x2e4a59a202fdc719

vel_cross_node velKernel 9 15 20001 0xe23ff188027ccb44

end NavierStokes.Nonuniqueness.Shifted.Lower
