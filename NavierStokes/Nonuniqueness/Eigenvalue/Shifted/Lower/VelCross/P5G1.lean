/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 8 20001 0xdaf815b3e7f05199

vel_cross_node velKernel 5 9 20001 0x3376a860eeeef0b8

vel_cross_node velKernel 5 10 20001 0x74df1a20115f33da

vel_cross_node velKernel 5 11 20001 0xf8cad4fc1cb8000b

vel_cross_node velKernel 5 12 20001 0xed67f939e19fb420

vel_cross_node velKernel 5 13 20001 0x8d9e1d06b8d4aa2c

vel_cross_node velKernel 5 14 20001 0x8583497fed6d73cf

vel_cross_node velKernel 5 15 20001 0x5102e49e066e7bba

end NavierStokes.Nonuniqueness.Shifted.Lower
