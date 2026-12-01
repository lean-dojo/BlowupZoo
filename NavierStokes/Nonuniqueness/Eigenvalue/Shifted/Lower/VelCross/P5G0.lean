/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 0 20001 0x837d25ffa5e52d14

vel_cross_node velKernel 5 1 20001 0x8eec0b977b2f1255

vel_cross_node velKernel 5 2 20001 0x8df52905704aaff6

vel_cross_node velKernel 5 3 20001 0x614e33de8177ddd0

vel_cross_node velKernel 5 4 20001 0xb8ec7079d69ced83

vel_cross_node velKernel 5 5 20001 0x1c192b98d793fc94

vel_cross_node velKernel 5 6 20001 0x603d04892b843f5a

vel_cross_node velKernel 5 7 20001 0x9c1186efd215f0a8

vel_cross_node velKernel 5 8 20001 0xdaf815b3e7f05199

vel_cross_node velKernel 5 9 20001 0x3376a860eeeef0b8

vel_cross_node velKernel 5 10 20001 0x74df1a20115f33da

vel_cross_node velKernel 5 11 20001 0xf8cad4fc1cb8000b

vel_cross_node velKernel 5 12 20001 0xed67f939e19fb420

vel_cross_node velKernel 5 13 20001 0x8d9e1d06b8d4aa2c

vel_cross_node velKernel 5 14 20001 0x8583497fed6d73cf

vel_cross_node velKernel 5 15 20001 0x5102e49e066e7bba

end NavierStokes.Nonuniqueness.Shifted.Lower
