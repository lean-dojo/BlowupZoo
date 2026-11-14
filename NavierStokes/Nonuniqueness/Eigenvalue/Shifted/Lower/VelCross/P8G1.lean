/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 8 8 20001 0x2bdd366dd31370d8

vel_cross_node velKernel 8 9 20001 0xe2408699aa401238

vel_cross_node velKernel 8 10 20001 0x49b199ef9c5766fa

vel_cross_node velKernel 8 11 20001 0x6039f3e2b1b2c2e6

vel_cross_node velKernel 8 12 20001 0xc09b0f4155f94c4b

vel_cross_node velKernel 8 13 20001 0x7703ea0d544a35ba

vel_cross_node velKernel 8 14 20001 0xa2926095390736d9

vel_cross_node velKernel 8 15 20001 0x17550e4ec86399e4

end NavierStokes.Nonuniqueness.Shifted.Lower
