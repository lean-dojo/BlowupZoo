/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `28`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 28 8 20001 0xab1565af91feeec0

vel_cross_node velKernel 28 9 20001 0xb97b1f722f2bff44

vel_cross_node velKernel 28 10 20001 0x2ca13913c353e37c

vel_cross_node velKernel 28 11 20001 0x82832699254d0b65

vel_cross_node velKernel 28 12 20001 0x39392a50d6d96d29

vel_cross_node velKernel 28 13 20001 0xaa46ded2a637a6ce

vel_cross_node velKernel 28 14 20001 0x805d3ea52b3d7cae

vel_cross_node velKernel 28 15 20001 0x200d970eecd3ccfd

end NavierStokes.Nonuniqueness.Shifted.Lower
