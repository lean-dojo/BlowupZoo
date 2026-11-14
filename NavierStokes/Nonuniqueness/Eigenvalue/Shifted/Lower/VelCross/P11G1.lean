/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 11 8 20001 0x00c4eae86df15d5d

vel_cross_node velKernel 11 9 20001 0xffb46684a4e24b31

vel_cross_node velKernel 11 10 20001 0xba277fe03e4ed6cc

vel_cross_node velKernel 11 11 20001 0x8e0d3143a9cb29ce

vel_cross_node velKernel 11 12 20001 0x874170be90f73cdc

vel_cross_node velKernel 11 13 20001 0x40bf134d6216d928

vel_cross_node velKernel 11 14 20001 0x475b79ad7adbf4da

vel_cross_node velKernel 11 15 20001 0x530e04b4f2e8536f

end NavierStokes.Nonuniqueness.Shifted.Lower
