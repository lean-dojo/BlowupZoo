/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 16 20001 0x089a5558eca1d930

vel_cross_node velKernel 39 17 20001 0xe871e0731f4f5df3

vel_cross_node velKernel 39 18 20001 0x173c70a2bdd12a91

vel_cross_node velKernel 39 19 20001 0xb5308aa6d6b90a07

vel_cross_node velKernel 39 20 20001 0xcf48acb6a463304e

vel_cross_node velKernel 39 21 20001 0x048849520285986b

vel_cross_node velKernel 39 22 20001 0x871a308acc49bc6e

vel_cross_node velKernel 39 23 20001 0x4570fd7153859120

end NavierStokes.Nonuniqueness.Shifted.Lower
