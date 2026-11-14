/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 16 20001 0xca8ef12d77c1e757

vel_cross_node velKernel 26 17 20001 0x62fa4236008d0269

vel_cross_node velKernel 26 18 20001 0x470f4eb5466a7052

vel_cross_node velKernel 26 19 20001 0x6b62cc38631d5868

vel_cross_node velKernel 26 20 20001 0x2d9d34a43c014a5e

vel_cross_node velKernel 26 21 20001 0xabc291d0086297dd

vel_cross_node velKernel 26 22 20001 0x7b2ae02c65a58ba6

vel_cross_node velKernel 26 23 20001 0x97c15d8cc5a32c7a

end NavierStokes.Nonuniqueness.Shifted.Lower
