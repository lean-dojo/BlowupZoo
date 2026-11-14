/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `24`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 24 16 20001 0xd5f0057f4024088d

vel_cross_node velKernel 24 17 20001 0xa32bc76c1484d2cd

vel_cross_node velKernel 24 18 20001 0x489eb50720be5b8d

vel_cross_node velKernel 24 19 20001 0x54b324d0c52cc0a3

vel_cross_node velKernel 24 20 20001 0xd3984a527d39d272

vel_cross_node velKernel 24 21 20001 0x8a84504c1962845c

vel_cross_node velKernel 24 22 20001 0xf78e8385c0538df0

vel_cross_node velKernel 24 23 20001 0xa6503ad896c7d3dc

end NavierStokes.Nonuniqueness.Shifted.Lower
