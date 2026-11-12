/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 0 20001 0x8ce3b9548e122c1b

vel_cross_node velKernel 13 1 20001 0x8e6880751c83f0fe

vel_cross_node velKernel 13 2 20001 0x5cb3d67b682e77f6

vel_cross_node velKernel 13 3 20001 0x6249356cab769dd4

vel_cross_node velKernel 13 4 20001 0x64866e556acf329b

vel_cross_node velKernel 13 5 20001 0x8a0bef12c413509e

vel_cross_node velKernel 13 6 20001 0xab7d370f6b8a7389

vel_cross_node velKernel 13 7 20001 0xc2b7711d11754bf3

end NavierStokes.Nonuniqueness.Shifted.Upper
