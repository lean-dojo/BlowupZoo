/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 10 0 20001 0xca13751c142f27a8

vel_cross_node velKernel 10 1 20001 0x617039becaf089a7

vel_cross_node velKernel 10 2 20001 0x85cafd6d2f36a17e

vel_cross_node velKernel 10 3 20001 0x196681d3e8ffaab8

vel_cross_node velKernel 10 4 20001 0xe67058844f7b00cb

vel_cross_node velKernel 10 5 20001 0x128b867b9b7d51f0

vel_cross_node velKernel 10 6 20001 0x5e7ea6c6310f1676

vel_cross_node velKernel 10 7 20001 0x16c25baef50ed78e

vel_cross_node velKernel 10 8 20001 0xfbdf05565fe183fc

vel_cross_node velKernel 10 9 20001 0x458890d84ee37111

vel_cross_node velKernel 10 10 20001 0x6cefbd2df885b257

vel_cross_node velKernel 10 11 20001 0xf4ab3d4603bf0c34

vel_cross_node velKernel 10 12 20001 0xd764690ec4558689

vel_cross_node velKernel 10 13 20001 0xbdc81096462df310

vel_cross_node velKernel 10 14 20001 0x2b9c2497a6519b93

vel_cross_node velKernel 10 15 20001 0x00bde2d33aff9cca

end NavierStokes.Nonuniqueness.Shifted.Upper
