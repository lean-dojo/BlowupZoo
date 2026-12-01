/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 37 0 20001 0xcdbc058b926f237d

vel_cross_node residualKernel 37 1 20001 0x56977a2543733b66

vel_cross_node residualKernel 37 2 20001 0x0f6a5de08437efeb

vel_cross_node residualKernel 37 3 20001 0x57aedec1a8b722c0

vel_cross_node residualKernel 37 4 20001 0xf4dcb0dd9590b90c

vel_cross_node residualKernel 37 5 20001 0x1a6b40e2fac14ec5

vel_cross_node residualKernel 37 6 20001 0xce34eb195e451acb

vel_cross_node residualKernel 37 7 20001 0x24c14013d3ad5a45

vel_cross_node residualKernel 37 8 20001 0x204fec58c211558d

vel_cross_node residualKernel 37 9 20001 0x1814c9f30444ef8d

vel_cross_node residualKernel 37 10 20001 0xb38c4dd31a298fdf

vel_cross_node residualKernel 37 11 20001 0x6757a9b79dfc9467

vel_cross_node residualKernel 37 12 20001 0x48464546d19b0675

vel_cross_node residualKernel 37 13 20001 0xd540aa67dfd9a6ca

vel_cross_node residualKernel 37 14 20001 0x0fc86c1e2a24691c

vel_cross_node residualKernel 37 15 20001 0x4ff8b537f7fb0efd

end NavierStokes.Nonuniqueness.Ball
