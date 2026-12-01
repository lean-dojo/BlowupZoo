/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 0 0 20001 0x3c87a7da248b4979

vel_cross_node residualKernel 0 1 20001 0x2033bda39b948d77

vel_cross_node residualKernel 0 2 20001 0x88d9512e5a585b5c

vel_cross_node residualKernel 0 3 20001 0xfc2bcf8fbddb65fc

vel_cross_node residualKernel 0 4 20001 0x1b3b90e439f0a050

vel_cross_node residualKernel 0 5 20001 0x10dc5b7816a834b6

vel_cross_node residualKernel 0 6 20001 0x03fa03cab777f5c2

vel_cross_node residualKernel 0 7 20001 0x5cca4db7deb3569d

vel_cross_node residualKernel 0 8 20001 0x09549c742c6b2734

vel_cross_node residualKernel 0 9 20001 0xf3c53bc4d548654d

vel_cross_node residualKernel 0 10 20001 0xbd1003a773ed5b7d

vel_cross_node residualKernel 0 11 20001 0x0a04ae748fcfae1a

vel_cross_node residualKernel 0 12 20001 0xa2333e62df11c9ab

vel_cross_node residualKernel 0 13 20001 0x8bf74eaeb0aab730

vel_cross_node residualKernel 0 14 20001 0x8c94f32fa65a76d7

vel_cross_node residualKernel 0 15 20001 0x742eb9f70267eca2

end NavierStokes.Nonuniqueness.Ball
