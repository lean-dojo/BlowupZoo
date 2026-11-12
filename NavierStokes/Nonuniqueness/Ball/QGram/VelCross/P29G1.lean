/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 29 8 20001 0xe18c924173a69b66

vel_cross_node residualKernel 29 9 20001 0xc6daf7095f0a4175

vel_cross_node residualKernel 29 10 20001 0xf978d863c55af14e

vel_cross_node residualKernel 29 11 20001 0xc1c5b1f30b9b26bb

vel_cross_node residualKernel 29 12 20001 0xf8982f6c29c7983e

vel_cross_node residualKernel 29 13 20001 0xd7f3598bd77f3a09

vel_cross_node residualKernel 29 14 20001 0xff51f629037e00db

vel_cross_node residualKernel 29 15 20001 0x2b42608a5c7700df

end NavierStokes.Nonuniqueness.Ball
