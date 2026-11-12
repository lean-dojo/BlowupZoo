/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 34 8 20001 0xa5e4e7d912378329

vel_cross_node residualKernel 34 9 20001 0x095d7e0cef535cef

vel_cross_node residualKernel 34 10 20001 0x168ff173245050ce

vel_cross_node residualKernel 34 11 20001 0x62491e38a13fd398

vel_cross_node residualKernel 34 12 20001 0x282ae8ef83d39ef7

vel_cross_node residualKernel 34 13 20001 0xf6c8491dadda15be

vel_cross_node residualKernel 34 14 20001 0x700e7ad2e7af5396

vel_cross_node residualKernel 34 15 20001 0xa5e3cb1e7d672068

end NavierStokes.Nonuniqueness.Ball
