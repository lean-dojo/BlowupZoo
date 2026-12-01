/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The cross kernel against the frozen velocities at nodes `0` to `15` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 34 0 20001 0xa14e479d619b736b

vel_cross_node residualKernel 34 1 20001 0xb87cd1a5ccb47b60

vel_cross_node residualKernel 34 2 20001 0x45bd1cb432d458a3

vel_cross_node residualKernel 34 3 20001 0xc3e3b5532e6fe2ef

vel_cross_node residualKernel 34 4 20001 0x4302c62d5cb244d2

vel_cross_node residualKernel 34 5 20001 0xf89b7ea7cb5b32dc

vel_cross_node residualKernel 34 6 20001 0x37a7d5354d4997fe

vel_cross_node residualKernel 34 7 20001 0x3e741dddce647cb7

vel_cross_node residualKernel 34 8 20001 0xa5e4e7d912378329

vel_cross_node residualKernel 34 9 20001 0x095d7e0cef535cef

vel_cross_node residualKernel 34 10 20001 0x168ff173245050ce

vel_cross_node residualKernel 34 11 20001 0x62491e38a13fd398

vel_cross_node residualKernel 34 12 20001 0x282ae8ef83d39ef7

vel_cross_node residualKernel 34 13 20001 0xf6c8491dadda15be

vel_cross_node residualKernel 34 14 20001 0x700e7ad2e7af5396

vel_cross_node residualKernel 34 15 20001 0xa5e3cb1e7d672068

end NavierStokes.Nonuniqueness.Ball
