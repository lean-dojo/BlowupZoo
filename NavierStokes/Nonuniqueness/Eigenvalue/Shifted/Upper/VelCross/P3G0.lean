/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 3 0 20001 0x48594ccfd4ee7c33

vel_cross_node velKernel 3 1 20001 0xd1417740f1560b68

vel_cross_node velKernel 3 2 20001 0x892583ab895c6035

vel_cross_node velKernel 3 3 20001 0x7926515aed33daba

vel_cross_node velKernel 3 4 20001 0x0e5fe1f96c5756b4

vel_cross_node velKernel 3 5 20001 0x24fe300421074fa5

vel_cross_node velKernel 3 6 20001 0xb64288c5c5bae293

vel_cross_node velKernel 3 7 20001 0x4e12ae301cab4799

vel_cross_node velKernel 3 8 20001 0xf9c0940186ca47a0

vel_cross_node velKernel 3 9 20001 0x2ed082d9700aa96f

vel_cross_node velKernel 3 10 20001 0x35c4c5af3eb9f6ab

vel_cross_node velKernel 3 11 20001 0x9e1e438f102689bd

vel_cross_node velKernel 3 12 20001 0xc25de58fa402cd5d

vel_cross_node velKernel 3 13 20001 0x28968e1d7359f045

vel_cross_node velKernel 3 14 20001 0xd2e4894d873fa9d3

vel_cross_node velKernel 3 15 20001 0xe753cbc28091fbf7

end NavierStokes.Nonuniqueness.Shifted.Upper
