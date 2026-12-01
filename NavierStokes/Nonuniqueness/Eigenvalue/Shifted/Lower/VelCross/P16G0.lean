/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 16 0 20001 0x381aea7d4acad18a

vel_cross_node velKernel 16 1 20001 0xc2382e6eb5016595

vel_cross_node velKernel 16 2 20001 0x9af362c535905c1a

vel_cross_node velKernel 16 3 20001 0xc48219cc35666ab1

vel_cross_node velKernel 16 4 20001 0x6b465c92303f1eff

vel_cross_node velKernel 16 5 20001 0x81884619da75be99

vel_cross_node velKernel 16 6 20001 0x024d361903404539

vel_cross_node velKernel 16 7 20001 0x57795664f3e6535c

vel_cross_node velKernel 16 8 20001 0xfbfb2ce3d06f101c

vel_cross_node velKernel 16 9 20001 0x14375213c552e596

vel_cross_node velKernel 16 10 20001 0xb8725bc2e4e8e18b

vel_cross_node velKernel 16 11 20001 0x53437242d01ce510

vel_cross_node velKernel 16 12 20001 0x62a9950be654bff9

vel_cross_node velKernel 16 13 20001 0x916200c927f490d1

vel_cross_node velKernel 16 14 20001 0x783d407d2df3d191

vel_cross_node velKernel 16 15 20001 0x96445af3bd074b17

end NavierStokes.Nonuniqueness.Shifted.Lower
