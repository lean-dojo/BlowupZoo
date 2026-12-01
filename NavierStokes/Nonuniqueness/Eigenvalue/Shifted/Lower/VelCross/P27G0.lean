/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 0 20001 0x823a2602f96c6581

vel_cross_node velKernel 27 1 20001 0x76c096595b1f54b8

vel_cross_node velKernel 27 2 20001 0x08360b60ab2888a1

vel_cross_node velKernel 27 3 20001 0x74043f73fecea716

vel_cross_node velKernel 27 4 20001 0x07c8a805e8920680

vel_cross_node velKernel 27 5 20001 0x34fca28effe4e030

vel_cross_node velKernel 27 6 20001 0xd2d59453c268c4fe

vel_cross_node velKernel 27 7 20001 0x56c585c1669a9d2e

vel_cross_node velKernel 27 8 20001 0xfb76b8e184221eb9

vel_cross_node velKernel 27 9 20001 0xc7a5346138580239

vel_cross_node velKernel 27 10 20001 0xf0bb8501f3b44bb6

vel_cross_node velKernel 27 11 20001 0xb8f483362cee2d35

vel_cross_node velKernel 27 12 20001 0x94951e79d6d5addc

vel_cross_node velKernel 27 13 20001 0x5dd93d5fbf43f3b7

vel_cross_node velKernel 27 14 20001 0x42ce9019f1d27110

vel_cross_node velKernel 27 15 20001 0xc9de6d0e6feb4495

end NavierStokes.Nonuniqueness.Shifted.Lower
