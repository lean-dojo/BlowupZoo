/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 30 0 20001 0x91cb4e5dc34d7f44

vel_cross_node velKernel 30 1 20001 0x77f4a6f6f5edbd65

vel_cross_node velKernel 30 2 20001 0x846a6f0012b4c218

vel_cross_node velKernel 30 3 20001 0xe660a6013fc9ed59

vel_cross_node velKernel 30 4 20001 0xe5179f4acb2a9d39

vel_cross_node velKernel 30 5 20001 0x05b5a1dfd037c5ee

vel_cross_node velKernel 30 6 20001 0xfba41061270733d2

vel_cross_node velKernel 30 7 20001 0x35d8c50a4a8492f3

vel_cross_node velKernel 30 8 20001 0x6fb9ce7c1ef59a65

vel_cross_node velKernel 30 9 20001 0x3a07ab4e7a84ac5d

vel_cross_node velKernel 30 10 20001 0xa11a13b005f63ba9

vel_cross_node velKernel 30 11 20001 0xea8834d9bce53429

vel_cross_node velKernel 30 12 20001 0x52926b240b1848f6

vel_cross_node velKernel 30 13 20001 0x8e9ce278fdc16c16

vel_cross_node velKernel 30 14 20001 0x675a67c967e32026

vel_cross_node velKernel 30 15 20001 0x99a8a121c131075f

end NavierStokes.Nonuniqueness.Shifted.Lower
