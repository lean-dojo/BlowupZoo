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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 16 20001 0xfe67bee8c1f4d2e0

vel_cross_node velKernel 34 17 20001 0xd95712988f6edd22

vel_cross_node velKernel 34 18 20001 0x790953817fa83818

vel_cross_node velKernel 34 19 20001 0x43d034291c572a8e

vel_cross_node velKernel 34 20 20001 0xa04ab15a4f5a08e7

vel_cross_node velKernel 34 21 20001 0x2c8ca1fe278ba05d

vel_cross_node velKernel 34 22 20001 0x21db1695d1b6fd71

vel_cross_node velKernel 34 23 20001 0xce51f77da07df8c2

vel_cross_node velKernel 34 24 20001 0x88a58bcbcefd85df

vel_cross_node velKernel 34 25 20001 0x10e87c4e1c67fcbe

vel_cross_node velKernel 34 26 20001 0x75efe7efb2919a85

vel_cross_node velKernel 34 27 20001 0xead6b8080954c3a9

vel_cross_node velKernel 34 28 20001 0x757d681fd51df02b

vel_cross_node velKernel 34 29 20001 0xe63172a0597d8374

vel_cross_node velKernel 34 30 20001 0xa77e331dd1418dc3

vel_cross_node velKernel 34 31 20001 0x21e078f391e6a10e

end NavierStokes.Nonuniqueness.Shifted.Lower
