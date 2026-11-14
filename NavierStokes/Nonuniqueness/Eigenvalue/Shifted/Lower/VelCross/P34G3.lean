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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `34`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 34 24 20001 0x88a58bcbcefd85df

vel_cross_node velKernel 34 25 20001 0x10e87c4e1c67fcbe

vel_cross_node velKernel 34 26 20001 0x75efe7efb2919a85

vel_cross_node velKernel 34 27 20001 0xead6b8080954c3a9

vel_cross_node velKernel 34 28 20001 0x757d681fd51df02b

vel_cross_node velKernel 34 29 20001 0xe63172a0597d8374

vel_cross_node velKernel 34 30 20001 0xa77e331dd1418dc3

vel_cross_node velKernel 34 31 20001 0x21e078f391e6a10e

end NavierStokes.Nonuniqueness.Shifted.Lower
