/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 24 20001 0x4185bd742db1a297

vel_cross_node velKernel 21 25 20001 0xe53e76b2c7f5a1a5

vel_cross_node velKernel 21 26 20001 0xda9aacce89c52617

vel_cross_node velKernel 21 27 20001 0xc339e9b94b21e93c

vel_cross_node velKernel 21 28 20001 0x46b26df09769591b

vel_cross_node velKernel 21 29 20001 0x5befc2db11ed7d36

vel_cross_node velKernel 21 30 20001 0x32d3d71d4f85dbc9

vel_cross_node velKernel 21 31 20001 0xba1c641184099843

end NavierStokes.Nonuniqueness.Shifted.Upper
