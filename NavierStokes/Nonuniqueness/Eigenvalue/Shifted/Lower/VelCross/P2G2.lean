/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 16 20001 0xb3aac5866e40eb98

vel_cross_node velKernel 2 17 20001 0x024281b1288f7f0a

vel_cross_node velKernel 2 18 20001 0x3c0a786f856ff738

vel_cross_node velKernel 2 19 20001 0x1652e44d78106816

vel_cross_node velKernel 2 20 20001 0x309764ba466e192e

vel_cross_node velKernel 2 21 20001 0x4646ad6939141c78

vel_cross_node velKernel 2 22 20001 0xe5899f614561253d

vel_cross_node velKernel 2 23 20001 0x3ad1ca6a4a1cf3a0

end NavierStokes.Nonuniqueness.Shifted.Lower
