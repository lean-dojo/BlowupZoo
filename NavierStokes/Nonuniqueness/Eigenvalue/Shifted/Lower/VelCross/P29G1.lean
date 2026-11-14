/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 29 8 20001 0xd75b94f936ea0b49

vel_cross_node velKernel 29 9 20001 0x81604bb1f6eb6286

vel_cross_node velKernel 29 10 20001 0x99151e9337c7cc8e

vel_cross_node velKernel 29 11 20001 0x024ae8732280e1f8

vel_cross_node velKernel 29 12 20001 0x9884876bab14c86e

vel_cross_node velKernel 29 13 20001 0xf79d3a2a754efedc

vel_cross_node velKernel 29 14 20001 0xeff1eb014b8621c1

vel_cross_node velKernel 29 15 20001 0x74d4ec4197d76506

end NavierStokes.Nonuniqueness.Shifted.Lower
