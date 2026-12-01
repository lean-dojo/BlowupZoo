/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 22 0 20001 0xfdeda2eca462d65e

vel_cross_node velKernel 22 1 20001 0xf867f9cca5393c7b

vel_cross_node velKernel 22 2 20001 0xe63a88a5624d5412

vel_cross_node velKernel 22 3 20001 0xc8eaff04edd3bcba

vel_cross_node velKernel 22 4 20001 0x72626e8cb8845f8e

vel_cross_node velKernel 22 5 20001 0xf26197790c4837b7

vel_cross_node velKernel 22 6 20001 0x1d62281ef05b7173

vel_cross_node velKernel 22 7 20001 0xc6ff0ae97486db43

vel_cross_node velKernel 22 8 20001 0x7600a05b47672e73

vel_cross_node velKernel 22 9 20001 0x96f59bd9c18bca0a

vel_cross_node velKernel 22 10 20001 0xf88235331c33807e

vel_cross_node velKernel 22 11 20001 0xdee502c1be287018

vel_cross_node velKernel 22 12 20001 0xeccbdf9b7d5f14e2

vel_cross_node velKernel 22 13 20001 0xdcc20bf45c560cae

vel_cross_node velKernel 22 14 20001 0xf8b296f79fa67239

vel_cross_node velKernel 22 15 20001 0x76e18a9efe9295c3

end NavierStokes.Nonuniqueness.Shifted.Upper
