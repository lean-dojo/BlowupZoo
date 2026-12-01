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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `30`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 30 16 20001 0x0d2f9ecde628d9ba

vel_cross_node velKernel 30 17 20001 0x5f11ad9f54c74a7d

vel_cross_node velKernel 30 18 20001 0x779aae942c34ecf5

vel_cross_node velKernel 30 19 20001 0x2815557de31a9b39

vel_cross_node velKernel 30 20 20001 0xa579c5c505a88c43

vel_cross_node velKernel 30 21 20001 0x7dd0f110bc1ed2df

vel_cross_node velKernel 30 22 20001 0x7d194a71ec56fe73

vel_cross_node velKernel 30 23 20001 0xf6c17eacfe0a1421

vel_cross_node velKernel 30 24 20001 0x3bc19e32aaa0e631

vel_cross_node velKernel 30 25 20001 0x9cd61d22041169c0

vel_cross_node velKernel 30 26 20001 0x1c24daf46bd69b6b

vel_cross_node velKernel 30 27 20001 0xda8f6e6559992ad4

vel_cross_node velKernel 30 28 20001 0xad221b2bae195d80

vel_cross_node velKernel 30 29 20001 0x3b626812228efd90

vel_cross_node velKernel 30 30 20001 0x4a140ba6360b5b54

vel_cross_node velKernel 30 31 20001 0x351cb97160b52d68

end NavierStokes.Nonuniqueness.Shifted.Upper
