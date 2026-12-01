/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 0 20001 0x2e9011786676bbeb

vel_cross_node velKernel 39 1 20001 0x38edbcbb2e74ee12

vel_cross_node velKernel 39 2 20001 0x312c0d56dfa83322

vel_cross_node velKernel 39 3 20001 0x23bf21c1d4487b8f

vel_cross_node velKernel 39 4 20001 0xca987bbb34f7554e

vel_cross_node velKernel 39 5 20001 0xaf9f8a2cc8a9e788

vel_cross_node velKernel 39 6 20001 0xf2b8e6aba1eeadc2

vel_cross_node velKernel 39 7 20001 0x93614b38bc53b3ba

vel_cross_node velKernel 39 8 20001 0xd7059c88802dcebe

vel_cross_node velKernel 39 9 20001 0x8ddd28843341f114

vel_cross_node velKernel 39 10 20001 0x6ec133c6b019cb10

vel_cross_node velKernel 39 11 20001 0xfa77708313597254

vel_cross_node velKernel 39 12 20001 0xfcd1aa86ad69870f

vel_cross_node velKernel 39 13 20001 0x143b93e03898187e

vel_cross_node velKernel 39 14 20001 0x1fa342781582db9f

vel_cross_node velKernel 39 15 20001 0xdc43d57bd9207def

end NavierStokes.Nonuniqueness.Shifted.Upper
