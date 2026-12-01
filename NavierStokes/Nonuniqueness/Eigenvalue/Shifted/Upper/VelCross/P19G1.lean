/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 19 16 20001 0x336666feb5a088fe

vel_cross_node velKernel 19 17 20001 0xb9549d3055292c93

vel_cross_node velKernel 19 18 20001 0x65a9079658f34616

vel_cross_node velKernel 19 19 20001 0x5a3a2ad8c0a39d4a

vel_cross_node velKernel 19 20 20001 0x1b4932afb76cdaf8

vel_cross_node velKernel 19 21 20001 0xbc428d825dba32d1

vel_cross_node velKernel 19 22 20001 0x99a5c26b4bd2874b

vel_cross_node velKernel 19 23 20001 0x65152f82fbaa5447

vel_cross_node velKernel 19 24 20001 0x105ee9fc4ac009ca

vel_cross_node velKernel 19 25 20001 0x52c08a2d9021da12

vel_cross_node velKernel 19 26 20001 0x9b66e24c0ba5a1da

vel_cross_node velKernel 19 27 20001 0xe1e0eeae8ae2a9e5

vel_cross_node velKernel 19 28 20001 0xef605c452bceecde

vel_cross_node velKernel 19 29 20001 0xdd888b911b014093

vel_cross_node velKernel 19 30 20001 0xce863688b96c23c4

vel_cross_node velKernel 19 31 20001 0xa25f587bd2a76903

end NavierStokes.Nonuniqueness.Shifted.Upper
