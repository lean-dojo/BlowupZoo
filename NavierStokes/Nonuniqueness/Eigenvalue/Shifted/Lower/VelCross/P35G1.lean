/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 35 16 20001 0x70dc3e1ce16a16d3

vel_cross_node velKernel 35 17 20001 0x94d02447a36879b2

vel_cross_node velKernel 35 18 20001 0xbc1cf92244f31837

vel_cross_node velKernel 35 19 20001 0x9b5ebdbfafee7f7d

vel_cross_node velKernel 35 20 20001 0xc9c811744d4c06a1

vel_cross_node velKernel 35 21 20001 0xeb93350604afaca7

vel_cross_node velKernel 35 22 20001 0xdcdaec6fb903660e

vel_cross_node velKernel 35 23 20001 0x9aa04c27d23905c2

vel_cross_node velKernel 35 24 20001 0x6757a21f7b9a5ac2

vel_cross_node velKernel 35 25 20001 0xf3f33e3ad478247d

vel_cross_node velKernel 35 26 20001 0x90293b79fa7c01e8

vel_cross_node velKernel 35 27 20001 0xf1e0f1712cdd2e34

vel_cross_node velKernel 35 28 20001 0x1844207b61c683c1

vel_cross_node velKernel 35 29 20001 0x69ea025d089bc0e4

vel_cross_node velKernel 35 30 20001 0xaeae68349194c5ca

vel_cross_node velKernel 35 31 20001 0x658ddf453530d05c

end NavierStokes.Nonuniqueness.Shifted.Lower
