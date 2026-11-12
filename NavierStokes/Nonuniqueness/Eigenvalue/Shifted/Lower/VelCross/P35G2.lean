/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `35`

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

end NavierStokes.Nonuniqueness.Shifted.Lower
