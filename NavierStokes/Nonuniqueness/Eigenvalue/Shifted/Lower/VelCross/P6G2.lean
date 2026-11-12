/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 16 20001 0xe7e4b3acf73f9d37

vel_cross_node velKernel 6 17 20001 0x32b4e4f9747a9d22

vel_cross_node velKernel 6 18 20001 0xef3be7728d42f2ee

vel_cross_node velKernel 6 19 20001 0xecb47331ce979c06

vel_cross_node velKernel 6 20 20001 0xe8f3dcfd7ade4c4c

vel_cross_node velKernel 6 21 20001 0x83c8e8992d3e2e1d

vel_cross_node velKernel 6 22 20001 0xb79dfccb6a8b4c02

vel_cross_node velKernel 6 23 20001 0x39bedf56d03ff4a8

end NavierStokes.Nonuniqueness.Shifted.Lower
