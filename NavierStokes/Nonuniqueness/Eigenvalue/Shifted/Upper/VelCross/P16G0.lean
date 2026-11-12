/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `16`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 16 0 20001 0x71e70c75a1d444a2

vel_cross_node velKernel 16 1 20001 0x542ce8c271fa8f64

vel_cross_node velKernel 16 2 20001 0x5243be86e5b10b42

vel_cross_node velKernel 16 3 20001 0xe4208d3074e35b4d

vel_cross_node velKernel 16 4 20001 0xa18a8c6d7743f060

vel_cross_node velKernel 16 5 20001 0x2f15d89e0947c803

vel_cross_node velKernel 16 6 20001 0x1650896b7aa025fe

vel_cross_node velKernel 16 7 20001 0x5bb74cbfa567b55a

end NavierStokes.Nonuniqueness.Shifted.Upper
