/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 0 20001 0x94d50549ada875a4

vel_cross_node velKernel 12 1 20001 0xfe1a939f73fa0555

vel_cross_node velKernel 12 2 20001 0xa837073b29067289

vel_cross_node velKernel 12 3 20001 0x03cf21545bce2ebb

vel_cross_node velKernel 12 4 20001 0x4c50f2067f2eebee

vel_cross_node velKernel 12 5 20001 0x9b076e903521adb6

vel_cross_node velKernel 12 6 20001 0xaed5e33a710140ad

vel_cross_node velKernel 12 7 20001 0x00cfec18d110b50f

end NavierStokes.Nonuniqueness.Shifted.Lower
