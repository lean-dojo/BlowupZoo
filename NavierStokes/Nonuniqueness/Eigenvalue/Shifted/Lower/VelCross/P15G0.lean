/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 0 20001 0x0727a95301d7b39f

vel_cross_node velKernel 15 1 20001 0x67d47fa40482b5b7

vel_cross_node velKernel 15 2 20001 0x6ac146b8d6f60f03

vel_cross_node velKernel 15 3 20001 0x6b87a05bf9c5cd72

vel_cross_node velKernel 15 4 20001 0x6939d6662b31e5be

vel_cross_node velKernel 15 5 20001 0x007bc7ddc67f7b92

vel_cross_node velKernel 15 6 20001 0xff002e9d24141059

vel_cross_node velKernel 15 7 20001 0xe83026c23a5a8016

end NavierStokes.Nonuniqueness.Shifted.Lower
