/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 24 20001 0x888ee3d12086682b

vel_cross_node velKernel 31 25 20001 0x2c4ce27951788d8e

vel_cross_node velKernel 31 26 20001 0x93ed791bc24a18fc

vel_cross_node velKernel 31 27 20001 0xd5ab7abc50879977

vel_cross_node velKernel 31 28 20001 0x62cd3aed2f9b2698

vel_cross_node velKernel 31 29 20001 0xa540c51570d6aa99

vel_cross_node velKernel 31 30 20001 0xbed49acfe2686624

vel_cross_node velKernel 31 31 20001 0xffd4e07b3b12e324

end NavierStokes.Nonuniqueness.Shifted.Lower
