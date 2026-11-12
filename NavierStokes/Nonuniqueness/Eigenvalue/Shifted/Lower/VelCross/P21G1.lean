/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 8 20001 0x11708c12b9e74c37

vel_cross_node velKernel 21 9 20001 0xa86dc911c963f187

vel_cross_node velKernel 21 10 20001 0x8c70bc6fa83911ed

vel_cross_node velKernel 21 11 20001 0x81d1ae38c531f2ea

vel_cross_node velKernel 21 12 20001 0x8ac2937a92da2385

vel_cross_node velKernel 21 13 20001 0x8e8675f64fa30317

vel_cross_node velKernel 21 14 20001 0xa2fb97cba6b46ce4

vel_cross_node velKernel 21 15 20001 0x81c81c0708f467f0

end NavierStokes.Nonuniqueness.Shifted.Lower
