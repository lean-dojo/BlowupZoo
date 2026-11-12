/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 0 20001 0x2284f66cc7f0b6f9

vel_cross_node velKernel 33 1 20001 0x15138977c21cd377

vel_cross_node velKernel 33 2 20001 0xfc72a25470f49871

vel_cross_node velKernel 33 3 20001 0x2e812ed24f84ea34

vel_cross_node velKernel 33 4 20001 0x34f78817c31258e5

vel_cross_node velKernel 33 5 20001 0x0e18bfd42309b8de

vel_cross_node velKernel 33 6 20001 0xe562729573bb8fd0

vel_cross_node velKernel 33 7 20001 0x9a35c56ae9a37f59

end NavierStokes.Nonuniqueness.Shifted.Lower
