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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 35 0 20001 0xe3d3296f9fed75a3

vel_cross_node velKernel 35 1 20001 0xc41ffe45e22b993d

vel_cross_node velKernel 35 2 20001 0x6f309fb25922bc7b

vel_cross_node velKernel 35 3 20001 0x40968a254c4e5adf

vel_cross_node velKernel 35 4 20001 0xbcb8f46b43eeffbd

vel_cross_node velKernel 35 5 20001 0xfbadc0fbfeab429b

vel_cross_node velKernel 35 6 20001 0xc2e5c623581eb01a

vel_cross_node velKernel 35 7 20001 0xe6d13c5cb563a5ba

end NavierStokes.Nonuniqueness.Shifted.Lower
