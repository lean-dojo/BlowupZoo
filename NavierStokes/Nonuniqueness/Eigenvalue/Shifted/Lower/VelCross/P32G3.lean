/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 32 24 20001 0x25904984495aba11

vel_cross_node velKernel 32 25 20001 0x55bfadc03a7578ab

vel_cross_node velKernel 32 26 20001 0xece3e3ad4ea39e9a

vel_cross_node velKernel 32 27 20001 0x5466854dabc7354f

vel_cross_node velKernel 32 28 20001 0xa8c5265025d1b836

vel_cross_node velKernel 32 29 20001 0x86df041aa14cd904

vel_cross_node velKernel 32 30 20001 0x0055433f19891fb9

vel_cross_node velKernel 32 31 20001 0x2964dc2a1e5a0eca

end NavierStokes.Nonuniqueness.Shifted.Lower
