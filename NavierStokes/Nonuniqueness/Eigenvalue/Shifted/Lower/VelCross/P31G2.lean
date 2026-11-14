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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 16 20001 0x55db98ffd526bfed

vel_cross_node velKernel 31 17 20001 0x8ba014eac0ec0aa2

vel_cross_node velKernel 31 18 20001 0x6832d33bc54b1b31

vel_cross_node velKernel 31 19 20001 0xd289b1f28afd3371

vel_cross_node velKernel 31 20 20001 0xfa29f64b999c85c4

vel_cross_node velKernel 31 21 20001 0xdb73ef79dac5ae7e

vel_cross_node velKernel 31 22 20001 0x8b7aec5d1cbc3da2

vel_cross_node velKernel 31 23 20001 0x4362ae4462c4347b

end NavierStokes.Nonuniqueness.Shifted.Lower
