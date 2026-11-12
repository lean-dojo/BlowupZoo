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
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 24 20001 0x7fc3ba73c1c20946

vel_cross_node velKernel 6 25 20001 0xe2249e802c0134c6

vel_cross_node velKernel 6 26 20001 0x407b8c1a359bac89

vel_cross_node velKernel 6 27 20001 0x86856fa024a76851

vel_cross_node velKernel 6 28 20001 0x9823d75baf7d6b9a

vel_cross_node velKernel 6 29 20001 0x7c7e9ad382e69cd2

vel_cross_node velKernel 6 30 20001 0xc68d60718dd29126

vel_cross_node velKernel 6 31 20001 0x94136220b8d2e35a

end NavierStokes.Nonuniqueness.Shifted.Lower
