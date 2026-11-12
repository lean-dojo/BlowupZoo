/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 8 20001 0x1334671b9f63f38c

vel_cross_node velKernel 7 9 20001 0x1c65c89f76ed11af

vel_cross_node velKernel 7 10 20001 0x121cd577f44b2b41

vel_cross_node velKernel 7 11 20001 0x7f601e6ac16915d8

vel_cross_node velKernel 7 12 20001 0xecca7fa19bb865ab

vel_cross_node velKernel 7 13 20001 0xaf974d0ebc357fef

vel_cross_node velKernel 7 14 20001 0x9d01e89c2dccb5c0

vel_cross_node velKernel 7 15 20001 0x2ef78e215a1f584c

end NavierStokes.Nonuniqueness.Shifted.Lower
