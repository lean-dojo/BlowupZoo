/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 16 20001 0x84ff27b9f3f612a4

vel_cross_node velKernel 20 17 20001 0xe4f9b11f6fa7ac2b

vel_cross_node velKernel 20 18 20001 0x048b2753add0bbe8

vel_cross_node velKernel 20 19 20001 0xf4ffc5a399be7832

vel_cross_node velKernel 20 20 20001 0xf7d1b6594f8dfb73

vel_cross_node velKernel 20 21 20001 0xedaa6d49781506f6

vel_cross_node velKernel 20 22 20001 0x9b7f1909de17a85b

vel_cross_node velKernel 20 23 20001 0x8960d73f2aec9d61

vel_cross_node velKernel 20 24 20001 0xa8d2ab3cfa691fb0

vel_cross_node velKernel 20 25 20001 0x9984913ea55a09ae

vel_cross_node velKernel 20 26 20001 0x8ff67fb64ed522f2

vel_cross_node velKernel 20 27 20001 0xede6503bee598538

vel_cross_node velKernel 20 28 20001 0x7f4ca16264e8d134

vel_cross_node velKernel 20 29 20001 0xd6c03c708fc07040

vel_cross_node velKernel 20 30 20001 0x77a6f8cbb9af9335

vel_cross_node velKernel 20 31 20001 0xfc88ecc8f92d94bd

end NavierStokes.Nonuniqueness.Shifted.Lower
