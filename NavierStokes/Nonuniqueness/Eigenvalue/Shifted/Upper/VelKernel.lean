/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.VelKernel
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData

/-!
# The kernel of the ball cross integrals of the upper family

`velKernel` is the residual kernel of the route with the energy data rows of the upper family in
its sources `0`, `1`, `2` (`velKernelOf energyDataTable velSums`), with the sums of the rows
computed during elaboration (`velSums`, checked in
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelData`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics

/-- The sum of the data rows of source `0`. -/
def velSum0 : ℕ := computed_nat% (listRowSum (velRows energyDataTable 0))

/-- The sum of the data rows of source `1`. -/
def velSum1 : ℕ := computed_nat% (listRowSum (velRows energyDataTable 1))

/-- The sum of the data rows of source `2`. -/
def velSum2 : ℕ := computed_nat% (listRowSum (velRows energyDataTable 2))

/-- The sums of the data rows of the sources. -/
def velSums (src : ℕ) : ℕ := cond (Nat.beq src 0) velSum0 (cond (Nat.beq src 1) velSum1 velSum2)

/-- The kernel of the ball cross integrals of the family. -/
def velKernel : Determinant.ResidualKernel := velKernelOf energyDataTable velSums

end NavierStokes.Nonuniqueness.Shifted.Upper
