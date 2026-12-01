/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node300
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node301
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node302
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node303
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node304

/-!
# Energy shards of the upper family: nodes 300 to 304

The checks of the nodes 300 to 304 (`EnergyNodes.Node300` to `Node304`, four kernel checks each) in
one statement: at each node the weighted Gram values of every pair of shifted fields of the upper
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `300 + i`. -/
def energyShardLitG30 (i : ℕ) : ℕ :=
  if i < 2 then
    if i < 1 then
      energyShardLit300
    else
      energyShardLit301
  else
    if i < 3 then
      energyShardLit302
    else
      if i < 4 then
        energyShardLit303
      else
        energyShardLit304

/-- The scale of the stored sums of node `300 + i`. -/
def energyShardScaleG30 (i : ℕ) : ℕ :=
  if i < 2 then
    if i < 1 then
      322
    else
      321
  else
    if i < 3 then
      320
    else
      if i < 4 then
        318
      else
        315

/-- The checks of the nodes `300` to `304`. -/
theorem energyShards30_check {i : ℕ} (hi : i < 5) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (300 + i)
      energyShardR (energyShardScaleG30 i)
      (energyStoredGroup (energyShardLitG30 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard300_check0
    · exact energyShard300_check1
    · exact energyShard300_check2
    · exact energyShard300_check3
  · intro c hc
    interval_cases c
    · exact energyShard301_check0
    · exact energyShard301_check1
    · exact energyShard301_check2
    · exact energyShard301_check3
  · intro c hc
    interval_cases c
    · exact energyShard302_check0
    · exact energyShard302_check1
    · exact energyShard302_check2
    · exact energyShard302_check3
  · intro c hc
    interval_cases c
    · exact energyShard303_check0
    · exact energyShard303_check1
    · exact energyShard303_check2
    · exact energyShard303_check3
  · intro c hc
    interval_cases c
    · exact energyShard304_check0
    · exact energyShard304_check1
    · exact energyShard304_check2
    · exact energyShard304_check3

end NavierStokes.Nonuniqueness.Shifted.Upper
