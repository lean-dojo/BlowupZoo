/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node120
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node121
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node122
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node123
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node124
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node125
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node126
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node127
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node128
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node129

/-!
# Energy shards of the upper family: nodes 120 to 129

The checks of the nodes 120 to 129 (`EnergyNodes.Node120` to `Node129`, four kernel checks each) in
one statement: at each node the weighted Gram values of every pair of shifted fields of the upper
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `120 + i`. -/
def energyShardLitG12 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit120
      else
        energyShardLit121
    else
      if i < 3 then
        energyShardLit122
      else
        if i < 4 then
          energyShardLit123
        else
          energyShardLit124
  else
    if i < 7 then
      if i < 6 then
        energyShardLit125
      else
        energyShardLit126
    else
      if i < 8 then
        energyShardLit127
      else
        if i < 9 then
          energyShardLit128
        else
          energyShardLit129

/-- The scale of the stored sums of node `120 + i`. -/
def energyShardScaleG12 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        362
      else
        362
    else
      if i < 3 then
        362
      else
        if i < 4 then
          363
        else
          363
  else
    if i < 7 then
      if i < 6 then
        364
      else
        364
    else
      if i < 8 then
        364
      else
        if i < 9 then
          365
        else
          365

/-- The checks of the nodes `120` to `129`. -/
theorem energyShards12_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (120 + i)
      energyShardR (energyShardScaleG12 i)
      (energyStoredGroup (energyShardLitG12 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard120_check0
    · exact energyShard120_check1
    · exact energyShard120_check2
    · exact energyShard120_check3
  · intro c hc
    interval_cases c
    · exact energyShard121_check0
    · exact energyShard121_check1
    · exact energyShard121_check2
    · exact energyShard121_check3
  · intro c hc
    interval_cases c
    · exact energyShard122_check0
    · exact energyShard122_check1
    · exact energyShard122_check2
    · exact energyShard122_check3
  · intro c hc
    interval_cases c
    · exact energyShard123_check0
    · exact energyShard123_check1
    · exact energyShard123_check2
    · exact energyShard123_check3
  · intro c hc
    interval_cases c
    · exact energyShard124_check0
    · exact energyShard124_check1
    · exact energyShard124_check2
    · exact energyShard124_check3
  · intro c hc
    interval_cases c
    · exact energyShard125_check0
    · exact energyShard125_check1
    · exact energyShard125_check2
    · exact energyShard125_check3
  · intro c hc
    interval_cases c
    · exact energyShard126_check0
    · exact energyShard126_check1
    · exact energyShard126_check2
    · exact energyShard126_check3
  · intro c hc
    interval_cases c
    · exact energyShard127_check0
    · exact energyShard127_check1
    · exact energyShard127_check2
    · exact energyShard127_check3
  · intro c hc
    interval_cases c
    · exact energyShard128_check0
    · exact energyShard128_check1
    · exact energyShard128_check2
    · exact energyShard128_check3
  · intro c hc
    interval_cases c
    · exact energyShard129_check0
    · exact energyShard129_check1
    · exact energyShard129_check2
    · exact energyShard129_check3

end NavierStokes.Nonuniqueness.Shifted.Upper
