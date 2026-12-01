/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node150
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node151
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node152
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node153
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node154
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node155
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node156
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node157
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node158
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyNodes.Node159

/-!
# Energy shards of the lower family: nodes 150 to 159

The checks of the nodes 150 to 159 (`EnergyNodes.Node150` to `Node159`, four kernel checks each) in
one statement: at each node the weighted Gram values of every pair of shifted fields of the lower
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342` to `2^343`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Determinant

/-- The stored sums of node `150 + i`. -/
def energyShardLitG15 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit150
      else
        energyShardLit151
    else
      if i < 3 then
        energyShardLit152
      else
        if i < 4 then
          energyShardLit153
        else
          energyShardLit154
  else
    if i < 7 then
      if i < 6 then
        energyShardLit155
      else
        energyShardLit156
    else
      if i < 8 then
        energyShardLit157
      else
        if i < 9 then
          energyShardLit158
        else
          energyShardLit159

/-- The scale of the stored sums of node `150 + i`. -/
def energyShardScaleG15 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        365
      else
        365
    else
      if i < 3 then
        364
      else
        if i < 4 then
          364
        else
          363
  else
    if i < 7 then
      if i < 6 then
        363
      else
        362
    else
      if i < 8 then
        362
      else
        if i < 9 then
          361
        else
          361

/-- The bound of the square sums at node `150 + i`. -/
def energyShardRadG15 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        2 ^ 343
      else
        2 ^ 342
    else
      if i < 3 then
        2 ^ 342
      else
        if i < 4 then
          2 ^ 342
        else
          2 ^ 342
  else
    if i < 7 then
      if i < 6 then
        2 ^ 342
      else
        2 ^ 342
    else
      if i < 8 then
        2 ^ 342
      else
        if i < 9 then
          2 ^ 342
        else
          2 ^ 342

/-- The checks of the nodes `150` to `159`. -/
theorem energyShards15_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (150 + i)
      (energyShardRadG15 i) (energyShardScaleG15 i)
      (energyStoredGroup (energyShardLitG15 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard150_check0
    · exact energyShard150_check1
    · exact energyShard150_check2
    · exact energyShard150_check3
  · intro c hc
    interval_cases c
    · exact energyShard151_check0
    · exact energyShard151_check1
    · exact energyShard151_check2
    · exact energyShard151_check3
  · intro c hc
    interval_cases c
    · exact energyShard152_check0
    · exact energyShard152_check1
    · exact energyShard152_check2
    · exact energyShard152_check3
  · intro c hc
    interval_cases c
    · exact energyShard153_check0
    · exact energyShard153_check1
    · exact energyShard153_check2
    · exact energyShard153_check3
  · intro c hc
    interval_cases c
    · exact energyShard154_check0
    · exact energyShard154_check1
    · exact energyShard154_check2
    · exact energyShard154_check3
  · intro c hc
    interval_cases c
    · exact energyShard155_check0
    · exact energyShard155_check1
    · exact energyShard155_check2
    · exact energyShard155_check3
  · intro c hc
    interval_cases c
    · exact energyShard156_check0
    · exact energyShard156_check1
    · exact energyShard156_check2
    · exact energyShard156_check3
  · intro c hc
    interval_cases c
    · exact energyShard157_check0
    · exact energyShard157_check1
    · exact energyShard157_check2
    · exact energyShard157_check3
  · intro c hc
    interval_cases c
    · exact energyShard158_check0
    · exact energyShard158_check1
    · exact energyShard158_check2
    · exact energyShard158_check3
  · intro c hc
    interval_cases c
    · exact energyShard159_check0
    · exact energyShard159_check1
    · exact energyShard159_check2
    · exact energyShard159_check3

end NavierStokes.Nonuniqueness.Shifted.Lower
