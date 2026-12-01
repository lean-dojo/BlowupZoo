/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node150
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node151
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node152
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node153
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node154
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node155
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node156
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node157
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node158
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node159

/-!
# Energy shards: nodes 150 to 159

The checks of the nodes 150 to 159 (`Certificates/EnergyNodes/Node150` to `Node159`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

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
        364
    else
      if i < 3 then
        364
      else
        if i < 4 then
          363
        else
          363
  else
    if i < 7 then
      if i < 6 then
        362
      else
        362
    else
      if i < 8 then
        361
      else
        if i < 9 then
          361
        else
          360

/-- For `i < 10`, the four energy program groups at global node `150 + i`
(nodes `150 ≤ j < 160`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG15 i)` by at most that same scale.
The index `15` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards15_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (150 + i) energyShardR
      (energyShardScaleG15 i) (energyStoredGroup (energyShardLitG15 i) c) = true := by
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

end NavierStokes.Nonuniqueness.Determinant
