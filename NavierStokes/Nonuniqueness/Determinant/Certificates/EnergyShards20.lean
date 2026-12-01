/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node200
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node201
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node202
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node203
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node204
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node205
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node206
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node207
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node208
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node209

/-!
# Energy shards: nodes 200 to 209

The checks of the nodes 200 to 209 (`Certificates/EnergyNodes/Node200` to `Node209`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `200 + i`. -/
def energyShardLitG20 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit200
      else
        energyShardLit201
    else
      if i < 3 then
        energyShardLit202
      else
        if i < 4 then
          energyShardLit203
        else
          energyShardLit204
  else
    if i < 7 then
      if i < 6 then
        energyShardLit205
      else
        energyShardLit206
    else
      if i < 8 then
        energyShardLit207
      else
        if i < 9 then
          energyShardLit208
        else
          energyShardLit209

/-- The scale of the stored sums of node `200 + i`. -/
def energyShardScaleG20 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        348
      else
        348
    else
      if i < 3 then
        348
      else
        if i < 4 then
          347
        else
          347
  else
    if i < 7 then
      if i < 6 then
        347
      else
        347
    else
      if i < 8 then
        347
      else
        if i < 9 then
          346
        else
          346

/-- For `i < 10`, the four energy program groups at global node `200 + i`
(nodes `200 ≤ j < 210`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG20 i)` by at most that same scale.
The index `20` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards20_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (200 + i) energyShardR
      (energyShardScaleG20 i) (energyStoredGroup (energyShardLitG20 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard200_check0
    · exact energyShard200_check1
    · exact energyShard200_check2
    · exact energyShard200_check3
  · intro c hc
    interval_cases c
    · exact energyShard201_check0
    · exact energyShard201_check1
    · exact energyShard201_check2
    · exact energyShard201_check3
  · intro c hc
    interval_cases c
    · exact energyShard202_check0
    · exact energyShard202_check1
    · exact energyShard202_check2
    · exact energyShard202_check3
  · intro c hc
    interval_cases c
    · exact energyShard203_check0
    · exact energyShard203_check1
    · exact energyShard203_check2
    · exact energyShard203_check3
  · intro c hc
    interval_cases c
    · exact energyShard204_check0
    · exact energyShard204_check1
    · exact energyShard204_check2
    · exact energyShard204_check3
  · intro c hc
    interval_cases c
    · exact energyShard205_check0
    · exact energyShard205_check1
    · exact energyShard205_check2
    · exact energyShard205_check3
  · intro c hc
    interval_cases c
    · exact energyShard206_check0
    · exact energyShard206_check1
    · exact energyShard206_check2
    · exact energyShard206_check3
  · intro c hc
    interval_cases c
    · exact energyShard207_check0
    · exact energyShard207_check1
    · exact energyShard207_check2
    · exact energyShard207_check3
  · intro c hc
    interval_cases c
    · exact energyShard208_check0
    · exact energyShard208_check1
    · exact energyShard208_check2
    · exact energyShard208_check3
  · intro c hc
    interval_cases c
    · exact energyShard209_check0
    · exact energyShard209_check1
    · exact energyShard209_check2
    · exact energyShard209_check3

end NavierStokes.Nonuniqueness.Determinant
