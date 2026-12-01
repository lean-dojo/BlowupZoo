/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node60
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node61
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node62
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node63
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node64
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node65
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node66
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node67
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node68
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node69

/-!
# Energy shards: nodes 60 to 69

The checks of the nodes 60 to 69 (`Certificates/EnergyNodes/Node60` to `Node69`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `60 + i`. -/
def energyShardLitG6 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit60
      else
        energyShardLit61
    else
      if i < 3 then
        energyShardLit62
      else
        if i < 4 then
          energyShardLit63
        else
          energyShardLit64
  else
    if i < 7 then
      if i < 6 then
        energyShardLit65
      else
        energyShardLit66
    else
      if i < 8 then
        energyShardLit67
      else
        if i < 9 then
          energyShardLit68
        else
          energyShardLit69

/-- The scale of the stored sums of node `60 + i`. -/
def energyShardScaleG6 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        358
      else
        358
    else
      if i < 3 then
        358
      else
        if i < 4 then
          358
        else
          358
  else
    if i < 7 then
      if i < 6 then
        358
      else
        358
    else
      if i < 8 then
        358
      else
        if i < 9 then
          358
        else
          358

/-- For `i < 10`, the four energy program groups at global node `60 + i`
(nodes `60 ≤ j < 70`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG6 i)` by at most that same scale.
The index `6` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards6_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (60 + i) energyShardR
      (energyShardScaleG6 i) (energyStoredGroup (energyShardLitG6 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard60_check0
    · exact energyShard60_check1
    · exact energyShard60_check2
    · exact energyShard60_check3
  · intro c hc
    interval_cases c
    · exact energyShard61_check0
    · exact energyShard61_check1
    · exact energyShard61_check2
    · exact energyShard61_check3
  · intro c hc
    interval_cases c
    · exact energyShard62_check0
    · exact energyShard62_check1
    · exact energyShard62_check2
    · exact energyShard62_check3
  · intro c hc
    interval_cases c
    · exact energyShard63_check0
    · exact energyShard63_check1
    · exact energyShard63_check2
    · exact energyShard63_check3
  · intro c hc
    interval_cases c
    · exact energyShard64_check0
    · exact energyShard64_check1
    · exact energyShard64_check2
    · exact energyShard64_check3
  · intro c hc
    interval_cases c
    · exact energyShard65_check0
    · exact energyShard65_check1
    · exact energyShard65_check2
    · exact energyShard65_check3
  · intro c hc
    interval_cases c
    · exact energyShard66_check0
    · exact energyShard66_check1
    · exact energyShard66_check2
    · exact energyShard66_check3
  · intro c hc
    interval_cases c
    · exact energyShard67_check0
    · exact energyShard67_check1
    · exact energyShard67_check2
    · exact energyShard67_check3
  · intro c hc
    interval_cases c
    · exact energyShard68_check0
    · exact energyShard68_check1
    · exact energyShard68_check2
    · exact energyShard68_check3
  · intro c hc
    interval_cases c
    · exact energyShard69_check0
    · exact energyShard69_check1
    · exact energyShard69_check2
    · exact energyShard69_check3

end NavierStokes.Nonuniqueness.Determinant
