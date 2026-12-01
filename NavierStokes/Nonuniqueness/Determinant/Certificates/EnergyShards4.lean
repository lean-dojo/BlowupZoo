/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node40
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node41
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node42
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node43
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node44
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node45
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node46
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node47
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node48
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node49

/-!
# Energy shards: nodes 40 to 49

The checks of the nodes 40 to 49 (`Certificates/EnergyNodes/Node40` to `Node49`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `40 + i`. -/
def energyShardLitG4 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit40
      else
        energyShardLit41
    else
      if i < 3 then
        energyShardLit42
      else
        if i < 4 then
          energyShardLit43
        else
          energyShardLit44
  else
    if i < 7 then
      if i < 6 then
        energyShardLit45
      else
        energyShardLit46
    else
      if i < 8 then
        energyShardLit47
      else
        if i < 9 then
          energyShardLit48
        else
          energyShardLit49

/-- The scale of the stored sums of node `40 + i`. -/
def energyShardScaleG4 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        357
      else
        357
    else
      if i < 3 then
        357
      else
        if i < 4 then
          357
        else
          357
  else
    if i < 7 then
      if i < 6 then
        357
      else
        357
    else
      if i < 8 then
        357
      else
        if i < 9 then
          357
        else
          357

/-- For `i < 10`, the four energy program groups at global node `40 + i`
(nodes `40 ≤ j < 50`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG4 i)` by at most that same scale.
The index `4` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards4_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (40 + i) energyShardR
      (energyShardScaleG4 i) (energyStoredGroup (energyShardLitG4 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard40_check0
    · exact energyShard40_check1
    · exact energyShard40_check2
    · exact energyShard40_check3
  · intro c hc
    interval_cases c
    · exact energyShard41_check0
    · exact energyShard41_check1
    · exact energyShard41_check2
    · exact energyShard41_check3
  · intro c hc
    interval_cases c
    · exact energyShard42_check0
    · exact energyShard42_check1
    · exact energyShard42_check2
    · exact energyShard42_check3
  · intro c hc
    interval_cases c
    · exact energyShard43_check0
    · exact energyShard43_check1
    · exact energyShard43_check2
    · exact energyShard43_check3
  · intro c hc
    interval_cases c
    · exact energyShard44_check0
    · exact energyShard44_check1
    · exact energyShard44_check2
    · exact energyShard44_check3
  · intro c hc
    interval_cases c
    · exact energyShard45_check0
    · exact energyShard45_check1
    · exact energyShard45_check2
    · exact energyShard45_check3
  · intro c hc
    interval_cases c
    · exact energyShard46_check0
    · exact energyShard46_check1
    · exact energyShard46_check2
    · exact energyShard46_check3
  · intro c hc
    interval_cases c
    · exact energyShard47_check0
    · exact energyShard47_check1
    · exact energyShard47_check2
    · exact energyShard47_check3
  · intro c hc
    interval_cases c
    · exact energyShard48_check0
    · exact energyShard48_check1
    · exact energyShard48_check2
    · exact energyShard48_check3
  · intro c hc
    interval_cases c
    · exact energyShard49_check0
    · exact energyShard49_check1
    · exact energyShard49_check2
    · exact energyShard49_check3

end NavierStokes.Nonuniqueness.Determinant
