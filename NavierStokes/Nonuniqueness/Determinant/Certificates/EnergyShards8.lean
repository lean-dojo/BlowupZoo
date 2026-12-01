/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node80
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node81
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node82
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node83
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node84
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node85
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node86
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node87
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node88
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node89

/-!
# Energy shards: nodes 80 to 89

The checks of the nodes 80 to 89 (`Certificates/EnergyNodes/Node80` to `Node89`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `80 + i`. -/
def energyShardLitG8 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit80
      else
        energyShardLit81
    else
      if i < 3 then
        energyShardLit82
      else
        if i < 4 then
          energyShardLit83
        else
          energyShardLit84
  else
    if i < 7 then
      if i < 6 then
        energyShardLit85
      else
        energyShardLit86
    else
      if i < 8 then
        energyShardLit87
      else
        if i < 9 then
          energyShardLit88
        else
          energyShardLit89

/-- The scale of the stored sums of node `80 + i`. -/
def energyShardScaleG8 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        358
      else
        358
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

/-- For `i < 10`, the four energy program groups at global node `80 + i`
(nodes `80 ≤ j < 90`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG8 i)` by at most that same scale.
The index `8` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards8_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (80 + i) energyShardR
      (energyShardScaleG8 i) (energyStoredGroup (energyShardLitG8 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard80_check0
    · exact energyShard80_check1
    · exact energyShard80_check2
    · exact energyShard80_check3
  · intro c hc
    interval_cases c
    · exact energyShard81_check0
    · exact energyShard81_check1
    · exact energyShard81_check2
    · exact energyShard81_check3
  · intro c hc
    interval_cases c
    · exact energyShard82_check0
    · exact energyShard82_check1
    · exact energyShard82_check2
    · exact energyShard82_check3
  · intro c hc
    interval_cases c
    · exact energyShard83_check0
    · exact energyShard83_check1
    · exact energyShard83_check2
    · exact energyShard83_check3
  · intro c hc
    interval_cases c
    · exact energyShard84_check0
    · exact energyShard84_check1
    · exact energyShard84_check2
    · exact energyShard84_check3
  · intro c hc
    interval_cases c
    · exact energyShard85_check0
    · exact energyShard85_check1
    · exact energyShard85_check2
    · exact energyShard85_check3
  · intro c hc
    interval_cases c
    · exact energyShard86_check0
    · exact energyShard86_check1
    · exact energyShard86_check2
    · exact energyShard86_check3
  · intro c hc
    interval_cases c
    · exact energyShard87_check0
    · exact energyShard87_check1
    · exact energyShard87_check2
    · exact energyShard87_check3
  · intro c hc
    interval_cases c
    · exact energyShard88_check0
    · exact energyShard88_check1
    · exact energyShard88_check2
    · exact energyShard88_check3
  · intro c hc
    interval_cases c
    · exact energyShard89_check0
    · exact energyShard89_check1
    · exact energyShard89_check2
    · exact energyShard89_check3

end NavierStokes.Nonuniqueness.Determinant
