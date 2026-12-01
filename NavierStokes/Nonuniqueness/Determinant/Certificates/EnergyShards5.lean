/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node50
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node51
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node52
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node53
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node54
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node55
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node56
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node57
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node58
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node59

/-!
# Energy shards: nodes 50 to 59

The checks of the nodes 50 to 59 (`Certificates/EnergyNodes/Node50` to `Node59`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `50 + i`. -/
def energyShardLitG5 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit50
      else
        energyShardLit51
    else
      if i < 3 then
        energyShardLit52
      else
        if i < 4 then
          energyShardLit53
        else
          energyShardLit54
  else
    if i < 7 then
      if i < 6 then
        energyShardLit55
      else
        energyShardLit56
    else
      if i < 8 then
        energyShardLit57
      else
        if i < 9 then
          energyShardLit58
        else
          energyShardLit59

/-- The scale of the stored sums of node `50 + i`. -/
def energyShardScaleG5 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        357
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

/-- For `i < 10`, the four energy program groups at global node `50 + i`
(nodes `50 ≤ j < 60`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG5 i)` by at most that same scale.
The index `5` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards5_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (50 + i) energyShardR
      (energyShardScaleG5 i) (energyStoredGroup (energyShardLitG5 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard50_check0
    · exact energyShard50_check1
    · exact energyShard50_check2
    · exact energyShard50_check3
  · intro c hc
    interval_cases c
    · exact energyShard51_check0
    · exact energyShard51_check1
    · exact energyShard51_check2
    · exact energyShard51_check3
  · intro c hc
    interval_cases c
    · exact energyShard52_check0
    · exact energyShard52_check1
    · exact energyShard52_check2
    · exact energyShard52_check3
  · intro c hc
    interval_cases c
    · exact energyShard53_check0
    · exact energyShard53_check1
    · exact energyShard53_check2
    · exact energyShard53_check3
  · intro c hc
    interval_cases c
    · exact energyShard54_check0
    · exact energyShard54_check1
    · exact energyShard54_check2
    · exact energyShard54_check3
  · intro c hc
    interval_cases c
    · exact energyShard55_check0
    · exact energyShard55_check1
    · exact energyShard55_check2
    · exact energyShard55_check3
  · intro c hc
    interval_cases c
    · exact energyShard56_check0
    · exact energyShard56_check1
    · exact energyShard56_check2
    · exact energyShard56_check3
  · intro c hc
    interval_cases c
    · exact energyShard57_check0
    · exact energyShard57_check1
    · exact energyShard57_check2
    · exact energyShard57_check3
  · intro c hc
    interval_cases c
    · exact energyShard58_check0
    · exact energyShard58_check1
    · exact energyShard58_check2
    · exact energyShard58_check3
  · intro c hc
    interval_cases c
    · exact energyShard59_check0
    · exact energyShard59_check1
    · exact energyShard59_check2
    · exact energyShard59_check3

end NavierStokes.Nonuniqueness.Determinant
