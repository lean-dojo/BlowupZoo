/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node90
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node91
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node92
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node93
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node94
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node95
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node96
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node97
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node98
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node99

/-!
# Energy shards: nodes 90 to 99

The checks of the nodes 90 to 99 (`Certificates/EnergyNodes/Node90` to `Node99`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `90 + i`. -/
def energyShardLitG9 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit90
      else
        energyShardLit91
    else
      if i < 3 then
        energyShardLit92
      else
        if i < 4 then
          energyShardLit93
        else
          energyShardLit94
  else
    if i < 7 then
      if i < 6 then
        energyShardLit95
      else
        energyShardLit96
    else
      if i < 8 then
        energyShardLit97
      else
        if i < 9 then
          energyShardLit98
        else
          energyShardLit99

/-- The scale of the stored sums of node `90 + i`. -/
def energyShardScaleG9 (i : ℕ) : ℕ :=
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

/-- For `i < 10`, the four energy program groups at global node `90 + i`
(nodes `90 ≤ j < 100`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG9 i)` by at most that same scale.
The index `9` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards9_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (90 + i) energyShardR
      (energyShardScaleG9 i) (energyStoredGroup (energyShardLitG9 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard90_check0
    · exact energyShard90_check1
    · exact energyShard90_check2
    · exact energyShard90_check3
  · intro c hc
    interval_cases c
    · exact energyShard91_check0
    · exact energyShard91_check1
    · exact energyShard91_check2
    · exact energyShard91_check3
  · intro c hc
    interval_cases c
    · exact energyShard92_check0
    · exact energyShard92_check1
    · exact energyShard92_check2
    · exact energyShard92_check3
  · intro c hc
    interval_cases c
    · exact energyShard93_check0
    · exact energyShard93_check1
    · exact energyShard93_check2
    · exact energyShard93_check3
  · intro c hc
    interval_cases c
    · exact energyShard94_check0
    · exact energyShard94_check1
    · exact energyShard94_check2
    · exact energyShard94_check3
  · intro c hc
    interval_cases c
    · exact energyShard95_check0
    · exact energyShard95_check1
    · exact energyShard95_check2
    · exact energyShard95_check3
  · intro c hc
    interval_cases c
    · exact energyShard96_check0
    · exact energyShard96_check1
    · exact energyShard96_check2
    · exact energyShard96_check3
  · intro c hc
    interval_cases c
    · exact energyShard97_check0
    · exact energyShard97_check1
    · exact energyShard97_check2
    · exact energyShard97_check3
  · intro c hc
    interval_cases c
    · exact energyShard98_check0
    · exact energyShard98_check1
    · exact energyShard98_check2
    · exact energyShard98_check3
  · intro c hc
    interval_cases c
    · exact energyShard99_check0
    · exact energyShard99_check1
    · exact energyShard99_check2
    · exact energyShard99_check3

end NavierStokes.Nonuniqueness.Determinant
