/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node140
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node141
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node142
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node143
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node144
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node145
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node146
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node147
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node148
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node149

/-!
# Energy shards: nodes 140 to 149

The checks of the nodes 140 to 149 (`Certificates/EnergyNodes/Node140` to `Node149`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342` to `2^344`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `140 + i`. -/
def energyShardLitG14 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit140
      else
        energyShardLit141
    else
      if i < 3 then
        energyShardLit142
      else
        if i < 4 then
          energyShardLit143
        else
          energyShardLit144
  else
    if i < 7 then
      if i < 6 then
        energyShardLit145
      else
        energyShardLit146
    else
      if i < 8 then
        energyShardLit147
      else
        if i < 9 then
          energyShardLit148
        else
          energyShardLit149

/-- The scale of the stored sums of node `140 + i`. -/
def energyShardScaleG14 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        367
      else
        367
    else
      if i < 3 then
        367
      else
        if i < 4 then
          367
        else
          366
  else
    if i < 7 then
      if i < 6 then
        366
      else
        366
    else
      if i < 8 then
        366
      else
        if i < 9 then
          366
        else
          365

/-- The bound of the square sums at node `140 + i`. -/
def energyShardRadG14 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        2 ^ 343
      else
        2 ^ 343
    else
      if i < 3 then
        2 ^ 343
      else
        if i < 4 then
          2 ^ 343
        else
          2 ^ 344
  else
    if i < 7 then
      if i < 6 then
        2 ^ 344
      else
        2 ^ 344
    else
      if i < 8 then
        2 ^ 344
      else
        if i < 9 then
          2 ^ 343
        else
          2 ^ 342

/-- For `i < 10`, the four energy program groups at global node `140 + i`
(nodes `140 ≤ j < 150`) have signed self-Gram values at most `(energyShardRadG14 i)`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG14 i)` by at most that same scale.
The index `14` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards14_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (140 + i) (energyShardRadG14 i)
      (energyShardScaleG14 i) (energyStoredGroup (energyShardLitG14 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard140_check0
    · exact energyShard140_check1
    · exact energyShard140_check2
    · exact energyShard140_check3
  · intro c hc
    interval_cases c
    · exact energyShard141_check0
    · exact energyShard141_check1
    · exact energyShard141_check2
    · exact energyShard141_check3
  · intro c hc
    interval_cases c
    · exact energyShard142_check0
    · exact energyShard142_check1
    · exact energyShard142_check2
    · exact energyShard142_check3
  · intro c hc
    interval_cases c
    · exact energyShard143_check0
    · exact energyShard143_check1
    · exact energyShard143_check2
    · exact energyShard143_check3
  · intro c hc
    interval_cases c
    · exact energyShard144_check0
    · exact energyShard144_check1
    · exact energyShard144_check2
    · exact energyShard144_check3
  · intro c hc
    interval_cases c
    · exact energyShard145_check0
    · exact energyShard145_check1
    · exact energyShard145_check2
    · exact energyShard145_check3
  · intro c hc
    interval_cases c
    · exact energyShard146_check0
    · exact energyShard146_check1
    · exact energyShard146_check2
    · exact energyShard146_check3
  · intro c hc
    interval_cases c
    · exact energyShard147_check0
    · exact energyShard147_check1
    · exact energyShard147_check2
    · exact energyShard147_check3
  · intro c hc
    interval_cases c
    · exact energyShard148_check0
    · exact energyShard148_check1
    · exact energyShard148_check2
    · exact energyShard148_check3
  · intro c hc
    interval_cases c
    · exact energyShard149_check0
    · exact energyShard149_check1
    · exact energyShard149_check2
    · exact energyShard149_check3

end NavierStokes.Nonuniqueness.Determinant
