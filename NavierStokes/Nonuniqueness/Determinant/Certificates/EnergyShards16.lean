/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node160
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node161
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node162
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node163
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node164
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node165
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node166
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node167
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node168
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node169

/-!
# Energy shards: nodes 160 to 169

The checks of the nodes 160 to 169 (`Certificates/EnergyNodes/Node160` to `Node169`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `160 + i`. -/
def energyShardLitG16 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit160
      else
        energyShardLit161
    else
      if i < 3 then
        energyShardLit162
      else
        if i < 4 then
          energyShardLit163
        else
          energyShardLit164
  else
    if i < 7 then
      if i < 6 then
        energyShardLit165
      else
        energyShardLit166
    else
      if i < 8 then
        energyShardLit167
      else
        if i < 9 then
          energyShardLit168
        else
          energyShardLit169

/-- The scale of the stored sums of node `160 + i`. -/
def energyShardScaleG16 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        360
      else
        359
    else
      if i < 3 then
        359
      else
        if i < 4 then
          359
        else
          358
  else
    if i < 7 then
      if i < 6 then
        358
      else
        357
    else
      if i < 8 then
        357
      else
        if i < 9 then
          357
        else
          356

/-- For `i < 10`, the four energy program groups at global node `160 + i`
(nodes `160 ≤ j < 170`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG16 i)` by at most that same scale.
The index `16` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards16_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (160 + i) energyShardR
      (energyShardScaleG16 i) (energyStoredGroup (energyShardLitG16 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard160_check0
    · exact energyShard160_check1
    · exact energyShard160_check2
    · exact energyShard160_check3
  · intro c hc
    interval_cases c
    · exact energyShard161_check0
    · exact energyShard161_check1
    · exact energyShard161_check2
    · exact energyShard161_check3
  · intro c hc
    interval_cases c
    · exact energyShard162_check0
    · exact energyShard162_check1
    · exact energyShard162_check2
    · exact energyShard162_check3
  · intro c hc
    interval_cases c
    · exact energyShard163_check0
    · exact energyShard163_check1
    · exact energyShard163_check2
    · exact energyShard163_check3
  · intro c hc
    interval_cases c
    · exact energyShard164_check0
    · exact energyShard164_check1
    · exact energyShard164_check2
    · exact energyShard164_check3
  · intro c hc
    interval_cases c
    · exact energyShard165_check0
    · exact energyShard165_check1
    · exact energyShard165_check2
    · exact energyShard165_check3
  · intro c hc
    interval_cases c
    · exact energyShard166_check0
    · exact energyShard166_check1
    · exact energyShard166_check2
    · exact energyShard166_check3
  · intro c hc
    interval_cases c
    · exact energyShard167_check0
    · exact energyShard167_check1
    · exact energyShard167_check2
    · exact energyShard167_check3
  · intro c hc
    interval_cases c
    · exact energyShard168_check0
    · exact energyShard168_check1
    · exact energyShard168_check2
    · exact energyShard168_check3
  · intro c hc
    interval_cases c
    · exact energyShard169_check0
    · exact energyShard169_check1
    · exact energyShard169_check2
    · exact energyShard169_check3

end NavierStokes.Nonuniqueness.Determinant
