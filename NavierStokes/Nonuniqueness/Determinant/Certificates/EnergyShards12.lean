/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node120
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node121
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node122
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node123
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node124
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node125
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node126
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node127
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node128
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node129

/-!
# Energy shards: nodes 120 to 129

The checks of the nodes 120 to 129 (`Certificates/EnergyNodes/Node120` to `Node129`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `120 + i`. -/
def energyShardLitG12 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit120
      else
        energyShardLit121
    else
      if i < 3 then
        energyShardLit122
      else
        if i < 4 then
          energyShardLit123
        else
          energyShardLit124
  else
    if i < 7 then
      if i < 6 then
        energyShardLit125
      else
        energyShardLit126
    else
      if i < 8 then
        energyShardLit127
      else
        if i < 9 then
          energyShardLit128
        else
          energyShardLit129

/-- The scale of the stored sums of node `120 + i`. -/
def energyShardScaleG12 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        361
      else
        362
    else
      if i < 3 then
        362
      else
        if i < 4 then
          362
        else
          362
  else
    if i < 7 then
      if i < 6 then
        362
      else
        363
    else
      if i < 8 then
        363
      else
        if i < 9 then
          363
        else
          364

/-- For `i < 10`, the four energy program groups at global node `120 + i`
(nodes `120 ≤ j < 130`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG12 i)` by at most that same scale.
The index `12` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards12_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (120 + i) energyShardR
      (energyShardScaleG12 i) (energyStoredGroup (energyShardLitG12 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard120_check0
    · exact energyShard120_check1
    · exact energyShard120_check2
    · exact energyShard120_check3
  · intro c hc
    interval_cases c
    · exact energyShard121_check0
    · exact energyShard121_check1
    · exact energyShard121_check2
    · exact energyShard121_check3
  · intro c hc
    interval_cases c
    · exact energyShard122_check0
    · exact energyShard122_check1
    · exact energyShard122_check2
    · exact energyShard122_check3
  · intro c hc
    interval_cases c
    · exact energyShard123_check0
    · exact energyShard123_check1
    · exact energyShard123_check2
    · exact energyShard123_check3
  · intro c hc
    interval_cases c
    · exact energyShard124_check0
    · exact energyShard124_check1
    · exact energyShard124_check2
    · exact energyShard124_check3
  · intro c hc
    interval_cases c
    · exact energyShard125_check0
    · exact energyShard125_check1
    · exact energyShard125_check2
    · exact energyShard125_check3
  · intro c hc
    interval_cases c
    · exact energyShard126_check0
    · exact energyShard126_check1
    · exact energyShard126_check2
    · exact energyShard126_check3
  · intro c hc
    interval_cases c
    · exact energyShard127_check0
    · exact energyShard127_check1
    · exact energyShard127_check2
    · exact energyShard127_check3
  · intro c hc
    interval_cases c
    · exact energyShard128_check0
    · exact energyShard128_check1
    · exact energyShard128_check2
    · exact energyShard128_check3
  · intro c hc
    interval_cases c
    · exact energyShard129_check0
    · exact energyShard129_check1
    · exact energyShard129_check2
    · exact energyShard129_check3

end NavierStokes.Nonuniqueness.Determinant
