/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node170
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node171
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node172
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node173
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node174
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node175
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node176
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node177
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node178
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node179

/-!
# Energy shards: nodes 170 to 179

The checks of the nodes 170 to 179 (`Certificates/EnergyNodes/Node170` to `Node179`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `170 + i`. -/
def energyShardLitG17 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit170
      else
        energyShardLit171
    else
      if i < 3 then
        energyShardLit172
      else
        if i < 4 then
          energyShardLit173
        else
          energyShardLit174
  else
    if i < 7 then
      if i < 6 then
        energyShardLit175
      else
        energyShardLit176
    else
      if i < 8 then
        energyShardLit177
      else
        if i < 9 then
          energyShardLit178
        else
          energyShardLit179

/-- The scale of the stored sums of node `170 + i`. -/
def energyShardScaleG17 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        356
      else
        356
    else
      if i < 3 then
        355
      else
        if i < 4 then
          355
        else
          355
  else
    if i < 7 then
      if i < 6 then
        354
      else
        354
    else
      if i < 8 then
        354
      else
        if i < 9 then
          353
        else
          353

/-- For `i < 10`, the four energy program groups at global node `170 + i`
(nodes `170 ≤ j < 180`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG17 i)` by at most that same scale.
The index `17` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards17_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (170 + i) energyShardR
      (energyShardScaleG17 i) (energyStoredGroup (energyShardLitG17 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard170_check0
    · exact energyShard170_check1
    · exact energyShard170_check2
    · exact energyShard170_check3
  · intro c hc
    interval_cases c
    · exact energyShard171_check0
    · exact energyShard171_check1
    · exact energyShard171_check2
    · exact energyShard171_check3
  · intro c hc
    interval_cases c
    · exact energyShard172_check0
    · exact energyShard172_check1
    · exact energyShard172_check2
    · exact energyShard172_check3
  · intro c hc
    interval_cases c
    · exact energyShard173_check0
    · exact energyShard173_check1
    · exact energyShard173_check2
    · exact energyShard173_check3
  · intro c hc
    interval_cases c
    · exact energyShard174_check0
    · exact energyShard174_check1
    · exact energyShard174_check2
    · exact energyShard174_check3
  · intro c hc
    interval_cases c
    · exact energyShard175_check0
    · exact energyShard175_check1
    · exact energyShard175_check2
    · exact energyShard175_check3
  · intro c hc
    interval_cases c
    · exact energyShard176_check0
    · exact energyShard176_check1
    · exact energyShard176_check2
    · exact energyShard176_check3
  · intro c hc
    interval_cases c
    · exact energyShard177_check0
    · exact energyShard177_check1
    · exact energyShard177_check2
    · exact energyShard177_check3
  · intro c hc
    interval_cases c
    · exact energyShard178_check0
    · exact energyShard178_check1
    · exact energyShard178_check2
    · exact energyShard178_check3
  · intro c hc
    interval_cases c
    · exact energyShard179_check0
    · exact energyShard179_check1
    · exact energyShard179_check2
    · exact energyShard179_check3

end NavierStokes.Nonuniqueness.Determinant
