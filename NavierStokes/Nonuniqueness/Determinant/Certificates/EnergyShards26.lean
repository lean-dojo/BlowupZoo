/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node260
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node261
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node262
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node263
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node264
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node265
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node266
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node267
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node268
public import NavierStokes.Nonuniqueness.Determinant.Certificates.EnergyNodes.Node269

/-!
# Energy shards: nodes 260 to 269

The checks of the nodes 260 to 269 (`Certificates/EnergyNodes/Node260` to `Node269`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most `2^342`. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored sums of node `260 + i`. -/
def energyShardLitG26 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit260
      else
        energyShardLit261
    else
      if i < 3 then
        energyShardLit262
      else
        if i < 4 then
          energyShardLit263
        else
          energyShardLit264
  else
    if i < 7 then
      if i < 6 then
        energyShardLit265
      else
        energyShardLit266
    else
      if i < 8 then
        energyShardLit267
      else
        if i < 9 then
          energyShardLit268
        else
          energyShardLit269

/-- The scale of the stored sums of node `260 + i`. -/
def energyShardScaleG26 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        336
      else
        336
    else
      if i < 3 then
        335
      else
        if i < 4 then
          335
        else
          335
  else
    if i < 7 then
      if i < 6 then
        335
      else
        334
    else
      if i < 8 then
        334
      else
        if i < 9 then
          334
        else
          334

/-- For `i < 10`, the four energy program groups at global node `260 + i`
(nodes `260 ≤ j < 270`) have signed self-Gram values at most `energyShardR`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG26 i)` by at most that same scale.
The index `26` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards26_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) (260 + i) energyShardR
      (energyShardScaleG26 i) (energyStoredGroup (energyShardLitG26 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard260_check0
    · exact energyShard260_check1
    · exact energyShard260_check2
    · exact energyShard260_check3
  · intro c hc
    interval_cases c
    · exact energyShard261_check0
    · exact energyShard261_check1
    · exact energyShard261_check2
    · exact energyShard261_check3
  · intro c hc
    interval_cases c
    · exact energyShard262_check0
    · exact energyShard262_check1
    · exact energyShard262_check2
    · exact energyShard262_check3
  · intro c hc
    interval_cases c
    · exact energyShard263_check0
    · exact energyShard263_check1
    · exact energyShard263_check2
    · exact energyShard263_check3
  · intro c hc
    interval_cases c
    · exact energyShard264_check0
    · exact energyShard264_check1
    · exact energyShard264_check2
    · exact energyShard264_check3
  · intro c hc
    interval_cases c
    · exact energyShard265_check0
    · exact energyShard265_check1
    · exact energyShard265_check2
    · exact energyShard265_check3
  · intro c hc
    interval_cases c
    · exact energyShard266_check0
    · exact energyShard266_check1
    · exact energyShard266_check2
    · exact energyShard266_check3
  · intro c hc
    interval_cases c
    · exact energyShard267_check0
    · exact energyShard267_check1
    · exact energyShard267_check2
    · exact energyShard267_check3
  · intro c hc
    interval_cases c
    · exact energyShard268_check0
    · exact energyShard268_check1
    · exact energyShard268_check2
    · exact energyShard268_check3
  · intro c hc
    interval_cases c
    · exact energyShard269_check0
    · exact energyShard269_check1
    · exact energyShard269_check2
    · exact energyShard269_check3

end NavierStokes.Nonuniqueness.Determinant
