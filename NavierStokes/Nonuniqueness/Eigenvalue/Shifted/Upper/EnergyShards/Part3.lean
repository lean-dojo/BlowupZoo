/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node31
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node39

/-!
# Energy shards of the upper family: nodes 30 to 39

The checks of the nodes 30 to 39 (`EnergyNodes.Node30` to `Node39`, four kernel checks each) in one
statement: at each node the weighted Gram values of every pair of shifted fields of the upper
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `30 + i`. -/
def energyShardLitG3 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit30
      else
        energyShardLit31
    else
      if i < 3 then
        energyShardLit32
      else
        if i < 4 then
          energyShardLit33
        else
          energyShardLit34
  else
    if i < 7 then
      if i < 6 then
        energyShardLit35
      else
        energyShardLit36
    else
      if i < 8 then
        energyShardLit37
      else
        if i < 9 then
          energyShardLit38
        else
          energyShardLit39

/-- The scale of the stored sums of node `30 + i`. -/
def energyShardScaleG3 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        348
      else
        348
    else
      if i < 3 then
        348
      else
        if i < 4 then
          348
        else
          348
  else
    if i < 7 then
      if i < 6 then
        349
      else
        349
    else
      if i < 8 then
        349
      else
        if i < 9 then
          349
        else
          349

/-- The checks of the nodes `30` to `39`. -/
theorem energyShards3_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (30 + i)
      energyShardR (energyShardScaleG3 i)
      (energyStoredGroup (energyShardLitG3 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard30_check0
    · exact energyShard30_check1
    · exact energyShard30_check2
    · exact energyShard30_check3
  · intro c hc
    interval_cases c
    · exact energyShard31_check0
    · exact energyShard31_check1
    · exact energyShard31_check2
    · exact energyShard31_check3
  · intro c hc
    interval_cases c
    · exact energyShard32_check0
    · exact energyShard32_check1
    · exact energyShard32_check2
    · exact energyShard32_check3
  · intro c hc
    interval_cases c
    · exact energyShard33_check0
    · exact energyShard33_check1
    · exact energyShard33_check2
    · exact energyShard33_check3
  · intro c hc
    interval_cases c
    · exact energyShard34_check0
    · exact energyShard34_check1
    · exact energyShard34_check2
    · exact energyShard34_check3
  · intro c hc
    interval_cases c
    · exact energyShard35_check0
    · exact energyShard35_check1
    · exact energyShard35_check2
    · exact energyShard35_check3
  · intro c hc
    interval_cases c
    · exact energyShard36_check0
    · exact energyShard36_check1
    · exact energyShard36_check2
    · exact energyShard36_check3
  · intro c hc
    interval_cases c
    · exact energyShard37_check0
    · exact energyShard37_check1
    · exact energyShard37_check2
    · exact energyShard37_check3
  · intro c hc
    interval_cases c
    · exact energyShard38_check0
    · exact energyShard38_check1
    · exact energyShard38_check2
    · exact energyShard38_check3
  · intro c hc
    interval_cases c
    · exact energyShard39_check0
    · exact energyShard39_check1
    · exact energyShard39_check2
    · exact energyShard39_check3

end NavierStokes.Nonuniqueness.Shifted.Upper
