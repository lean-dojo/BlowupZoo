/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyNodes.Node19

/-!
# Energy shards of the upper family: nodes 10 to 19

The checks of the nodes 10 to 19 (`EnergyNodes.Node10` to `Node19`, four kernel checks each) in one
statement: at each node the weighted Gram values of every pair of shifted fields of the upper
endpoint in each program group are within `2^k` of `2^k` times the stored values and every row has
square sum at most `2^342`. Written by `Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant

/-- The stored sums of node `10 + i`. -/
def energyShardLitG1 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        energyShardLit10
      else
        energyShardLit11
    else
      if i < 3 then
        energyShardLit12
      else
        if i < 4 then
          energyShardLit13
        else
          energyShardLit14
  else
    if i < 7 then
      if i < 6 then
        energyShardLit15
      else
        energyShardLit16
    else
      if i < 8 then
        energyShardLit17
      else
        if i < 9 then
          energyShardLit18
        else
          energyShardLit19

/-- The scale of the stored sums of node `10 + i`. -/
def energyShardScaleG1 (i : ℕ) : ℕ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        344
      else
        344
    else
      if i < 3 then
        344
      else
        if i < 4 then
          345
        else
          345
  else
    if i < 7 then
      if i < 6 then
        345
      else
        346
    else
      if i < 8 then
        346
      else
        if i < 9 then
          346
        else
          346

/-- The checks of the nodes `10` to `19`. -/
theorem energyShards1_check {i : ℕ} (hi : i < 10) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) (10 + i)
      energyShardR (energyShardScaleG1 i)
      (energyStoredGroup (energyShardLitG1 i) c) = true := by
  interval_cases i
  · intro c hc
    interval_cases c
    · exact energyShard10_check0
    · exact energyShard10_check1
    · exact energyShard10_check2
    · exact energyShard10_check3
  · intro c hc
    interval_cases c
    · exact energyShard11_check0
    · exact energyShard11_check1
    · exact energyShard11_check2
    · exact energyShard11_check3
  · intro c hc
    interval_cases c
    · exact energyShard12_check0
    · exact energyShard12_check1
    · exact energyShard12_check2
    · exact energyShard12_check3
  · intro c hc
    interval_cases c
    · exact energyShard13_check0
    · exact energyShard13_check1
    · exact energyShard13_check2
    · exact energyShard13_check3
  · intro c hc
    interval_cases c
    · exact energyShard14_check0
    · exact energyShard14_check1
    · exact energyShard14_check2
    · exact energyShard14_check3
  · intro c hc
    interval_cases c
    · exact energyShard15_check0
    · exact energyShard15_check1
    · exact energyShard15_check2
    · exact energyShard15_check3
  · intro c hc
    interval_cases c
    · exact energyShard16_check0
    · exact energyShard16_check1
    · exact energyShard16_check2
    · exact energyShard16_check3
  · intro c hc
    interval_cases c
    · exact energyShard17_check0
    · exact energyShard17_check1
    · exact energyShard17_check2
    · exact energyShard17_check3
  · intro c hc
    interval_cases c
    · exact energyShard18_check0
    · exact energyShard18_check1
    · exact energyShard18_check2
    · exact energyShard18_check3
  · intro c hc
    interval_cases c
    · exact energyShard19_check0
    · exact energyShard19_check1
    · exact energyShard19_check2
    · exact energyShard19_check3

end NavierStokes.Nonuniqueness.Shifted.Upper
