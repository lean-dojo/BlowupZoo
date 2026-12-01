/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard11
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard23
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard31
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard40
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard41
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard42
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard43
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard44
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard45
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard46
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard47
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard48
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard49
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard50
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard51
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard52
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard53
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard54
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard55
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard56
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard57
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard58
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard59
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Shard60

/-!
# The residual node checks of the lower family

The stored packed pairings of the node `j < 1807` (`nodeLitN j`), the check of every node
(`nodeLitN_check`): the bounds of the node constants, the guards of the series and of the rounded
residual rows, and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `j`. -/
def nodeLitN (j : ℕ) : ℕ :=
  match j / 30 with
  | 0 => nodeLitG0 (j % 30)
  | 1 => nodeLitG1 (j % 30)
  | 2 => nodeLitG2 (j % 30)
  | 3 => nodeLitG3 (j % 30)
  | 4 => nodeLitG4 (j % 30)
  | 5 => nodeLitG5 (j % 30)
  | 6 => nodeLitG6 (j % 30)
  | 7 => nodeLitG7 (j % 30)
  | 8 => nodeLitG8 (j % 30)
  | 9 => nodeLitG9 (j % 30)
  | 10 => nodeLitG10 (j % 30)
  | 11 => nodeLitG11 (j % 30)
  | 12 => nodeLitG12 (j % 30)
  | 13 => nodeLitG13 (j % 30)
  | 14 => nodeLitG14 (j % 30)
  | 15 => nodeLitG15 (j % 30)
  | 16 => nodeLitG16 (j % 30)
  | 17 => nodeLitG17 (j % 30)
  | 18 => nodeLitG18 (j % 30)
  | 19 => nodeLitG19 (j % 30)
  | 20 => nodeLitG20 (j % 30)
  | 21 => nodeLitG21 (j % 30)
  | 22 => nodeLitG22 (j % 30)
  | 23 => nodeLitG23 (j % 30)
  | 24 => nodeLitG24 (j % 30)
  | 25 => nodeLitG25 (j % 30)
  | 26 => nodeLitG26 (j % 30)
  | 27 => nodeLitG27 (j % 30)
  | 28 => nodeLitG28 (j % 30)
  | 29 => nodeLitG29 (j % 30)
  | 30 => nodeLitG30 (j % 30)
  | 31 => nodeLitG31 (j % 30)
  | 32 => nodeLitG32 (j % 30)
  | 33 => nodeLitG33 (j % 30)
  | 34 => nodeLitG34 (j % 30)
  | 35 => nodeLitG35 (j % 30)
  | 36 => nodeLitG36 (j % 30)
  | 37 => nodeLitG37 (j % 30)
  | 38 => nodeLitG38 (j % 30)
  | 39 => nodeLitG39 (j % 30)
  | 40 => nodeLitG40 (j % 30)
  | 41 => nodeLitG41 (j % 30)
  | 42 => nodeLitG42 (j % 30)
  | 43 => nodeLitG43 (j % 30)
  | 44 => nodeLitG44 (j % 30)
  | 45 => nodeLitG45 (j % 30)
  | 46 => nodeLitG46 (j % 30)
  | 47 => nodeLitG47 (j % 30)
  | 48 => nodeLitG48 (j % 30)
  | 49 => nodeLitG49 (j % 30)
  | 50 => nodeLitG50 (j % 30)
  | 51 => nodeLitG51 (j % 30)
  | 52 => nodeLitG52 (j % 30)
  | 53 => nodeLitG53 (j % 30)
  | 54 => nodeLitG54 (j % 30)
  | 55 => nodeLitG55 (j % 30)
  | 56 => nodeLitG56 (j % 30)
  | 57 => nodeLitG57 (j % 30)
  | 58 => nodeLitG58 (j % 30)
  | 59 => nodeLitG59 (j % 30)
  | _ => nodeLitG60 (j % 30)

/-- The check of every node. -/
theorem nodeLitN_check {j : ℕ} (hj : j < 1807) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v j)
      (fun v ↦ residualKernel.profStage1 v j) j (nodeLitN j) = true := by
  unfold nodeLitN
  have hg : j / 30 < 61 := by omega
  interval_cases hq : j / 30
  · have := shard0_check (show j % 30 < 30 by omega)
    rwa [show 0 + j % 30 = j by omega] at this
  · have := shard1_check (show j % 30 < 30 by omega)
    rwa [show 30 + j % 30 = j by omega] at this
  · have := shard2_check (show j % 30 < 30 by omega)
    rwa [show 60 + j % 30 = j by omega] at this
  · have := shard3_check (show j % 30 < 30 by omega)
    rwa [show 90 + j % 30 = j by omega] at this
  · have := shard4_check (show j % 30 < 30 by omega)
    rwa [show 120 + j % 30 = j by omega] at this
  · have := shard5_check (show j % 30 < 30 by omega)
    rwa [show 150 + j % 30 = j by omega] at this
  · have := shard6_check (show j % 30 < 30 by omega)
    rwa [show 180 + j % 30 = j by omega] at this
  · have := shard7_check (show j % 30 < 30 by omega)
    rwa [show 210 + j % 30 = j by omega] at this
  · have := shard8_check (show j % 30 < 30 by omega)
    rwa [show 240 + j % 30 = j by omega] at this
  · have := shard9_check (show j % 30 < 30 by omega)
    rwa [show 270 + j % 30 = j by omega] at this
  · have := shard10_check (show j % 30 < 30 by omega)
    rwa [show 300 + j % 30 = j by omega] at this
  · have := shard11_check (show j % 30 < 30 by omega)
    rwa [show 330 + j % 30 = j by omega] at this
  · have := shard12_check (show j % 30 < 30 by omega)
    rwa [show 360 + j % 30 = j by omega] at this
  · have := shard13_check (show j % 30 < 30 by omega)
    rwa [show 390 + j % 30 = j by omega] at this
  · have := shard14_check (show j % 30 < 30 by omega)
    rwa [show 420 + j % 30 = j by omega] at this
  · have := shard15_check (show j % 30 < 30 by omega)
    rwa [show 450 + j % 30 = j by omega] at this
  · have := shard16_check (show j % 30 < 30 by omega)
    rwa [show 480 + j % 30 = j by omega] at this
  · have := shard17_check (show j % 30 < 30 by omega)
    rwa [show 510 + j % 30 = j by omega] at this
  · have := shard18_check (show j % 30 < 30 by omega)
    rwa [show 540 + j % 30 = j by omega] at this
  · have := shard19_check (show j % 30 < 30 by omega)
    rwa [show 570 + j % 30 = j by omega] at this
  · have := shard20_check (show j % 30 < 30 by omega)
    rwa [show 600 + j % 30 = j by omega] at this
  · have := shard21_check (show j % 30 < 30 by omega)
    rwa [show 630 + j % 30 = j by omega] at this
  · have := shard22_check (show j % 30 < 30 by omega)
    rwa [show 660 + j % 30 = j by omega] at this
  · have := shard23_check (show j % 30 < 30 by omega)
    rwa [show 690 + j % 30 = j by omega] at this
  · have := shard24_check (show j % 30 < 30 by omega)
    rwa [show 720 + j % 30 = j by omega] at this
  · have := shard25_check (show j % 30 < 30 by omega)
    rwa [show 750 + j % 30 = j by omega] at this
  · have := shard26_check (show j % 30 < 30 by omega)
    rwa [show 780 + j % 30 = j by omega] at this
  · have := shard27_check (show j % 30 < 30 by omega)
    rwa [show 810 + j % 30 = j by omega] at this
  · have := shard28_check (show j % 30 < 30 by omega)
    rwa [show 840 + j % 30 = j by omega] at this
  · have := shard29_check (show j % 30 < 30 by omega)
    rwa [show 870 + j % 30 = j by omega] at this
  · have := shard30_check (show j % 30 < 30 by omega)
    rwa [show 900 + j % 30 = j by omega] at this
  · have := shard31_check (show j % 30 < 30 by omega)
    rwa [show 930 + j % 30 = j by omega] at this
  · have := shard32_check (show j % 30 < 30 by omega)
    rwa [show 960 + j % 30 = j by omega] at this
  · have := shard33_check (show j % 30 < 30 by omega)
    rwa [show 990 + j % 30 = j by omega] at this
  · have := shard34_check (show j % 30 < 30 by omega)
    rwa [show 1020 + j % 30 = j by omega] at this
  · have := shard35_check (show j % 30 < 30 by omega)
    rwa [show 1050 + j % 30 = j by omega] at this
  · have := shard36_check (show j % 30 < 30 by omega)
    rwa [show 1080 + j % 30 = j by omega] at this
  · have := shard37_check (show j % 30 < 30 by omega)
    rwa [show 1110 + j % 30 = j by omega] at this
  · have := shard38_check (show j % 30 < 30 by omega)
    rwa [show 1140 + j % 30 = j by omega] at this
  · have := shard39_check (show j % 30 < 30 by omega)
    rwa [show 1170 + j % 30 = j by omega] at this
  · have := shard40_check (show j % 30 < 30 by omega)
    rwa [show 1200 + j % 30 = j by omega] at this
  · have := shard41_check (show j % 30 < 30 by omega)
    rwa [show 1230 + j % 30 = j by omega] at this
  · have := shard42_check (show j % 30 < 30 by omega)
    rwa [show 1260 + j % 30 = j by omega] at this
  · have := shard43_check (show j % 30 < 30 by omega)
    rwa [show 1290 + j % 30 = j by omega] at this
  · have := shard44_check (show j % 30 < 30 by omega)
    rwa [show 1320 + j % 30 = j by omega] at this
  · have := shard45_check (show j % 30 < 30 by omega)
    rwa [show 1350 + j % 30 = j by omega] at this
  · have := shard46_check (show j % 30 < 30 by omega)
    rwa [show 1380 + j % 30 = j by omega] at this
  · have := shard47_check (show j % 30 < 30 by omega)
    rwa [show 1410 + j % 30 = j by omega] at this
  · have := shard48_check (show j % 30 < 30 by omega)
    rwa [show 1440 + j % 30 = j by omega] at this
  · have := shard49_check (show j % 30 < 30 by omega)
    rwa [show 1470 + j % 30 = j by omega] at this
  · have := shard50_check (show j % 30 < 30 by omega)
    rwa [show 1500 + j % 30 = j by omega] at this
  · have := shard51_check (show j % 30 < 30 by omega)
    rwa [show 1530 + j % 30 = j by omega] at this
  · have := shard52_check (show j % 30 < 30 by omega)
    rwa [show 1560 + j % 30 = j by omega] at this
  · have := shard53_check (show j % 30 < 30 by omega)
    rwa [show 1590 + j % 30 = j by omega] at this
  · have := shard54_check (show j % 30 < 30 by omega)
    rwa [show 1620 + j % 30 = j by omega] at this
  · have := shard55_check (show j % 30 < 30 by omega)
    rwa [show 1650 + j % 30 = j by omega] at this
  · have := shard56_check (show j % 30 < 30 by omega)
    rwa [show 1680 + j % 30 = j by omega] at this
  · have := shard57_check (show j % 30 < 30 by omega)
    rwa [show 1710 + j % 30 = j by omega] at this
  · have := shard58_check (show j % 30 < 30 by omega)
    rwa [show 1740 + j % 30 = j by omega] at this
  · have := shard59_check (show j % 30 < 30 by omega)
    rwa [show 1770 + j % 30 = j by omega] at this
  · have := shard60_check (show j % 30 < 7 by omega)
    rwa [show 1800 + j % 30 = j by omega] at this

end NavierStokes.Nonuniqueness.Shifted.Lower
