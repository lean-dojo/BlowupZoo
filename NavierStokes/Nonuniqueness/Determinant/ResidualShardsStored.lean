/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards5
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards6
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards7
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards8
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards9
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards10
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards11
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards12
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards13
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards14
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards15
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards16
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards17
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards18
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards19
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards20
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards21
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards22
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards23
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards24
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards25
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards26
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards27
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards28
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards29
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards30
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards31
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards32
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards33
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards34
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards35
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualShards36
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks

The stored packed pairings of the node `j < 1807` (`resNodeLitN j`) and the check of every node
(`resNode_check`): the bounds of the node constants, the guards of the series and of the rounded
residual rows, and the packed pairings equal to the stored value. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `j`. -/
def resNodeLitN (j : ℕ) : ℕ :=
  match j / 50 with
  | 0 => resNodeLitG0 (j % 50)
  | 1 => resNodeLitG1 (j % 50)
  | 2 => resNodeLitG2 (j % 50)
  | 3 => resNodeLitG3 (j % 50)
  | 4 => resNodeLitG4 (j % 50)
  | 5 => resNodeLitG5 (j % 50)
  | 6 => resNodeLitG6 (j % 50)
  | 7 => resNodeLitG7 (j % 50)
  | 8 => resNodeLitG8 (j % 50)
  | 9 => resNodeLitG9 (j % 50)
  | 10 => resNodeLitG10 (j % 50)
  | 11 => resNodeLitG11 (j % 50)
  | 12 => resNodeLitG12 (j % 50)
  | 13 => resNodeLitG13 (j % 50)
  | 14 => resNodeLitG14 (j % 50)
  | 15 => resNodeLitG15 (j % 50)
  | 16 => resNodeLitG16 (j % 50)
  | 17 => resNodeLitG17 (j % 50)
  | 18 => resNodeLitG18 (j % 50)
  | 19 => resNodeLitG19 (j % 50)
  | 20 => resNodeLitG20 (j % 50)
  | 21 => resNodeLitG21 (j % 50)
  | 22 => resNodeLitG22 (j % 50)
  | 23 => resNodeLitG23 (j % 50)
  | 24 => resNodeLitG24 (j % 50)
  | 25 => resNodeLitG25 (j % 50)
  | 26 => resNodeLitG26 (j % 50)
  | 27 => resNodeLitG27 (j % 50)
  | 28 => resNodeLitG28 (j % 50)
  | 29 => resNodeLitG29 (j % 50)
  | 30 => resNodeLitG30 (j % 50)
  | 31 => resNodeLitG31 (j % 50)
  | 32 => resNodeLitG32 (j % 50)
  | 33 => resNodeLitG33 (j % 50)
  | 34 => resNodeLitG34 (j % 50)
  | 35 => resNodeLitG35 (j % 50)
  | _ => resNodeLitG36 (j % 50)

/-- For `j < 1807`, node `j` satisfies the residual coefficient bounds, profile-series guards and
field guards for the stored first-stage vectors, and its packed pairings equal `resNodeLitN j`. -/
theorem resNode_check {j : ℕ} (hj : j < 1807) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v j)
      (fun v ↦ residualKernel.profStage1 v j) j (resNodeLitN j) = true := by
  unfold resNodeLitN
  have hg : j / 50 < 37 := by omega
  interval_cases hq : j / 50
  · have := resShard0_check (show j % 50 < 50 by omega)
    rwa [show 0 + j % 50 = j by omega] at this
  · have := resShard1_check (show j % 50 < 50 by omega)
    rwa [show 50 + j % 50 = j by omega] at this
  · have := resShard2_check (show j % 50 < 50 by omega)
    rwa [show 100 + j % 50 = j by omega] at this
  · have := resShard3_check (show j % 50 < 50 by omega)
    rwa [show 150 + j % 50 = j by omega] at this
  · have := resShard4_check (show j % 50 < 50 by omega)
    rwa [show 200 + j % 50 = j by omega] at this
  · have := resShard5_check (show j % 50 < 50 by omega)
    rwa [show 250 + j % 50 = j by omega] at this
  · have := resShard6_check (show j % 50 < 50 by omega)
    rwa [show 300 + j % 50 = j by omega] at this
  · have := resShard7_check (show j % 50 < 50 by omega)
    rwa [show 350 + j % 50 = j by omega] at this
  · have := resShard8_check (show j % 50 < 50 by omega)
    rwa [show 400 + j % 50 = j by omega] at this
  · have := resShard9_check (show j % 50 < 50 by omega)
    rwa [show 450 + j % 50 = j by omega] at this
  · have := resShard10_check (show j % 50 < 50 by omega)
    rwa [show 500 + j % 50 = j by omega] at this
  · have := resShard11_check (show j % 50 < 50 by omega)
    rwa [show 550 + j % 50 = j by omega] at this
  · have := resShard12_check (show j % 50 < 50 by omega)
    rwa [show 600 + j % 50 = j by omega] at this
  · have := resShard13_check (show j % 50 < 50 by omega)
    rwa [show 650 + j % 50 = j by omega] at this
  · have := resShard14_check (show j % 50 < 50 by omega)
    rwa [show 700 + j % 50 = j by omega] at this
  · have := resShard15_check (show j % 50 < 50 by omega)
    rwa [show 750 + j % 50 = j by omega] at this
  · have := resShard16_check (show j % 50 < 50 by omega)
    rwa [show 800 + j % 50 = j by omega] at this
  · have := resShard17_check (show j % 50 < 50 by omega)
    rwa [show 850 + j % 50 = j by omega] at this
  · have := resShard18_check (show j % 50 < 50 by omega)
    rwa [show 900 + j % 50 = j by omega] at this
  · have := resShard19_check (show j % 50 < 50 by omega)
    rwa [show 950 + j % 50 = j by omega] at this
  · have := resShard20_check (show j % 50 < 50 by omega)
    rwa [show 1000 + j % 50 = j by omega] at this
  · have := resShard21_check (show j % 50 < 50 by omega)
    rwa [show 1050 + j % 50 = j by omega] at this
  · have := resShard22_check (show j % 50 < 50 by omega)
    rwa [show 1100 + j % 50 = j by omega] at this
  · have := resShard23_check (show j % 50 < 50 by omega)
    rwa [show 1150 + j % 50 = j by omega] at this
  · have := resShard24_check (show j % 50 < 50 by omega)
    rwa [show 1200 + j % 50 = j by omega] at this
  · have := resShard25_check (show j % 50 < 50 by omega)
    rwa [show 1250 + j % 50 = j by omega] at this
  · have := resShard26_check (show j % 50 < 50 by omega)
    rwa [show 1300 + j % 50 = j by omega] at this
  · have := resShard27_check (show j % 50 < 50 by omega)
    rwa [show 1350 + j % 50 = j by omega] at this
  · have := resShard28_check (show j % 50 < 50 by omega)
    rwa [show 1400 + j % 50 = j by omega] at this
  · have := resShard29_check (show j % 50 < 50 by omega)
    rwa [show 1450 + j % 50 = j by omega] at this
  · have := resShard30_check (show j % 50 < 50 by omega)
    rwa [show 1500 + j % 50 = j by omega] at this
  · have := resShard31_check (show j % 50 < 50 by omega)
    rwa [show 1550 + j % 50 = j by omega] at this
  · have := resShard32_check (show j % 50 < 50 by omega)
    rwa [show 1600 + j % 50 = j by omega] at this
  · have := resShard33_check (show j % 50 < 50 by omega)
    rwa [show 1650 + j % 50 = j by omega] at this
  · have := resShard34_check (show j % 50 < 50 by omega)
    rwa [show 1700 + j % 50 = j by omega] at this
  · have := resShard35_check (show j % 50 < 50 by omega)
    rwa [show 1750 + j % 50 = j by omega] at this
  · have := resShard36_check (show j % 50 < 7 by omega)
    rwa [show 1800 + j % 50 = j by omega] at this

end NavierStokes.Nonuniqueness.Determinant
