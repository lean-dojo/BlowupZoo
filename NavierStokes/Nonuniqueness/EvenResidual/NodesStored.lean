/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards0
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards1
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards2
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards3
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards4
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards5
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards6
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards7
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards8
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards9
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards10
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards11
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards12
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards13
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards14
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards15
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards16
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards17
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards18
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards19
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards20
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards21
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards22
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards23
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards24
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards25
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards26
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards27
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards28
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards29
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards30
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards31
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards32
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards33
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards34
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards35
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Shards36
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks

The stored packed pairings of the node `j < 1807` (`evNodeLitN j`) and the check of every node
(`evNode_check`). Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `j`. -/
def evNodeLitN (j : ℕ) : ℕ :=
  match j / 50 with
  | 0 => evNodeLitG0 (j % 50)
  | 1 => evNodeLitG1 (j % 50)
  | 2 => evNodeLitG2 (j % 50)
  | 3 => evNodeLitG3 (j % 50)
  | 4 => evNodeLitG4 (j % 50)
  | 5 => evNodeLitG5 (j % 50)
  | 6 => evNodeLitG6 (j % 50)
  | 7 => evNodeLitG7 (j % 50)
  | 8 => evNodeLitG8 (j % 50)
  | 9 => evNodeLitG9 (j % 50)
  | 10 => evNodeLitG10 (j % 50)
  | 11 => evNodeLitG11 (j % 50)
  | 12 => evNodeLitG12 (j % 50)
  | 13 => evNodeLitG13 (j % 50)
  | 14 => evNodeLitG14 (j % 50)
  | 15 => evNodeLitG15 (j % 50)
  | 16 => evNodeLitG16 (j % 50)
  | 17 => evNodeLitG17 (j % 50)
  | 18 => evNodeLitG18 (j % 50)
  | 19 => evNodeLitG19 (j % 50)
  | 20 => evNodeLitG20 (j % 50)
  | 21 => evNodeLitG21 (j % 50)
  | 22 => evNodeLitG22 (j % 50)
  | 23 => evNodeLitG23 (j % 50)
  | 24 => evNodeLitG24 (j % 50)
  | 25 => evNodeLitG25 (j % 50)
  | 26 => evNodeLitG26 (j % 50)
  | 27 => evNodeLitG27 (j % 50)
  | 28 => evNodeLitG28 (j % 50)
  | 29 => evNodeLitG29 (j % 50)
  | 30 => evNodeLitG30 (j % 50)
  | 31 => evNodeLitG31 (j % 50)
  | 32 => evNodeLitG32 (j % 50)
  | 33 => evNodeLitG33 (j % 50)
  | 34 => evNodeLitG34 (j % 50)
  | 35 => evNodeLitG35 (j % 50)
  | _ => evNodeLitG36 (j % 50)

/-- For `j < 1807`, the stored values `evNodeLitN j` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
the stored values. -/
theorem evNode_check {j : ℕ} (hj : j < 1807) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v j)
      (fun v ↦ evenKernel.profStage1 v j) j (evNodeLitN j) = true := by
  unfold evNodeLitN
  have hg : j / 50 < 37 := by omega
  interval_cases hq : j / 50
  · have := evShard0_check (show j % 50 < 50 by omega)
    rwa [show 0 + j % 50 = j by omega] at this
  · have := evShard1_check (show j % 50 < 50 by omega)
    rwa [show 50 + j % 50 = j by omega] at this
  · have := evShard2_check (show j % 50 < 50 by omega)
    rwa [show 100 + j % 50 = j by omega] at this
  · have := evShard3_check (show j % 50 < 50 by omega)
    rwa [show 150 + j % 50 = j by omega] at this
  · have := evShard4_check (show j % 50 < 50 by omega)
    rwa [show 200 + j % 50 = j by omega] at this
  · have := evShard5_check (show j % 50 < 50 by omega)
    rwa [show 250 + j % 50 = j by omega] at this
  · have := evShard6_check (show j % 50 < 50 by omega)
    rwa [show 300 + j % 50 = j by omega] at this
  · have := evShard7_check (show j % 50 < 50 by omega)
    rwa [show 350 + j % 50 = j by omega] at this
  · have := evShard8_check (show j % 50 < 50 by omega)
    rwa [show 400 + j % 50 = j by omega] at this
  · have := evShard9_check (show j % 50 < 50 by omega)
    rwa [show 450 + j % 50 = j by omega] at this
  · have := evShard10_check (show j % 50 < 50 by omega)
    rwa [show 500 + j % 50 = j by omega] at this
  · have := evShard11_check (show j % 50 < 50 by omega)
    rwa [show 550 + j % 50 = j by omega] at this
  · have := evShard12_check (show j % 50 < 50 by omega)
    rwa [show 600 + j % 50 = j by omega] at this
  · have := evShard13_check (show j % 50 < 50 by omega)
    rwa [show 650 + j % 50 = j by omega] at this
  · have := evShard14_check (show j % 50 < 50 by omega)
    rwa [show 700 + j % 50 = j by omega] at this
  · have := evShard15_check (show j % 50 < 50 by omega)
    rwa [show 750 + j % 50 = j by omega] at this
  · have := evShard16_check (show j % 50 < 50 by omega)
    rwa [show 800 + j % 50 = j by omega] at this
  · have := evShard17_check (show j % 50 < 50 by omega)
    rwa [show 850 + j % 50 = j by omega] at this
  · have := evShard18_check (show j % 50 < 50 by omega)
    rwa [show 900 + j % 50 = j by omega] at this
  · have := evShard19_check (show j % 50 < 50 by omega)
    rwa [show 950 + j % 50 = j by omega] at this
  · have := evShard20_check (show j % 50 < 50 by omega)
    rwa [show 1000 + j % 50 = j by omega] at this
  · have := evShard21_check (show j % 50 < 50 by omega)
    rwa [show 1050 + j % 50 = j by omega] at this
  · have := evShard22_check (show j % 50 < 50 by omega)
    rwa [show 1100 + j % 50 = j by omega] at this
  · have := evShard23_check (show j % 50 < 50 by omega)
    rwa [show 1150 + j % 50 = j by omega] at this
  · have := evShard24_check (show j % 50 < 50 by omega)
    rwa [show 1200 + j % 50 = j by omega] at this
  · have := evShard25_check (show j % 50 < 50 by omega)
    rwa [show 1250 + j % 50 = j by omega] at this
  · have := evShard26_check (show j % 50 < 50 by omega)
    rwa [show 1300 + j % 50 = j by omega] at this
  · have := evShard27_check (show j % 50 < 50 by omega)
    rwa [show 1350 + j % 50 = j by omega] at this
  · have := evShard28_check (show j % 50 < 50 by omega)
    rwa [show 1400 + j % 50 = j by omega] at this
  · have := evShard29_check (show j % 50 < 50 by omega)
    rwa [show 1450 + j % 50 = j by omega] at this
  · have := evShard30_check (show j % 50 < 50 by omega)
    rwa [show 1500 + j % 50 = j by omega] at this
  · have := evShard31_check (show j % 50 < 50 by omega)
    rwa [show 1550 + j % 50 = j by omega] at this
  · have := evShard32_check (show j % 50 < 50 by omega)
    rwa [show 1600 + j % 50 = j by omega] at this
  · have := evShard33_check (show j % 50 < 50 by omega)
    rwa [show 1650 + j % 50 = j by omega] at this
  · have := evShard34_check (show j % 50 < 50 by omega)
    rwa [show 1700 + j % 50 = j by omega] at this
  · have := evShard35_check (show j % 50 < 50 by omega)
    rwa [show 1750 + j % 50 = j by omega] at this
  · have := evShard36_check (show j % 50 < 7 by omega)
    rwa [show 1800 + j % 50 = j by omega] at this

end NavierStokes.Nonuniqueness.EvenResidual
