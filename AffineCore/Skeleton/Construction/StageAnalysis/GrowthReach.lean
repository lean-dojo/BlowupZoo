/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.GrowthHitBox
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthHit
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState

/-!
# The reach of Step G

We prove `reachHit_of_standing`, the reach part of Step G (`StageAnalysis.GrowthReach`): along every
member of the kick family the newest amplitude starts positive, equals its target `N_m^(β-1)` at
`t_a`, and `t_a` comes before `t_in + C_S / σ_{m-2}`.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthReach

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup AffineCore.StageAnalysis GrowthRun GrowthHitBox BoxesGrowth

/-- Reach of the growth phase: for a member under the bootstrap boxes up to `t_a`, the amplitude
`-Θ_{j+1}` is positive at planting, equals `N_{j+1}^(β-1)` at `t_a`, and
`t_a < t_in + C_S / σ_{j-1}`. -/
theorem reachHit_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (hτ : d.cG.cap.taMaxCoef = 1 + d.L.kTau * d.epsS) {lam : ℝ}
    (hl : lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)))
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)
      ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1))) :
    0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1)
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1)
          ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1)) =
            N d.P d.N1 (d.j + 1) ^ (-1 + beta) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) <
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) +
          d.W.CS / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 2) := by
  have hj := hst.one_le
  have hl' : lam ∈ Icc 0 (su d).inp.lamMax := by rw [lamDom_eq] at hl; exact hl
  have htatb : (su d).ta d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j := by
    have h := (window_of_bootB_J d hBJ).2; rw [GrowthHit.famR_tA] at h; exact h
  have hta1 : (su d).tin ≤ (su d).ta d.pd.pr d.pd.th := hC.ta_mem.1.le
  have hP0 := GrowthHit.famR_Pamp_eq_growthAmp d hC hl' (t := (su d).tin) ⟨le_rfl, hta1⟩
      (hta1.trans htatb)
  have hPa := GrowthHit.famR_Pamp_eq_growthAmp d hC hl' (t := (su d).ta d.pd.pr d.pd.th)
      ⟨hta1, le_rfl⟩ htatb
  refine ⟨?_, ?_, ?_⟩
  · rw [famR_tIn, hP0]
    change 0 < -((su d).virtualGrowth d.pd.pr d.pd.th (su d).tin).Theta (Fin.last d.j)
    exact neg_pos.2 (top_planting_neg d hst).1
  · rw [GrowthHit.famR_tA, hPa, hC.hit]
    change (Readout.inputs d.pd d.j).target = _
    rw [GrowthPlanting.inputs_target_eq, show (-1 + beta) = beta - 1 by ring]
  · obtain ⟨h1, h2, -⟩ := hitBox_of_standing d hst hC hτ lam
    have hΓ : 0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) := by
      rw [famR_Gam]; exact hst.sched.Gam_pos
    have hΛ : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hst.sched.Lam_pos
    have hpos : 0 < ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ +
        (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) *
          ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ := by
            positivity
    linarith

end AffineCore.Construction.StageAnalysis.GrowthReach
