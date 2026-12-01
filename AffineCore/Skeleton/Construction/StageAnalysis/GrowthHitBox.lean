/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.StageLenUpper
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
import AffineCore.Skeleton.Framework.StageAux.RampDoneStanding
import AffineCore.Skeleton.Framework.StageAux.StepHiRow

/-!
# The hit of Step G in box form

We prove the hit in box form (`StageAnalysis.GrowthHitBox`): growth lasts at most
`(1 + kTau εs) Λ_m / Γ_m`, the whole stage of growth, blend and steer ends before
`t_in + C_S / σ_{m-2}`, and the ramp is done before growth ends. The family readout shares its
scales, rates and times with the protocol readout (`famR_sigma`, `famR_Gam`, `famR_tA_eq`,
`famR_tIn_eq`, `famR_tB_eq`), so the bounds are read off the stage conclusions and the growth caps.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthHitBox

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup AffineCore.StageAnalysis GrowthRun BoxesGrowth

/-- The family readout has the scales of the protocol readout. -/
private theorem famR_sigma (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma = d.S.sigma := rfl

/-- The family readout has the rates `Γ_m` of the protocol readout. -/
theorem famR_Gam (d : LeafData) (lam : ℝ) (m : ℕ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k m =
      d.S.Gam d.P d.N1 d.k m := by rfl

/-- The family readout has the growth end `t_a` of the protocol readout. -/
private theorem famR_tA_eq (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) = d.S.tA (d.j + 1) := rfl

/-- The family readout has the planting time of the protocol readout. -/
private theorem famR_tIn_eq (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) = d.S.tIn (d.j + 1) := rfl

/-- The family readout has the landing time of the protocol readout. -/
private theorem famR_tB_eq (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1) = d.S.tB (d.j + 1) := rfl

/-- Growth lasts at most `taMaxCoef Λ / Γ`. -/
private theorem ta_sub_tIn_le_letters (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j)) :
    d.S.tA (d.j + 1) - d.S.tIn (d.j + 1) ≤
      d.cG.cap.taMaxCoef * (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) /
        d.S.Gam d.P d.N1 d.k (d.j + 1)) := by
  have h := StageLenUpper.ta_sub_tIn_le d hst hC
  have hLam : (Readout.inputs d.pd d.j).Lam = SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) :=
    (ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j).symm
  have hGam : (Readout.inputs d.pd d.j).Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) :=
    (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
  unfold taMaxG at h
  rw [hLam, hGam, mul_div_assoc] at h
  exact h

/-- The stage fits: `taMaxCoef Λ / Γ + 1 / Γ + (1 + 1 / Λ) / Γ ≤ C_S / σ_{j-1}`. -/
private theorem fit_line (d : LeafData) (hst : GenStanding d) :
    d.cG.cap.taMaxCoef * (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) /
      d.S.Gam d.P d.N1 d.k (d.j + 1)) +
        (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ +
        (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) * (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤
      d.W.CS / d.S.sigma (d.j + 1 - 2) := by
  have hj := hst.one_le
  obtain ⟨ε, hε, hrate, hcoef⟩ := hst.growthFacts.fit
  have key :=
    (BoxesGrowth.fit_of_rate_window hst.hcG.taMaxCoef_pos hst.sched.logGain_pos hst.sched.Gam_pos
    (hst.hH.sigma_pos (d.j - 1) (by omega)) hε hrate hcoef).2
  rw [show d.j + 1 - 2 = d.j - 1 by omega, StepHiRow.Lam_eq_logGain d.P d.N1 d.k (by omega)]
  have e : d.cG.cap.taMaxCoef * (logGain d.P d.N1 d.k (d.j + 1) / d.S.Gam d.P d.N1 d.k (d.j + 1)) +
        (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ +
        (1 + (logGain d.P d.N1 d.k (d.j + 1))⁻¹) * (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ =
      d.cG.cap.taMaxCoef * logGain d.P d.N1 d.k (d.j + 1) / d.S.Gam d.P d.N1 d.k (d.j + 1) +
        1 / d.S.Gam d.P d.N1 d.k (d.j + 1) +
        (1 + 1 / logGain d.P d.N1 d.k (d.j + 1)) / d.S.Gam d.P d.N1 d.k (d.j + 1) := by ring
  rw [e]
  exact key

/-- `Γ > 0` and the ramp is done before growth ends: `t_in + 1 / Γ ≤ t_a`. -/
private theorem hitLower_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (lam : ℝ) :
    0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) +
          ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) := by
  rw [famR_Gam, famR_tIn_eq, famR_tA_eq]
  exact RampDoneStanding.ramp_done_of_standing d hst hst.hitsGap hC

/-- The hit bounds with `taMaxCoef = 1 + kTau εs`: the growth time bound, the stage length bound and
`t_b - t_in ≤ C_S / σ_{j-1}`. -/
theorem hitBox_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (hτ : d.cG.cap.taMaxCoef = 1 + d.L.kTau * d.epsS) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) -
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) ≤
        (1 + d.L.kTau * d.epsS) * (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) /
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1)) ∧
      (1 + d.L.kTau * d.epsS) * (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) /
            (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1)) +
          ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ +
          (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) *
            ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤
        d.W.CS / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 2) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1) -
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) ≤
        d.W.CS / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 2) := by
  rw [famR_tA_eq, famR_tIn_eq, famR_tB_eq, famR_Gam, famR_sigma, ← hτ]
  refine ⟨ta_sub_tIn_le_letters d hst hC, fit_line d hst, ?_⟩
  rw [show d.j + 1 - 2 = d.j - 1 by omega]
  exact StageLenUpper.stageLen_upper d hst hC

/-- The hit in box form: `hitBox_of_standing` together with `Γ > 0` and `t_in + 1 / Γ ≤ t_a`. -/
theorem hitBox5_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (hτ : d.cG.cap.taMaxCoef = 1 + d.L.kTau * d.epsS) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) -
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) ≤
        (1 + d.L.kTau * d.epsS) * (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) /
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1)) ∧
      (1 + d.L.kTau * d.epsS) * (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) /
            (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1)) +
          ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ +
          (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) *
            ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤
        d.W.CS / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 2) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1) -
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) ≤
        d.W.CS / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).sigma (d.j + 1 - 2) ∧
      0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1) +
          ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) := by
  obtain ⟨h1, h2, h3⟩ := hitBox_of_standing d hst hC hτ lam
  obtain ⟨h4, h5⟩ := hitLower_of_standing d hst hC lam
  exact ⟨h1, h2, h3, h4, h5⟩

end AffineCore.Construction.StageAnalysis.GrowthHitBox
