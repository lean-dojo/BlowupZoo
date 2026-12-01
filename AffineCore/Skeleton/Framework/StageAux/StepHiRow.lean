/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.RunGlue

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.HoldGeneric
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.Stage1Readout
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline

/-!
# Step H (i) from its mass slot

Step H (i) describes the hold of layer `m` after its landing, on `[tB m, tA (m + 1)]`: the angle
rate is the feedback of layer `m`, the layer stays flat with no vorticity and constant amplitude,
and the mass `∫ |ahat_m|` over the hold is at most `(1 + kHoldMass εs) sin s_m`.
`holdAfterLandingStatement_of_massSlot` proves the closed form `HoldAfterLandingStatement` once the
mass bound is known for `m ≥ 2` (the slot `HoldAfterLandingMassSlot`). The first stage takes its
mass bound from Proposition 4.12.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace StepHiRow

open StageAnalysis

/-- The mass part of step H (i) for `m ≥ 2` under the hypotheses of the hold: `∫ |ahat_m|` over
`[tB m, tA (m + 1)]` is at most `(1 + kHoldMass εs) sin s_m`. -/
@[expose] def HoldAfterLandingMassSlot : Prop :=
  ClosedForHold 2 fun W L P _ εs N1 k m ↦
    (∫ t in ((Protocol.readout W P N1 k).tB m)..((Protocol.readout W P N1 k).tA (m + 1)),
        |(Protocol.readout W P N1 k).ahat P N1 k m t|) ≤
      (1 + L.kHoldMass * εs) * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k m)

open Protocol

/-- From stage `2` on, the steering rate `Lam` is the log gain. -/
theorem Lam_eq_logGain (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m) :
    SkeletonReadout.Lam P N1 k m = logGain P N1 k m := by
  unfold SkeletonReadout.Lam steerRate
  rw [ite_eq_right (by omega)]

/-- Step H (i) at every stage, `HoldAfterLandingStatement`, from the mass slot. -/
theorem holdAfterLandingStatement_of_massSlot (hslot : HoldAfterLandingMassSlot) :
    HoldAfterLandingStatement := by
  intro W L P ε εs N1 k hW hLv hLD hP hPC hε hεle hεs hse hk hsf m hm hnd hH hidx hGEB
      hGhb h413 hcl hvi
    h412 h411 hlv hclk
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hmass :
      (∫ t in ((Protocol.readout W P N1 k).tB
        (n + 1))..((Protocol.readout W P N1 k).tA (n + 1 + 1)),
      |(Protocol.readout W P N1 k).ahat P N1 k (n + 1) t|) ≤
      (1 + L.kHoldMass * εs) * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 1)) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      obtain ⟨-, -, -, -, -, -, hg⟩ := h412
      rw [Stage1Readout.sTilt_one]
      exact hg.2.2.1
    · exact hslot W L P ε εs N1 k hW hLv hLD hP hPC hε hεle hεs hse hk hsf (n + 1) (by omega)
          hnd hH hidx hGEB
        hGhb h413 hcl hvi h412 h411 hlv hclk
  obtain ⟨hΓ, hΛ, -, hsin, -, hN1, -⟩ :=
    StageAnalysis.HoldTimelineStatement.rates_pos W L P ε εs N1 k (Protocol.readout W P N1 k)
        hse hsf (n + 2)
    (by omega) hH
  have hGam := StageAnalysis.HoldTimelineStatement.inputs_Gam W P N1 k n
  have hLam := StageAnalysis.HoldTimelineStatement.inputs_Lam W P N1 k n
  have H : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).RegularInputs
      (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th := by
    refine ReadoutAlong.regularInputs_protocolData W hP N1 k (n + 1)
        (StageAnalysis.HoldTimelineStatement.N_ne_zero P hN1) ?_ ?_ ?_
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
      rw [hGam]
      exact hΓ.le
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam
      rw [hLam]
      exact hΛ.le
    · change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).blendLen /
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam
      rw [hGam]
      exact div_nonneg zero_le_one hΓ.le
  have hmax : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
    change 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).lamMax
    rw [StageAnalysis.HoldTimelineStatement.inputs_lamMax]
    change 0 ≤ steerRange P (n + 2) (logGain P N1 k (n + 2))
        ((Protocol.readout W P N1 k).sigma (n + 2 - 2))
      ((Protocol.readout W P N1 k).sigma (n + 2 - 1))
    unfold steerRange
    rw [ite_eq_right (by omega)]
    have := hP.cLam_pos
    exact (mul_pos (mul_pos this hΛ) hsin).le
  have hlam : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).lam
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th ∈
        Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 2)) := by
    rw [← StageAnalysis.HoldTimelineStatement.inputs_lamMax]
    exact RunGlue.selected_lam_mem _ hmax
  obtain ⟨hboot, -, -⟩ := hcl _ hlam
  have htB : (Protocol.readout W P N1 k).tB (n + 1) =
      Readout.tIn (protocolData W.CS P N1 k) (n + 1) := by
    rfl
  have htB2 : (Protocol.readout W P N1 k).tB (n + 2) =
      Readout.tB (protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tB_succ W P N1 k (n + 1)
  have hAOne : (Protocol.readout W P N1 k).tA (n + 2) <
      (Protocol.readout W P N1 k).tOne (n + 2) := by
    rw [StageAnalysis.HoldTimelineStatement.tOne W P N1 k (n + 1), hGam]
    exact lt_add_of_pos_right _ (by positivity)
  have hOneB : (Protocol.readout W P N1 k).tOne (n + 2) <
      (Protocol.readout W P N1 k).tB (n + 2) := by
    rw [StageAnalysis.HoldTimelineStatement.tB W P N1 k (n + 1), hGam]
    have : 0 < steerRate P (n + 1 + 1) (logGain P N1 k (n + 1 + 1)) := hΛ
    exact lt_add_of_pos_right _ (by positivity)
  have hsign :
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tB (n + 1)) ((Protocol.readout W P N1 k).tA (n + 2)),
      ∀ i : Fin (n + 2), i.val < n →
        0 < (Readings.zeta (Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).P
          ((Readout.stageOut (protocolData W.CS P N1 k) (n + 1)).traj t) i) 1 := by
    intro t ht i hi
    have hw : Readout.tIn (protocolData W.CS P N1 k) (n + 1) ≤ t ∧
        t ≤ Readout.tB (protocolData W.CS P N1 k) (n + 1) :=
      ⟨htB.ge.trans ht.1, by rw [← htB2]; exact (ht.2.trans hAOne.le).trans hOneB.le⟩
    obtain ⟨-, hmid, -⟩ := hboot.2 t ⟨by rw [← htB2] at hw; exact (htB ▸ ht.1 : _),
        (ht.2.trans hAOne.le).trans hOneB.le⟩
    obtain ⟨-, -, hfloor⟩ := hmid (i.val + 1) (by omega) (by omega)
    rw [Bridge.familyReadout_zeta_eq W P N1 k _ hw i] at hfloor
    exact (by norm_num : (0 : ℝ) < 1 / 16).trans hfloor
  have hHH := hH.1
  have h0 : (protocolData W.CS P N1 k).H0.tin ≤ Readout.tIn (protocolData W.CS P N1 k) (n + 1) := by
    rw [Bridge.protocolData_tin, ← Bridge.readout_tIn_one W P N1 k,
        ← Bridge.readout_tIn_succ W P N1 k (n + 1)]
    exact HoldGeneric.tIn_one_le_of_times hHH.times (n + 1) le_rfl
  have hland : ((Protocol.readout W P N1 k).zeta (n + 1) ((Protocol.readout W P N1 k).tIn (n + 2)))
      0 = 0 :=
    hHH.land_zeta1
  have hΩ : (Protocol.readout W P N1 k).Omega (n + 1)
      ((Protocol.readout W P N1 k).tIn (n + 2)) = 0 :=
    hHH.land_Omega
  have hσ : 0 < (Protocol.readout W P N1 k).sigma n := hHH.sigma_pos n (by omega)
  exact HoldGeneric.holdAfterLanding_of_parts L P εs N1 k _ (n + 1)
    (HoldGeneric.hold_pointwise W P N1 k n H hnd h0 hidx hland hΩ hsign)
    (HoldGeneric.ahat_intervalIntegrable W P N1 k n H hnd h0 hidx hσ).2 hmass

end StepHiRow
end StageAux
end Skeleton
end AffineCore
