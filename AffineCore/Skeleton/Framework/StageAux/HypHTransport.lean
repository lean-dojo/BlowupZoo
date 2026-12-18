/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageSchema

public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Skeleton.Framework.ReadoutAt
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.StageAux.Bridge

/-!
# `hypH` is the same for the readout and the family readout

The induction hypothesis `hypH` at stage `m` only reads the readout up to the planting time `tIn m`,
and before that time the family readout of stage `m` at any kick agrees with the readout
(`agree_le_tIn`). So `hypH` holds for one exactly when it holds for the other
(`hypH_familyReadout_of_readout`, `hypH_readout_of_familyReadout`). The bootstrap `BootB` up to a
time also holds up to every earlier time (`bootB_mono`).
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore.Skeleton.StageAux.HypHTransport

open StageAnalysis

/-- Before `tIn (m - 1)` the layers of a family readout of stage `m` agree with those of the
readout. -/
theorem layerWith_agree_le_tIn (pd : Protocol.ProtocolData) {m : ℕ} (l : ℝ)
    (hidx : Protocol.Readout.stageIndex pd (Protocol.Readout.tIn pd (m - 1)) = m - 1) {t : ℝ}
    (ht : t ≤ Protocol.Readout.tIn pd (m - 1)) (j : ℕ) :
    Protocol.layerWith pd m l j t = Protocol.layerWith pd 0 0 j t := by
  by_cases hfa : Protocol.FamActive pd m t
  · have heq : t = Protocol.Readout.tIn pd (m - 1) := le_antisymm ht hfa.2.1
    by_cases hj : 0 < j ∧ j - 1 < m - 1 + 1
    · rw [Protocol.layerWith_fam pd hfa j hj.1 hj.2, Protocol.layerWith_plain pd 0 j hj.1,
        Protocol.layerAt_eq pd (heq ▸ hidx) (j - 1) hj.2, heq]
      change ((Protocol.Readout.stageSetup pd (m - 1)).family pd.pr pd.th l
          (Protocol.Readout.stageSetup pd (m - 1)).tin).layer ⟨j - 1, hj.2⟩ =
        ((Protocol.Readout.stageSetup pd (m - 1)).traj pd.pr pd.th
          (Protocol.Readout.stageSetup pd (m - 1)).tin).layer ⟨j - 1, hj.2⟩
      rw [Protocol.StageSetup.StageLeaves.family_self, Protocol.traj_tin]
    · unfold Protocol.layerWith
      rw [dite_eq_right (fun h' ↦ hj ⟨h'.2.1, h'.2.2⟩),
        dite_eq_right (fun h' ↦ Protocol.not_famActive_zero pd t h'.1)]
  · rw [Protocol.layerWith_off pd hfa j, Protocol.layerWith_plain_irrel]

/-- Before `tIn (m - 1)` the angle `ψ` of a family readout of stage `m` agrees with that of the
readout. -/
theorem psiWith_agree_le_tIn (pd : Protocol.ProtocolData) {m : ℕ} (l : ℝ)
    (hidx : Protocol.Readout.stageIndex pd (Protocol.Readout.tIn pd (m - 1)) = m - 1)
    (h1 : pd.H0.tin ≤ Protocol.Readout.tIn pd (m - 1)) {t : ℝ}
    (ht : t ≤ Protocol.Readout.tIn pd (m - 1)) :
    Protocol.psiWith pd m l t = Protocol.psiWith pd 0 0 t := by
  by_cases hfa : Protocol.FamActive pd m t
  · have heq : t = Protocol.Readout.tIn pd (m - 1) := le_antisymm ht hfa.2.1
    rw [Protocol.psiWith_fam pd hfa, Protocol.psiWith_plain pd 0 t,
      Protocol.psi_eq pd (heq ▸ hidx) (heq ▸ h1), heq]
    change ((Protocol.Readout.stageSetup pd (m - 1)).family pd.pr pd.th l
        (Protocol.Readout.stageSetup pd (m - 1)).tin).psi =
      ((Protocol.Readout.stageSetup pd (m - 1)).traj pd.pr pd.th
        (Protocol.Readout.stageSetup pd (m - 1)).tin).psi
    rw [Protocol.StageSetup.StageLeaves.family_self, Protocol.traj_tin]
  · rw [Protocol.psiWith_off pd hfa, Protocol.psiWith_plain, Protocol.psiWith_plain]

/-- Interval integrability transfers along functions that agree on `uIcc a b`. -/
private theorem intervalIntegrable_of_eqOn_uIcc {f g : ℝ → ℝ} {a b : ℝ}
    (hfg : ∀ t ∈ uIcc a b, f t = g t) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable g volume a b := by
  constructor
  · exact hf.1.congr_fun (fun t ht ↦ hfg t (Ioc_subset_Icc_self.trans Icc_subset_uIcc ht))
      measurableSet_Ioc
  · exact hf.2.congr_fun (fun t ht ↦ hfg t (Ioc_subset_Icc_self.trans Icc_subset_uIcc' ht))
      measurableSet_Ioc

open Protocol in
/-- Two readouts whose `ψ` and layers agree at time `t` agree at `t` in every field `hypH` reads. -/
private theorem hypH_of_agree_at (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (pd : ProtocolData)
    (m₁ m₂ : ℕ) (l₁ l₂ : ℝ) {t : ℝ} (hψ : psiWith pd m₁ l₁ t = psiWith pd m₂ l₂ t)
    (hL : ∀ j : ℕ, layerWith pd m₁ l₁ j t = layerWith pd m₂ l₂ j t) (j : ℕ) :
    (readoutWith P pd m₁ l₁).psi t = (readoutWith P pd m₂ l₂).psi t ∧
    (readoutWith P pd m₁ l₁).M j t = (readoutWith P pd m₂ l₂).M j t ∧
    (readoutWith P pd m₁ l₁).Minv j t = (readoutWith P pd m₂ l₂).Minv j t ∧
    (readoutWith P pd m₁ l₁).zeta j t = (readoutWith P pd m₂ l₂).zeta j t ∧
    (readoutWith P pd m₁ l₁).phi j t = (readoutWith P pd m₂ l₂).phi j t ∧
    (readoutWith P pd m₁ l₁).Omega j t = (readoutWith P pd m₂ l₂).Omega j t ∧
    (readoutWith P pd m₁ l₁).Pamp j t = (readoutWith P pd m₂ l₂).Pamp j t ∧
    (readoutWith P pd m₁ l₁).rho j t = (readoutWith P pd m₂ l₂).rho j t ∧
    (readoutWith P pd m₁ l₁).Aamp P N1 j t = (readoutWith P pd m₂ l₂).Aamp P N1 j t ∧
    (readoutWith P pd m₁ l₁).vartheta j t = (readoutWith P pd m₂ l₂).vartheta j t ∧
    (readoutWith P pd m₁ l₁).ahat P N1 k j t = (readoutWith P pd m₂ l₂).ahat P N1 k j t ∧
    (readoutWith P pd m₁ l₁).bhat j t = (readoutWith P pd m₂ l₂).bhat j t := by
  have eψ : (readoutWith P pd m₁ l₁).psi t = (readoutWith P pd m₂ l₂).psi t := hψ
  have eM : ∀ j, (readoutWith P pd m₁ l₁).M j t = (readoutWith P pd m₂ l₂).M j t := by
    intro j; change (layerWith pd m₁ l₁ j t).M = (layerWith pd m₂ l₂ j t).M
    rw [hL j]
  have eMinv : ∀ j, (readoutWith P pd m₁ l₁).Minv j t = (readoutWith P pd m₂ l₂).Minv j t := by
    intro j
    change Mat2.transpose (Mat2.cotrans (layerWith pd m₁ l₁ j t).M) =
      Mat2.transpose (Mat2.cotrans (layerWith pd m₂ l₂ j t).M)
    rw [hL j]
  have eζ : ∀ j, (readoutWith P pd m₁ l₁).zeta j t = (readoutWith P pd m₂ l₂).zeta j t := by
    intro j
    change Mat2.cotrans (layerWith pd m₁ l₁ j t).M _ = Mat2.cotrans (layerWith pd m₂ l₂ j t).M _
    rw [hL j]
  have eφ : ∀ j, (readoutWith P pd m₁ l₁).phi j t = (readoutWith P pd m₂ l₂).phi j t := by
    intro j
    change Real.arcsin ((Mat2.unitVec (Mat2.cotrans (layerWith pd m₁ l₁ j t).M _)) 0) =
      Real.arcsin ((Mat2.unitVec (Mat2.cotrans (layerWith pd m₂ l₂ j t).M _)) 0)
    rw [hL j]
  have eΘ : ∀ j, (readoutWith P pd m₁ l₁).Theta j t = (readoutWith P pd m₂ l₂).Theta j t := by
    intro j
    change (layerWith pd m₁ l₁ j t).Theta = (layerWith pd m₂ l₂ j t).Theta
    rw [hL j]
  have eΩ : ∀ j, (readoutWith P pd m₁ l₁).Omega j t = (readoutWith P pd m₂ l₂).Omega j t := by
    intro j
    change (layerWith pd m₁ l₁ j t).Omega = (layerWith pd m₂ l₂ j t).Omega
    rw [hL j]
  have eP : ∀ j, (readoutWith P pd m₁ l₁).Pamp j t = (readoutWith P pd m₂ l₂).Pamp j t := by
    intro j; unfold SkeletonReadout.Pamp; rw [eΘ j]
  have eρ : ∀ j, (readoutWith P pd m₁ l₁).rho j t = (readoutWith P pd m₂ l₂).rho j t := by
    intro j; unfold SkeletonReadout.rho; rw [eζ j]
  have eA : ∀ j, (readoutWith P pd m₁ l₁).Aamp P N1 j t =
      (readoutWith P pd m₂ l₂).Aamp P N1 j t := by
    intro j; unfold SkeletonReadout.Aamp; rw [eζ j, eP j]
  have etilt : ∀ j, (readoutWith P pd m₁ l₁).tilt j t = (readoutWith P pd m₂ l₂).tilt j t := by
    intro j; unfold SkeletonReadout.tilt; rw [eψ, eφ j]
  have eϑ : ∀ j, (readoutWith P pd m₁ l₁).vartheta j t =
      (readoutWith P pd m₂ l₂).vartheta j t := by
    intro j; unfold SkeletonReadout.vartheta; rw [etilt, etilt]
  have eθ : ∀ i j, (readoutWith P pd m₁ l₁).thetaPair i j t =
      (readoutWith P pd m₂ l₂).thetaPair i j t := by
    intro i j; unfold SkeletonReadout.thetaPair; rw [etilt, etilt]
  have eramp : ∀ i, (readoutWith P pd m₁ l₁).ramp P N1 k i t =
      (readoutWith P pd m₂ l₂).ramp P N1 k i t := fun _ ↦ rfl
  have eG : ∀ j, (readoutWith P pd m₁ l₁).calG P N1 k j t =
      (readoutWith P pd m₂ l₂).calG P N1 k j t := by
    intro j
    unfold SkeletonReadout.calG
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eramp, eA, eθ]
  have ea : (readoutWith P pd m₁ l₁).ahat P N1 k j t =
      (readoutWith P pd m₂ l₂).ahat P N1 k j t := by
    unfold SkeletonReadout.ahat; rw [eG, eζ]; rfl
  have eb : (readoutWith P pd m₁ l₁).bhat j t = (readoutWith P pd m₂ l₂).bhat j t := by
    unfold SkeletonReadout.bhat; rw [eζ]; rfl
  exact ⟨eψ, eM j, eMinv j, eζ j, eφ j, eΩ j, eP j, eρ j, eA j, eϑ j, ea, eb⟩

/-- If two readouts agree in `ψ` and every layer up to `tIn m`, `hypH` at stage `m` transfers from
one to the other. -/
private theorem hypH_of_agree (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (pd : Protocol.ProtocolData) (m₁ m₂ : ℕ) (l₁ l₂ : ℝ) (m : ℕ)
    (hag : ∀ t : ℝ, t ≤ (Protocol.readoutWith P pd m₁ l₁).tIn m →
      Protocol.psiWith pd m₁ l₁ t = Protocol.psiWith pd m₂ l₂ t ∧
      ∀ j : ℕ, Protocol.layerWith pd m₁ l₁ j t = Protocol.layerWith pd m₂ l₂ j t)
    (h : hypH W L P ε εs N1 k (Protocol.readoutWith P pd m₁ l₁) m) :
      hypH W L P ε εs N1 k (Protocol.readoutWith P pd m₂ l₂) m := by
  obtain ⟨H, E⟩ := h
  have F := fun t (ht : t ≤ (Protocol.readoutWith P pd m₁ l₁).tIn m) (j : ℕ) ↦
    hypH_of_agree_at P N1 k pd m₁ m₂ l₁ l₂ (hag t ht).1 (hag t ht).2 j
  have eψ := fun t ht ↦ (F t ht 0).1
  have eM := fun t ht j ↦ (F t ht j).2.1
  have eMinv := fun t ht j ↦ (F t ht j).2.2.1
  have eζ := fun t ht j ↦ (F t ht j).2.2.2.1
  have eφ := fun t ht j ↦ (F t ht j).2.2.2.2.1
  have eΩ := fun t ht j ↦ (F t ht j).2.2.2.2.2.1
  have eP := fun t ht j ↦ (F t ht j).2.2.2.2.2.2.1
  have eρ := fun t ht j ↦ (F t ht j).2.2.2.2.2.2.2.1
  have eA := fun t ht j ↦ (F t ht j).2.2.2.2.2.2.2.2.1
  have eϑ := fun t ht j ↦ (F t ht j).2.2.2.2.2.2.2.2.2.1
  have ea := fun t ht j ↦ (F t ht j).2.2.2.2.2.2.2.2.2.2.1
  have eb := fun t ht j ↦ (F t ht j).2.2.2.2.2.2.2.2.2.2.2
  have hm2 := H.two_le
  have tBeq : ∀ j, 1 ≤ j → j < m → (Protocol.readoutWith P pd m₁ l₁).tB j =
      (Protocol.readoutWith P pd m₁ l₁).tIn (j + 1) := fun j hj hjm ↦
    (H.times j hj hjm).2.2.2
  have tIn_lt : ∀ j, 1 ≤ j → j < m → (Protocol.readoutWith P pd m₁ l₁).tIn j <
      (Protocol.readoutWith P pd m₁ l₁).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    rw [← d]; exact a.trans (b.trans c)
  have tIn_le : ∀ i n : ℕ, 1 ≤ i → i ≤ n → n ≤ m → (Protocol.readoutWith P pd m₁ l₁).tIn i ≤
      (Protocol.readoutWith P pd m₁ l₁).tIn n := by
    intro i n hi hin hn
    induction n with
    | zero => omega
    | succ n ih =>
        rcases Nat.lt_or_ge i (n + 1) with hlt | hge
        · exact (ih (by omega) (by omega)).trans (tIn_lt n (by omega) (by omega)).le
        · rw [le_antisymm hin hge]
  have tB_le : ∀ j, 1 ≤ j → j < m → (Protocol.readoutWith P pd m₁ l₁).tB j ≤
      (Protocol.readoutWith P pd m₁ l₁).tIn m := by
    grind
  have tA_le : ∀ j, 1 ≤ j → j < m → (Protocol.readoutWith P pd m₁ l₁).tA j ≤
      (Protocol.readoutWith P pd m₁ l₁).tIn m := fun j hj hjm ↦
    (H.times j hj hjm).2.1.le.trans (((H.times j hj hjm).2.2.1.le).trans (tB_le j hj hjm))
  refine ⟨?_, ?_⟩
  · exact {
      two_le := H.two_le
      times := H.times
      tIn_one := H.tIn_one
      sigma_pos := H.sigma_pos
      sigma_zero := H.sigma_zero
      det_one := fun j hj hjm ↦ by
        rw [← eM ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.det_one j hj hjm
      inv_frame := fun j hj hjm ↦ by
        rw [← eM ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl,
            ← eMinv ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.inv_frame j hj hjm
      norm_frame := fun j hj hjm ↦ by
        rw [← eM ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl,
            ← eMinv ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.norm_frame j hj hjm
      zeta2_floor := fun j hj hjm ↦ by
        rw [← eζ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.zeta2_floor j hj hjm
      zeta_len := fun j hj hjm ↦ by
        rw [← eζ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.zeta_len j hj hjm
      P_pos := fun j hj hjm ↦ by
        rw [← eP ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.P_pos j hj hjm
      psi_abs := by rw [← eψ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.psi_abs
      psi_window := by
        rw [← eψ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.psi_window
      ramp_done := H.ramp_done
      stage_len := H.stage_len
      land_zeta1 := by
        rw [← eζ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.land_zeta1
      land_phi := by rw [← eφ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.land_phi
      land_Omega := by
        rw [← eΩ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.land_Omega
      land_rho := by rw [← eρ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.land_rho
      land_gain := by rw [← eP ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.land_gain
      clock_all := H.clock_all
      clock_sep := H.clock_sep
      land_Aratio := by
        rw [← eA ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl]; exact H.land_Aratio
      rho_anchor := fun j hj hjm ↦ by
        rw [← eρ ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact H.rho_anchor j hj hjm
      gain_anchor := fun j hj hjm ↦ by
        rw [← eP ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact H.gain_anchor j hj hjm
      A_anchor := fun j hj hjm ↦ by
        rw [← eA ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact H.A_anchor j hj hjm
      vartheta_anchor := fun j hj hjm ↦ by
        rw [← eϑ ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j (by omega) (by omega))];
            exact H.vartheta_anchor j hj hjm
      vartheta_upper := fun j hj hjm t ht ↦ by
        rw [← eϑ _ ht.2]; exact H.vartheta_upper j hj hjm t ht
      vartheta_antitone := fun j hj hjm ↦
        (H.vartheta_antitone j hj hjm).congr fun t ht ↦ eϑ _ ht.2 j
      vartheta_lograte := fun j hj hjm t t' h0 htt ht' ↦ by
        rw [← eϑ _ (htt.trans ht'), ← eϑ _ ht']; exact H.vartheta_lograte j hj hjm t t' h0 htt ht'
      vartheta_one := fun t ht ↦ by rw [← eϑ _ ht.2]; exact H.vartheta_one t ht
      Omega_anchor := fun j hj hjm ↦ by
        rw [← eΩ ((Protocol.readoutWith P pd m₂ l₂).tB (j + 1))
            (tB_le (j + 1) (by omega) (by omega))]; exact H.Omega_anchor j hj hjm
      Omega_monotone := fun j hj hjm ↦
        (H.Omega_monotone j hj hjm).congr fun t ht ↦ eΩ _ ht.2 j
      Omega_incr := fun j hj hjm t ht ↦ by
        rw [← eΩ _ ht.2, ← eΩ ((Protocol.readoutWith P pd m₂ l₂).tB (j + 1))
            (tB_le (j + 1) (by omega) (by omega))]
        exact H.Omega_incr j hj hjm t ht
      rho_monotone := fun j hj hjm ↦
        (H.rho_monotone j hj hjm).congr fun t ht ↦ eρ _ ht.2 j
      rho_incr := fun j hj hjm t ht ↦ by
        rw [← eρ _ ht.2, ← eρ ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact H.rho_incr j hj hjm t ht
      P_pos_after := fun j hj hjm t ht ↦ by
        rw [← eP _ ht.2]; exact H.P_pos_after j hj hjm t ht
      logP := fun j hj hjm t ht ↦ by
        rw [← eP _ ht.2, ← eP ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact H.logP j hj hjm t ht
      Aratio_old := fun j hj hjm t ht ↦ by
        rw [← eA _ ht.2, ← eA ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact H.Aratio_old j hj hjm t ht
      past_phi := fun j hj hjm t ht ↦ by
        rw [← eφ _ ht.2]; exact H.past_phi j hj hjm t ht
      past_Omega := fun j hj hjm t ht ↦ by
        rw [← eΩ _ (ht.2.trans (tB_le (j + 1) (by omega) (by omega)))]
        exact H.past_Omega j hj hjm t ht
      rigid_base := fun t ht ↦ by rw [← eζ _ ht.2]; exact H.rigid_base t ht
      shear_mass := fun j hj hjm ↦ by
        obtain ⟨h1, h2, h3⟩ := H.shear_mass j hj hjm
        have hb : (Protocol.readoutWith P pd m₁ l₁).tB j ≤
            (Protocol.readoutWith P pd m₁ l₁).tIn m := tB_le j (by omega) (by omega)
        have hI :
            ∀ t ∈ uIcc ((Protocol.readoutWith P pd m₁ l₁).tIn j)
            ((Protocol.readoutWith P pd m₁ l₁).tB j),
            |(Protocol.readoutWith P pd m₁ l₁).Omega (j - 1) t| =
                |(Protocol.readoutWith P pd m₂ l₂).Omega (j - 1) t| := by
          intro t ht
          rw [uIcc_of_le ((H.times j (by omega) (by omega)).1.le.trans
            (((H.times j (by omega) (by omega)).2.1.le.trans
              (H.times j (by omega) (by omega)).2.2.1.le)))] at ht
          rw [eΩ _ (ht.2.trans hb)]
        have hI1 :
              ∀ t ∈ uIcc ((Protocol.readoutWith P pd m₁ l₁).tOne j)
              ((Protocol.readoutWith P pd m₁ l₁).tB j),
            |(Protocol.readoutWith P pd m₁ l₁).Omega (j - 1) t| =
                |(Protocol.readoutWith P pd m₂ l₂).Omega (j - 1) t| := by
          intro t ht
          rw [uIcc_of_le (H.times j (by omega) (by omega)).2.2.1.le] at ht
          rw [eΩ _ (ht.2.trans hb)]
        have hI2 :
              ∀ t ∈ uIcc ((Protocol.readoutWith P pd m₁ l₁).tIn j)
              ((Protocol.readoutWith P pd m₁ l₁).tOne j),
            |(Protocol.readoutWith P pd m₁ l₁).Omega (j - 1) t| =
                |(Protocol.readoutWith P pd m₂ l₂).Omega (j - 1) t| := by
          intro t ht
          rw [uIcc_of_le ((H.times j (by omega) (by omega)).1.le.trans
            (H.times j (by omega) (by omega)).2.1.le)] at ht
          rw [eΩ _ ((ht.2.trans (H.times j (by omega) (by omega)).2.2.1.le).trans hb)]
        refine ⟨intervalIntegrable_of_eqOn_uIcc hI h1, ?_, ?_⟩
        · exact (intervalIntegral.integral_congr hI1) ▸ h2
        · exact (intervalIntegral.integral_congr hI2) ▸ h3 }
  · exact {
      Omega_incr_eps := fun j hj hjm ↦ by
        rw [← eΩ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl,
            ← eΩ ((Protocol.readoutWith P pd m₂ l₂).tB (j + 1))
            (tB_le (j + 1) (by omega) (by omega))]
        exact E.Omega_incr_eps j hj hjm
      rho_incr_eps := fun j hj hjm ↦ by
        rw [← eρ ((Protocol.readoutWith P pd m₂ l₂).tIn m) le_rfl,
            ← eρ ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact E.rho_incr_eps j hj hjm
      logP_eps := fun j hj hjm t ht ↦ by
        rw [← eP _ ht.2, ← eP ((Protocol.readoutWith P pd m₂ l₂).tB j) (tB_le j hj (by omega))];
            exact E.logP_eps j hj hjm t ht
      tail_mass := fun j hj hjm ↦ by
        obtain ⟨h1, h2⟩ := E.tail_mass j hj hjm
        have ha : (Protocol.readoutWith P pd m₁ l₁).tA (j + 1) ≤
            (Protocol.readoutWith P pd m₁ l₁).tIn m := tA_le (j + 1) (by omega) (by omega)
        have hI :
            ∀ t ∈ uIcc ((Protocol.readoutWith P pd m₁ l₁).tA (j + 1))
            ((Protocol.readoutWith P pd m₁ l₁).tIn m),
            |(Protocol.readoutWith P pd m₁ l₁).ahat P N1 k j t| +
                |(Protocol.readoutWith P pd m₁ l₁).bhat j t| =
              |(Protocol.readoutWith P pd m₂ l₂).ahat P N1 k j t| +
                  |(Protocol.readoutWith P pd m₂ l₂).bhat j t| := by
          intro t ht
          rw [uIcc_of_le ha] at ht
          rw [ea _ ht.2, eb _ ht.2]
        exact ⟨intervalIntegrable_of_eqOn_uIcc hI h1, (intervalIntegral.integral_congr hI) ▸ h2⟩ }

/-- Before `tIn m` the family readout of stage `m` at any kick agrees with the readout. -/
theorem agree_le_tIn (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ}
    (hm : 1 ≤ m) (lam : ℝ)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn m) = m - 1)
    (h1 : 1 ≤ (Protocol.readout W P N1 k).tIn m) {t : ℝ}
    (ht : t ≤ (Protocol.readout W P N1 k).tIn m) :
    Protocol.psiWith (Protocol.protocolData W.CS P N1 k) m lam t =
      Protocol.psiWith (Protocol.protocolData W.CS P N1 k) 0 0 t ∧
    ∀ j : ℕ, Protocol.layerWith (Protocol.protocolData W.CS P N1 k) m lam j t =
      Protocol.layerWith (Protocol.protocolData W.CS P N1 k) 0 0 j t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have htin : (Protocol.readout W P N1 k).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1 - 1) := by
    rfl
  rw [htin] at hidx h1 ht
  exact ⟨psiWith_agree_le_tIn (Protocol.protocolData W.CS P N1 k) lam hidx
      (by rw [Bridge.protocolData_tin]; exact h1) ht,
    fun j ↦ layerWith_agree_le_tIn (Protocol.protocolData W.CS P N1 k) lam hidx ht j⟩

/-- `hypH` at stage `m` for the readout gives it for the family readout at any kick. -/
theorem hypH_familyReadout_of_readout (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn m) = m - 1)
    (h1 : 1 ≤ (Protocol.readout W P N1 k).tIn m)
    (h : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m) :
    hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m :=
  hypH_of_agree W L P ε εs N1 k (Protocol.protocolData W.CS P N1 k) 0 m 0 lam m
    (fun _ ht ↦ ⟨(agree_le_tIn W P N1 k hm lam hidx h1 ht).1.symm,
      fun j ↦ ((agree_le_tIn W P N1 k hm lam hidx h1 ht).2 j).symm⟩) h

/-- `hypH` at stage `m` for a family readout gives it for the readout. -/
theorem hypH_readout_of_familyReadout (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ)
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn m) = m - 1)
    (h1 : 1 ≤ (Protocol.readout W P N1 k).tIn m)
    (h : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m) :
    hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m :=
  hypH_of_agree W L P ε εs N1 k (Protocol.protocolData W.CS P N1 k) m 0 lam 0 m
    (fun _ ht ↦ agree_le_tIn W P N1 k hm lam hidx h1 ht) h

/-- `hypH` at stage `m` puts its planting time after `1`. -/
theorem one_le_tIn (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) {m : ℕ} (h : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m) :
      1 ≤ (Protocol.readout W P N1 k).tIn m := by
  have H := h.1
  have tIn_lt : ∀ j, 1 ≤ j → j < m → (Protocol.readout W P N1 k).tIn j <
      (Protocol.readout W P N1 k).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    rw [← d]; exact a.trans (b.trans c)
  have tIn_le : ∀ n : ℕ, 1 ≤ n → n ≤ m → (Protocol.readout W P N1 k).tIn 1 ≤
      (Protocol.readout W P N1 k).tIn n := by
    intro n hn hnm
    induction n with
    | zero => omega
    | succ n ih =>
        rcases Nat.lt_or_ge 1 (n + 1) with hlt | hge
        · exact (ih (by omega) (by omega)).trans (tIn_lt n (by omega) (by omega)).le
        · rw [show n + 1 = 1 by omega]
  rw [← H.tIn_one]
  exact tIn_le m (by have := H.two_le; omega) le_rfl

/-- Under `hypH` at stage `m` with a nondegenerate window, the stage index at `tIn m` is `m - 1`. -/
theorem stageIndex_tIn_of_hypH (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (h : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hlt : (Protocol.readout W P N1 k).tIn m < (Protocol.readout W P N1 k).tB m) :
    Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      ((Protocol.readout W P N1 k).tIn m) = m - 1 := by
  have H := h.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := H.two_le; omega⟩
  have tIn_lt : ∀ j, 1 ≤ j → j < n + 1 → (Protocol.readout W P N1 k).tIn j <
      (Protocol.readout W P N1 k).tIn (j + 1) := by
    intro j hj hjm
    obtain ⟨a, b, c, d⟩ := H.times j hj hjm
    rw [← d]; exact a.trans (b.trans c)
  have tIn_le : ∀ i l : ℕ, 1 ≤ i → i ≤ l → l ≤ n + 1 → (Protocol.readout W P N1 k).tIn i ≤
      (Protocol.readout W P N1 k).tIn l := by
    intro i l hi hil hl
    induction l with
    | zero => omega
    | succ l ih =>
        rcases Nat.lt_or_ge i (l + 1) with hlt' | hge
        · exact (ih (by omega) (by omega)).trans (tIn_lt l (by omega) (by omega)).le
        · rw [le_antisymm hil hge]
  rw [Nat.add_sub_cancel]
  refine Protocol.stageIndex_eq_of_chain (Protocol.protocolData W.CS P N1 k) (fun i hi ↦ ?_) ?_
  · rw [← Bridge.readout_tIn_succ]
    exact tIn_le (i + 1) (n + 1) (by omega) (by omega) le_rfl
  · rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tB_eq_tIn_succ]
    exact hlt

/-- `hypH_familyReadout_of_readout` with the hypotheses read off `hypH` and a nondegenerate
window. -/
theorem hypH_familyReadout_of_readout_of_lt (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (lam : ℝ)
    (hlt : (Protocol.readout W P N1 k).tIn m < (Protocol.readout W P N1 k).tB m)
    (h : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m) :
    hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m :=
  hypH_familyReadout_of_readout W L P ε εs N1 k (by have := h.1.two_le; omega) lam
    (stageIndex_tIn_of_hypH W L P ε εs N1 k h hlt) (one_le_tIn W L P ε εs N1 k h) h

/-- The bootstrap boxes up to `t''` give them up to any earlier time `t' ≤ t''`. -/
theorem bootB_mono {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t' t'' : ℝ} (h : BootB W P ε N1 k S m t'') (ht : t' ≤ t'') :
    BootB W P ε N1 k S m t' :=
  ⟨fun t hts ↦ h.1 t ⟨hts.1, hts.2.trans ht⟩, fun t hts ↦ h.2 t ⟨hts.1, hts.2.trans ht⟩⟩

end AffineCore.Skeleton.StageAux.HypHTransport
