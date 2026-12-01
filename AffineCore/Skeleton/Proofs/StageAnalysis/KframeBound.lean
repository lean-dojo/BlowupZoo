/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Interface.Proofs.DeliveredFrameRelations
import AffineCore.Skeleton.Framework.ReadoutDict

public import AffineCore.Skeleton.Statement.StageAnalysis.Accumulation
import AffineCore.Skeleton.Statement.StageAnalysis.Comparison
import AffineCore.Skeleton.Framework.StageAux.Stage1Isometry
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Framework.ODE.Mat2Mathlib
import AffineCore.Skeleton.Proofs.StageAnalysis.Accumulation
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The frame bound

We prove `KframeBoundClosed`: under the standing hypotheses, with no defaulted stage and the steps
and facts it lists, the flow maps of every layer obey the frame bound. The proof applies the
comparison of Lemma 4.4(c), `‖M(t₁)‖ ≤ ζ_hi (1 + 2 ζ_lo⁻² ∫ ‖sym D‖) + ζ_lo⁻¹`, on the stage
windows, and Proposition 4.6 on the first stage.
-/

public section

noncomputable section

open Set MeasureTheory BoussinesqBlowup

namespace AffineCore.StageAnalysis

namespace KframeBoundClosed

/-- A time `t ≥ τ m` before some later `τ (n + 1)` lies in a stage interval `[τ n, τ (n + 1))` with
`n ≥ m`. -/
private theorem cover {τ : ℕ → ℝ} {m : ℕ} {t : ℝ} (hmt : τ m ≤ t)
    (hex : ∃ n, m ≤ n ∧ t < τ (n + 1)) : ∃ n, m ≤ n ∧ τ n ≤ t ∧ t < τ (n + 1) := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  have hge : m ≤ Nat.find hex := (Nat.find_spec hex).1
  by_cases h : Nat.find hex = m
  · rw [h]
    exact hmt
  · obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show p < Nat.find hex by omega)
    have hmp : m ≤ p := by omega
    rw [hp]
    by_contra hcon
    exact hmin ⟨hmp, not_le.mp hcon⟩

/-- If `C_K ≤ s σ` and `σ ℓ ≤ 1/4` then `C_K ℓ ≤ s/4`, the cell condition of the frame bound. -/
private theorem cell {CK s σ l : ℝ} (hCK : 0 ≤ CK) (hs : 0 < s) (h1 : CK ≤ s * σ)
    (h2 : σ * l ≤ 1 / 4) : CK * l ≤ s / 4 := by
  rcases le_or_gt 0 l with hl | hl
  · calc CK * l ≤ s * σ * l := mul_le_mul_of_nonneg_right h1 hl
      _ = s * (σ * l) := by ring
      _ ≤ s * (1 / 4) := mul_le_mul_of_nonneg_left h2 hs.le
      _ = s / 4 := by ring
  · have : CK * l ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨hCK, hl.le⟩)
    linarith

/-- Lemma 4.4(c) in the form used here: the flow map of layer `m` at time `t` is bounded by
`ζ_hi (1 + 2 ζ_lo⁻² ∫ ‖sym D‖) + ζ_lo⁻¹`, given the covector windows on `[t_in m, t]`. -/
private theorem form (h44 : FlowMapNormBoundStatement) {S : SkeletonReadout} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} {zlo zhi : ℝ} {m : ℕ} {t : ℝ} (hzlo : 0 < zlo) (ht : S.tIn m ≤ t)
    (h0 : S.M m (S.tIn m) = ContinuousLinearMap.id ℝ R2)
    (hder : ∀ u ∈ Ioo (S.tIn m) t, HasDerivAt (S.M m) ((S.Dbelow P N1 k m u).comp (S.M m u)) u)
    (hcM : ContinuousOn (S.M m) (Icc (S.tIn m) t))
    (hcD : ContinuousOn (S.Dbelow P N1 k m) (Icc (S.tIn m) t))
    (hdet : ∀ u ∈ Icc (S.tIn m) t, Mat2.det (S.M m u) ≠ 0)
    (hz : ∀ u, S.zeta m u = Mat2.cotrans (S.M m u) (S.p m)) (hp : ‖S.p m‖ = 1)
    (hwin : ∀ u ∈ Icc (S.tIn m) t, zlo ≤ ‖S.zeta m u‖ ∧ ‖S.zeta m u‖ ≤ zhi) :
    ‖S.M m t‖ ≤ zhi * (1 + 2 * (zlo ^ 2)⁻¹ *
      ∫ u in (S.tIn m)..t,
        ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k m u + Mat2.transpose (S.Dbelow P N1 k m u))‖) + zlo⁻¹ := by
  refine h44 (S.tIn m) t zlo zhi (S.Dbelow P N1 k m) (S.M m) (S.zeta m) (S.p m)
    ⟨⟨ht, hcD, fun u _ ↦ ?_, hcM, hder, h0⟩, hzlo, hp, fun u hu ↦ ?_, hwin⟩
  · rw [← Mat2.tr_eq_trace]
    exact Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow P N1 k S m u
  · have h := Mat2.transpose_comp_cotrans (S.M m u) (hdet u hu)
    have h' := congrArg (fun f : Mat2 ↦ f (S.p m)) h
    rw [hz u]
    change (Mat2.transpose (S.M m u)) (Mat2.cotrans (S.M m u) (S.p m)) = S.p m
    simpa using h'

end KframeBoundClosed

open StageAnalysis.KframeBoundClosed Skeleton.StageAux in
/-- The frame bound holds at every stage of the protocol readout. Derived from Proposition 4.6
(`FirstStageFrameStatement`) and Lemma 4.4(c) (`FlowMapNormBoundStatement`). -/
theorem KframeBoundClosed.proof (h46 : FirstStageFrameStatement) (h44 : FlowMapNormBoundStatement) :
    KframeBoundClosed := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hk hSF hND hH hH6 hH8 _ _ _ hacc
    hloop hJ m hm
  have hchain : ∀ n, 1 ≤ n →
      (Protocol.readout W P N1 k).tIn n < (Protocol.readout W P N1 k).tIn (n + 1) := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := (hH (n + 1) (by omega)).1.times n hn (Nat.lt_succ_self n)
    linarith
  have htB : ∀ n, 1 ≤ n →
      (Protocol.readout W P N1 k).tB n = (Protocol.readout W P N1 k).tIn (n + 1) := fun n hn ↦
    ((hH (n + 1) (by omega)).1.times n hn (Nat.lt_succ_self n)).2.2.2
  have hmono : ∀ a b, 1 ≤ a → a ≤ b →
      (Protocol.readout W P N1 k).tIn a ≤ (Protocol.readout W P N1 k).tIn b := by
    intro a b ha hab
    obtain ⟨K, rfl⟩ : ∃ K, b = a + K := ⟨b - a, by omega⟩
    exact StageAnalysis.AccumulationClosed.mono hchain ha K
  have hcover : ∀ t ∈ (Protocol.readout W P N1 k).Iwin m, ∃ n, m ≤ n ∧
      (Protocol.readout W P N1 k).tIn n ≤ t ∧ t < (Protocol.readout W P N1 k).tIn (n + 1) := by
    intro t ht
    refine cover ht.1 ?_
    obtain ⟨n', hn', htn'⟩ := hacc.2.1 t ht.2
    have hmn' : m < n' := by
      by_contra hle
      have := hmono n' m hn' (not_lt.mp hle)
      exact absurd (htn'.trans_le (this.trans ht.1)) (lt_irrefl t)
    exact ⟨n' - 1, by omega, by rwa [show n' - 1 + 1 = n' by omega]⟩
  have hWwin : ∀ {n : ℕ} {t : ℝ}, 1 ≤ n → (Protocol.readout W P N1 k).tIn n ≤ t →
      t < (Protocol.readout W P N1 k).tIn (n + 1) → t ∈ (Protocol.readout W P N1 k).Wwin n :=
    fun hn h1 h2 ↦ ⟨h1, by rw [htB _ hn]; exact h2.le⟩
  have hrig : ∀ t, (Protocol.readout W P N1 k).tIn 1 ≤ t →
      t < (Protocol.readout W P N1 k).tIn 2 →
      FirstStageFrame P N1 k (Protocol.readout W P N1 k) t := by
    intro t h1 h2
    have h22 : (Protocol.readout W P N1 k).tIn 2 < (Protocol.readout W P N1 k).tA 2 :=
      ((hH 3 (by norm_num)).1.times 2 (by norm_num) (by norm_num)).1
    exact h46 W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hk (hND 1 le_rfl) hSF t
      ⟨h1, (h2.trans h22).le⟩
  have hframe : ∀ t ∈ (Protocol.readout W P N1 k).Iwin m,
      Mat2.det ((Protocol.readout W P N1 k).M m t) = 1 ∧
      ((Protocol.readout W P N1 k).M m t).comp ((Protocol.readout W P N1 k).Minv m t) =
        ContinuousLinearMap.id ℝ R2 ∧
      ((Protocol.readout W P N1 k).Minv m t).comp ((Protocol.readout W P N1 k).M m t) =
        ContinuousLinearMap.id ℝ R2 ∧
      ‖(Protocol.readout W P N1 k).M m t‖ = ‖(Protocol.readout W P N1 k).Minv m t‖ := by
    intro t ht
    obtain ⟨n, hmn, h1, h2⟩ := hcover t ht
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hn1 : n = 1 := by omega
      subst hn1
      have hm1 : m = 1 := by omega
      subst hm1
      obtain ⟨hM, hMinv, _, _, -⟩ := hrig t h1 h2
      rw [hM, hMinv]
      refine ⟨Mat2.det_rot _, ?_, ?_,
        by rw [Stage1Isometry.opNorm_rot, Stage1Isometry.opNorm_rot]⟩
      · rw [Stage1Isometry.rot_comp, add_neg_cancel, Stage1Basics.rot_zero]
      · rw [Stage1Isometry.rot_comp, neg_add_cancel, Stage1Basics.rot_zero]
    · obtain ⟨hd, hc1, hc2, hne, -, -, -⟩ :=
        (hH8 n hn).2.1 m hm hmn t (hWwin (by omega) h1 h2)
      exact ⟨hd, hc1, hc2, hne⟩
  refine ⟨fun _ ↦ hframe, fun hm1 ↦ ?_, fun hm2 ↦ ?_⟩
  · subst hm1
    intro t ht
    obtain ⟨n, hmn, h1, h2⟩ := hcover t ht
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hn1 : n = 1 := by omega
      subst hn1
      obtain ⟨-, -, hnM, hnMinv, -⟩ := hrig t h1 h2
      exact ⟨hnM, hnMinv⟩
    · obtain ⟨-, -, -, hne, hone, -, -⟩ :=
        (hH8 n hn).2.1 1 le_rfl hmn t (hWwin (by omega) h1 h2)
      exact ⟨hone rfl, by rw [← hne]; exact hone rfl⟩
  · intro t ht
    obtain ⟨n, hmn, h1, h2⟩ := hcover t ht
    have hn : 2 ≤ n := hm2.trans hmn
    have htW := hWwin (by omega) h1 h2
    obtain ⟨hII, hmass⟩ := (hH8 n hn).2.2 m hm2 hmn
    obtain ⟨-, -, -, -, -, hbM, hbMinv⟩ := (hH8 n hn).2.1 m hm hmn t htW
    rw [ite_eq_right (by omega)] at hbM hbMinv
    have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (m - 1) :=
      ⟨(hH m hm2).1.sigma_zero, fun j hj hjm ↦
        ⟨(hH m hm2).1.sigma_pos j (by omega), ((hH m hm2).1.clock_all j hj hjm).1,
          ((hH m hm2).1.clock_all j hj hjm).2⟩⟩
    obtain ⟨-, -, hS3, -, -, -, -, hS8, -⟩ := hSF m hclk
    have hs : 0 < (Protocol.readout W P N1 k).sTilt P N1 k m := (hS3.1 m hm2 le_rfl).1
    obtain ⟨-, hσPi, -, -, -, hσℓ, -, -, hCKsσ, hCK2, -⟩ := hS8.1 m hm2 le_rfl
    have hCK0 : 0 ≤ W.CK := by
      have h1 := hW.zetaHi_gt
      have h2 := hW.zetaLo_pos
      change 0 ≤ 2 * W.zetaHi / W.zetaLo ^ 2
      positivity
    have hwin : ∀ u ∈ Icc ((Protocol.readout W P N1 k).tIn m) t,
        W.zetaLo ≤ ‖(Protocol.readout W P N1 k).zeta m u‖ ∧
          ‖(Protocol.readout W P N1 k).zeta m u‖ ≤ W.zetaHi := by
      intro u hu
      obtain ⟨n', hmn', h1', h2'⟩ := hcover u ⟨hu.1, hu.2.trans_lt ht.2⟩
      obtain ⟨hlo, hhi⟩ :=
        ((hH6 n' (hm2.trans hmn')).2.1 m hm hmn' u (hWwin (by omega) h1' h2')).1
      obtain ⟨wlo, whi⟩ := hSE.zetaLen_window
      exact ⟨wlo.trans hlo, hhi.trans whi⟩
    obtain ⟨hcM, -, -, -, -, -, hcD, -⟩ := (hJ n (by omega)).2.2.2.1 m hm hmn
    have hsub : Icc ((Protocol.readout W P N1 k).tIn m) t ⊆
        Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tIn (n + 1)) :=
      Icc_subset_Icc le_rfl h2.le
    have hform := form h44 (zhi := W.zetaHi) hW.zetaLo_pos ht.1
      (hloop.1 m hm).1
      (fun u hu ↦ ((hloop.1 m hm).2.1 u ⟨hu.1.le, hu.2.trans ht.2⟩).1.hasDerivAt
        (mem_nhds_iff.2 ⟨Ioo ((Protocol.readout W P N1 k).tIn m) (Protocol.readout W P N1 k).Tstar,
          Ioo_subset_Ico_self, isOpen_Ioo, hu.1, hu.2.trans ht.2⟩))
      (hcM.continuousOn.mono hsub) (hcD.continuousOn.mono hsub)
      (fun u hu ↦ by rw [(hframe u ⟨hu.1, hu.2.trans_lt ht.2⟩).1]; exact one_ne_zero)
      (fun u ↦ rfl) (Skeleton.ReadoutDict.norm_readout_p W P N1 k hm) hwin
    refine ⟨hII.mono_set ?_, hmass t htW, hform,
      ⟨(le_div_iff₀ hs).mp hbM, (le_div_iff₀ hs).mp hbMinv⟩,
      hs, hCKsσ, hσPi, hCK2, cell hCK0 hs hCKsσ hσℓ⟩
    rw [uIcc_of_le ht.1,
      uIcc_of_le ((hmono m (n + 1) hm (by omega)).trans_eq (htB n (by omega)).symm)]
    exact Icc_subset_Icc le_rfl htW.2

end AffineCore.StageAnalysis
