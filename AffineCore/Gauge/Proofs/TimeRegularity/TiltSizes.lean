/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import AffineCore.Skeleton.Proofs.StageAnalysis.FeedbackForms

/-!
# Order zero size Z5: the tilts by phase

In the steer the new tilt is at most `C_φ ϖ_l` and the previous one at most `(C_φ + C_ϑ) ϖ_l`, and
in growth and blend the new tilt lies in `[-ε s_l, (C_ϑ + ε) s_l]`. At the first stage the steer
tilt is `arcsin` of the prescription, which is at most `z_+` (`SizesZ5Closed.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore.TimeRegularity

open AffineCore.StageAnalysis

namespace SizesZ5Closed

/-- In polar form `(ζ_j)₀ = |ζ_j| sin φ_j` on the window. -/
private theorem zeta_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ S.Iwin j) : (S.zeta j t) 0 = ‖S.zeta j t‖ * Real.sin (S.phi j t) := by
  have h := congrArg (fun v : BoussinesqBlowup.R2 ↦ v 0) (hS.zeta_polar hj ht).1
  simp only [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1] at h
  exact h

/-- During growth the previous tilt `φ_{l-1}` vanishes. -/
private theorem growth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hW : W.Valid) (hS : ReadoutFacts W P ε N1 k S) {l : ℕ}
    (hl : 2 ≤ l) {t : ℝ}
    (ht : t ∈ S.Gwin l) : S.phi (l - 1) t = 0 := by
  have hl1 : 1 ≤ l - 1 := by omega
  have hsucc : l - 1 + 1 = l := by omega
  have hB : S.tB (l - 1) = S.tIn l := by rw [hS.tB_eq_tIn_succ hl1, hsucc]
  have htI : t ∈ S.Iwin (l - 1) :=
    TimeRegularity.SizesZ2Closed.mem_Iwin hS hl1 (by omega) ht.1
      (ht.2.trans ((hS.tA_lt_tOne (by omega)).le.trans
      (hS.tOne_lt_tB (by omega)).le))
  refine hS.phi_eq_zero_of_zeta_zero hW hl1 htI
    (hS.hold_zero hl1 ⟨hB.le.trans (le_of_eq rfl |>.trans ht.1), ?_⟩).2
  rw [hsucc]; exact ht.2

/-- During the first growth and blend the base tilt vanishes. -/
private theorem stage_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {t : ℝ} (h1 : S.tIn 1 ≤ t)
    (h2 : t ≤ S.tOne 1) :
    S.tilt 0 t = 0 := by
  have h0 : (0 : ℝ) ≤ t := by linarith [hS.tIn_one]
  change (if (0 : ℕ) = 0 then -S.psi t else S.phi 0 t) = 0
  rw [ite_eq_left rfl, hS.a.2.2.2 t ⟨h0, h2⟩, neg_zero]

/-- During the second growth and blend the first tilt vanishes. -/
private theorem stage_two {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {t : ℝ} (h1 : S.tIn 2 ≤ t)
    (h2 : t ≤ S.tOne 2) :
    S.phi 1 t = 0 := by
  have htI : t ∈ S.Iwin 1 :=
    TimeRegularity.SizesZ2Closed.mem_Iwin hS le_rfl (by norm_num) h1
      (h2.trans (hS.tOne_lt_tB (by norm_num)).le)
  have h01 := hS.theta01 htI
  have hpsi : S.psi t = P.sStar :=
    hS.e.2.2.2.2.2.2.2.2.1 t ⟨by rw [hS.tB_eq_tIn_succ le_rfl]; exact h1, h2⟩
  simp [SkeletonReadout.thetaPair, SkeletonReadout.tilt] at h01
  linarith

/-- The first steer prescription is at most `z_+`. -/
private theorem Zsteer_bound {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hW : W.Valid) (hP : P.Admissible) (hC : P.Compatible W)
    (hS : ReadoutFacts W P ε N1 k S) (t : ℝ) :
    ‖S.Zsteer P N1 k 1 t‖ ≤ P.zPlus := by
  have hcL : 1 ≤ P.cLam := by linarith [hW.vbar_gt, hC.vbar_lt_cLam]
  have hH2 : 1 ≤ P.H2 := hP.one_le_H2
  have hL1 : 2 * P.cLam * P.H2 ≤ P.Lambda1 := hC.Lambda1_ge
  have hsin0 : 0 ≤ Real.sin P.sStar :=
    Real.sin_nonneg_of_nonneg_of_le_pi hP.sStar_pos.le
      (by linarith [hP.sStar_lt_one, Real.pi_gt_three])
  have hG : 0 < S.Gam P N1 k 1 := hS.Gam_pos le_rfl
  have hLam : 0 < SkeletonReadout.Lam P N1 k 1 := hS.Lam_pos le_rfl
  have ht1I : S.tOne 1 ∈ S.Iwin 1 :=
    TimeRegularity.SizesZ2Closed.mem_Iwin hS le_rfl le_rfl
      ((hS.tIn_lt_tA le_rfl).le.trans (hS.tA_lt_tOne le_rfl).le)
      (hS.tOne_lt_tB le_rfl).le
  have hcoef : (S.zeta 1 (S.tOne 1)) 0 = Real.sin P.sStar := by
    rw [zeta_one hS le_rfl ht1I, hS.zeta_one_unit ht1I, one_mul]
    have h01 := hS.theta01 ht1I
    have ha1 := hS.tIn_lt_tA (m := 1) le_rfl
    have ha2 := hS.tA_lt_tOne (m := 1) le_rfl
    have h0t : (0 : ℝ) ≤ S.tOne 1 := by linarith [hS.tIn_one]
    have hpsi : S.psi (S.tOne 1) = 0 := hS.a.2.2.2 _ ⟨h0t, le_rfl⟩
    simp only [SkeletonReadout.thetaPair, SkeletonReadout.tilt, one_ne_zero, ↓reduceIte,
        hpsi, neg_zero, sub_zero] at h01
    rw [h01]
  have hlam0 : 0 ≤ S.lam 1 := (hS.lam_range le_rfl).1
  have hlam1 : S.lam 1 ≤ P.Lambda1 * Real.sin P.sStar := ((hS.plus 1 le_rfl).2.2.2.2.2.2.1 rfl).2
  have heta0 : ∀ y, 0 ≤ P.eta y := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · rw [hP.eta_zero y hy]
    · rw [← hP.eta_zero 0 le_rfl]; exact hP.eta_mono hy.le
  have heta1 : ∀ y, P.eta y ≤ 1 := fun y ↦ by
    rcases le_or_gt 1 y with hy | hy
    · rw [hP.eta_one y hy]
    · rw [← hP.eta_one 1 le_rfl]; exact hP.eta_mono hy.le
  have heta2z : ∀ x, x ≤ 0 → P.eta2 x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by have := (hP.eta2_support hm).1; linarith
  have hz1 : Real.sin P.sStar ≤ P.zPlus := by
    unfold DesignParams.zPlus
    have a1 : 2 ≤ P.Lambda1 := by nlinarith [hL1, hcL, hH2]
    have a2 : 2 ≤ P.cLam * P.Lambda1 := by nlinarith
    have a3 : 2 ≤ P.cLam * P.Lambda1 * P.H2 := by nlinarith
    nlinarith
  have hz2 : P.Lambda1 * Real.sin P.sStar * P.H2 ≤ P.zPlus := by
    unfold DesignParams.zPlus
    have : 0 ≤ P.Lambda1 * Real.sin P.sStar * P.H2 := by
      have := hP.Lambda1_pos
      positivity
    nlinarith
  rw [Real.norm_eq_abs]
  unfold SkeletonReadout.Zsteer SkeletonReadout.ZsteerAt
  rw [hcoef, hS.zeta_one_unit ht1I, mul_one]
  set y := S.Gam P N1 k 1 * (t - S.tOne 1) with hy
  have harg : SkeletonReadout.Lam P N1 k 1 * S.Gam P N1 k 1 * (t - S.tOne 1 - (S.Gam P N1 k 1)⁻¹) =
      SkeletonReadout.Lam P N1 k 1 * (y - 1) := by grind
  rw [harg]
  rcases le_or_gt 1 y with h1y | h1y
  · rw [hP.eta_one y h1y, sub_self, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hlam0]
    calc S.lam 1 * |P.eta2 (SkeletonReadout.Lam P N1 k 1 * (y - 1))|
        ≤ P.Lambda1 * Real.sin P.sStar * P.H2 :=
          mul_le_mul hlam1 (hP.eta2_bound _) (abs_nonneg _) (hlam0.trans hlam1)
      _ ≤ P.zPlus := hz2
  · rw [heta2z _ (mul_nonpos_of_nonneg_of_nonpos hLam.le (by linarith)), mul_zero,
        sub_zero, abs_mul,
      abs_of_nonneg hsin0, abs_of_nonneg (by linarith [heta1 y])]
    calc Real.sin P.sStar * (1 - P.eta y) ≤ Real.sin P.sStar * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [heta0 y]) hsin0
      _ ≤ P.zPlus := by rw [mul_one]; exact hz1

/-- Z5 at stage `l` from the facts of Lemma S and Lemma 4.1 (iv). -/
private theorem core {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hW : W.Valid) (hP : P.Admissible) (hC : P.Compatible W) (hε0 : 0 < ε)
    (hS : ReadoutFacts W P ε N1 k S) (h41iv : FeedbackForms P N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    SizesZ5 W P ε N1 k S l := by
  have ha : ∀ t ∈ S.Gwin l, S.tilt (l - 1) t = 0 := by
    intro t ht
    rcases Nat.lt_or_ge l 2 with hl2 | hl2
    · obtain rfl : l = 1 := by omega
      exact stage_one hS ht.1 (ht.2.trans (hS.tA_lt_tOne le_rfl).le)
    · have hne : l - 1 ≠ 0 := by omega
      change (if l - 1 = 0 then -S.psi t else S.phi (l - 1) t) = 0
      rw [ite_eq_right hne]; exact growth hW hS hl2 ht
  refine ⟨ha, fun hl2 t ht ↦ ?_, fun hl3 t ht ↦ ?_, fun hl2 ↦
      ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun hl1 t ht ↦ ?_⟩
  · rcases Nat.lt_or_ge l 2 with hlt | hge
    · obtain rfl : l = 1 := by omega
      exact stage_one hS ((hS.tIn_lt_tA le_rfl).le.trans ht.1) ht.2
    · obtain rfl : l = 2 := by omega
      change (if 2 - 1 = 0 then -S.psi t else S.phi (2 - 1) t) = 0
      exact stage_two hS ((hS.tIn_lt_tA (by norm_num)).le.trans ht.1) ht.2
  · have hne : l - 1 ≠ 0 := by omega
    change ‖(if l - 1 = 0 then -S.psi t else S.phi (l - 1) t)‖ ≤ ε * S.sTilt P N1 k l
    rw [ite_eq_right hne, Real.norm_eq_abs]
    exact ((hS.plus l hl).2.2.2.1 (by omega) t ht).1
  · have hne : l - 1 ≠ 0 := by omega
    have hne' : l ≠ 0 := by omega
    have hsw := ((hS.plus l hl).1 t ht).1 hl2
    change ‖(if l = 0 then -S.psi t else S.phi l t)‖ ≤ W.Cphi * S.varpi P N1 k l ∧
      ‖(if l - 1 = 0 then -S.psi t else S.phi (l - 1) t)‖ ≤ (W.Cphi + W.Cvth) * S.varpi P N1 k l
    rw [ite_eq_right hne', ite_eq_right hne, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hsw
  · have htW : S.tIn l ≤ t ∧ t ≤ S.tB l := by
      rcases ht with ht | ht
      · exact ⟨ht.1, ht.2.trans ((hS.tA_lt_tOne hl).le.trans (hS.tOne_lt_tB hl).le)⟩
      · exact ⟨(hS.tIn_lt_tA hl).le.trans ht.1, ht.2.trans (hS.tOne_lt_tB hl).le⟩
    have htI : t ∈ S.Iwin l := TimeRegularity.SizesZ2Closed.mem_Iwin hS hl le_rfl htW.1 htW.2
    have hv := hS.vartheta_window hl2 htI
    have hvpos : 0 < S.vartheta l t := (hS.e.2.1 l hl2 t htI).2.2.2.2.1
    have hs0 : 0 < S.sTilt P N1 k l := by
      have hC : 0 < W.Cvth := zero_lt_one.trans hW.Cvth_gt
      exact (mul_pos_iff_of_pos_left hC).1 (hvpos.trans_le hv.2)
    have hprev : |S.tilt (l - 1) t| ≤ ε * S.sTilt P N1 k l := by
      rcases ht with ht | ht
      · rw [ha t ht, abs_zero]; positivity
      · have hne : l - 1 ≠ 0 := by omega
        change |(if l - 1 = 0 then -S.psi t else S.phi (l - 1) t)| ≤ ε * S.sTilt P N1 k l
        rw [ite_eq_right hne]
        exact ((hS.plus l hl).2.2.2.1 hl2 t ht).1
    have hsplit : S.tilt l t = S.tilt (l - 1) t + S.vartheta l t := by
      unfold SkeletonReadout.vartheta; ring
    rw [hsplit]
    obtain ⟨hp1, hp2⟩ := abs_le.1 hprev
    constructor <;> nlinarith [hv.2, hvpos, hε0.le]
  · subst hl1
    have htI : t ∈ S.Iwin 1 := TimeRegularity.SizesZ2Closed.mem_Iwin hS le_rfl le_rfl
      (((hS.tIn_lt_tA le_rfl).le.trans (hS.tA_lt_tOne le_rfl).le).trans ht.1) ht.2
    have hphi : |S.phi 1 t| ≤ 6 / 5 * P.zPlus := (((hS.plus 1 le_rfl).1 t ht).2.1 rfl).1
    have hone : ‖S.zeta 1 t‖ = 1 := hS.zeta_one_unit htI
    have hZ : S.Zsteer P N1 k 1 t = Real.sin (S.phi 1 t) := by
      rw [← h41iv.2 1 le_rfl t ht, zeta_one hS le_rfl htI, hone, one_mul]
    have hlt := (hS.zeta_polar (le_refl 1) htI).2
    rw [abs_lt] at hlt
    refine ⟨?_, ?_, ?_⟩
    · change (if (1 : ℕ) = 0 then -S.psi t else S.phi 1 t) = Real.arcsin (S.Zsteer P N1 k 1 t)
      rw [ite_eq_right one_ne_zero, hZ, Real.arcsin_sin (by linarith) (by linarith)]
    · exact Zsteer_bound hW hP hC hS t
    · change ‖(if (1 : ℕ) = 0 then -S.psi t else S.phi 1 t)‖ ≤ 6 / 5 * P.zPlus
      rw [ite_eq_right one_ne_zero, Real.norm_eq_abs]; exact hphi

end SizesZ5Closed

/-- Z5 at every stage for every readout in standing: the tilts by phase are bounded as above, with
threshold `0`. -/
theorem SizesZ5Closed.proof : SizesZ5Closed := fun W P _ ε _ _ _ _ ↦
  ⟨0, fun N1 _ k S h _ hl ↦
    TimeRegularity.SizesZ5Closed.core h.valid h.admissible h.compatible h.eps_pos h.facts
      (FeedbackFormsStatement.proof W P ε N1 k S h.valid h.admissible h.facts) hl⟩

end AffineCore.TimeRegularity

end
