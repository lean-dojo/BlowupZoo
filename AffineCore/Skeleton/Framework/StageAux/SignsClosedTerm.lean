/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import Mathlib.Analysis.Real.Pi.Bounds

import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
public import AffineCore.Skeleton.Framework.StageAux.SteerSigns
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefWindow
import AffineCore.Skeleton.Framework.InstanceFacts

/-!
# The signs item of Lemma 4.14 from Lemma 4.13 (b)

We prove `SteerReductionSignsStatement`, the signs clause of the steer model of Lemma 4.14, from
Lemma 4.13 (b) (`steerReductionSignsStatement_of_oldStrainErrors`). On the family readouts the
coefficient `acoef` of the newest layer is at most `13 sigma^2 sin tilt / (N chi1)`
(`signs_acoef_at`), and `signs_body` gives the sign facts: the slope is positive during the first
clock unit of the steer and the normalised slope stays above `-cLam H2 (1 + kRed εs)`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SignsClosedTerm

open AffineCore.StageAnalysis

open SkeletonReadout Skeleton.StageAux

/-- `sqrt (b/a) · a = sqrt (a b)` and `sqrt (b/a) · sqrt (a b) = b` for positive `a, b`. -/
private theorem signs_sqrt_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (b / a) * a = Real.sqrt (a * b) ∧ Real.sqrt (b / a) * Real.sqrt (a * b) = b := by
  constructor
  · calc Real.sqrt (b / a) * a = Real.sqrt (b / a) * Real.sqrt (a * a) := by
          rw [Real.sqrt_mul_self ha.le]
      _ = Real.sqrt (b / a * (a * a)) := (Real.sqrt_mul (div_pos hb ha).le _).symm
      _ = Real.sqrt (a * b) := by congr 1; field_simp
  · rw [← Real.sqrt_mul (div_pos hb ha).le]
    have : b / a * (a * b) = b * b := by field_simp
    rw [this, Real.sqrt_mul_self hb.le]

/-- Under the schedule facts and `hypH` on the family readout, `N (n + 1) > 1`. -/
private theorem signs_one_lt_N {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) {n : ℕ}
    {lam : ℝ} (hH : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) :
    1 < N P N1 (n + 1) := by
  have hHH := hH.1
  have hσS :
      (Protocol.familyReadout W P N1 k (n + 1) lam).sigma = (Protocol.readout W P N1 k).sigma := rfl
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma n := by
    refine ⟨?_, fun j hj1 hjn ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← hσS]; exact hHH.sigma_zero
    · rw [← hσS]; exact hHH.sigma_pos j (by omega)
    · have := (hHH.clock_all j hj1 (by omega)).1; rw [← hσS]; exact this
    · have := (hHH.clock_all j hj1 (by omega)).2; rw [← hσS]; exact this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hS15⟩ := hsched (n + 1) hclk
  exact (hS15 (n + 1) (by omega) le_rfl).1

/-- On the family readout, `acoef` of the newest layer is at most
`13 sigma n^2 sinTilt / (N chi1)`. -/
private theorem signs_acoef_at {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (hL : L.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hεs : 0 < εs) (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    {n : ℕ} {lam t' : ℝ} (hF : SteerClosedFacts.SteerFacts W P εs N1 k n lam t')
    (hhyp :
      SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam)
        (n + 1) lam t')
    (hb13 : OldStrainErrors W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (hEpsA : 2 * L.kEpsA * εs ≤ 1) (hOld : 20 * L.kOldGrad * εs ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t') :
    0 < (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t ∧
      (Protocol.familyReadout W P N1 k (n + 1) lam).acoef P N1 k (n + 1) t ≤
        13 * ((Protocol.familyReadout W P N1 k (n + 1) lam).sigma n ^ 2 *
          sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) /
          (N P N1 (n + 1) * chiOne (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) := by
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  obtain ⟨-, h2m, hH, hB, hBJ, -, -, hBS, -, -, -, hχ1, -, -, -, -, -, -, -, hκA⟩ := hhyp
  have hn : 1 ≤ n := by omega
  have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n :=
    ⟨hF.tIn_le_tOne.trans ht.1, ht.2.trans hF.le_tB⟩
  have htI : t ∈ Icc (S.tIn (n + 1)) t' := by rw [hF.tIn_eq]; exact ⟨hw.1, ht.2⟩
  have htS : t ∈ Icc (S.tOne (n + 1)) t' := by rw [hF.tOne_eq]; exact ht
  have hth : 0 ≤ (Protocol.protocolData W.CS P N1 k).th.detLo ∧
      0 ≤ (Protocol.protocolData W.CS P N1 k).th.lenLo ∧
      0 ≤ (Protocol.protocolData W.CS P N1 k).th.z2Lo := by
    have h := ReadoutAlong.thresholds_protocolData W.CS P N1 k
    exact ⟨h.det, h.len, h.z2⟩
  have hnd := SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol hth (Fin.last n)
    (t := t) ⟨(Bridge.stage_times_eq _ n).1 ▸ hw.1, hw.2⟩ hw
  simp only [Fin.val_last] at hnd
  obtain ⟨-, hζne, h2⟩ := hnd
  have h2 : 0 < (S.zeta (n + 1) t) 1 := h2 (by omega)
  have hacoef := SteerAcoefWindow.familyReadout_acoef_eq_calG W P N1 k lam hw h2
  have hη : ∀ s : ℝ, 1 ≤ s → P.eta s = 1 := hP.eta_one
  have hramps := SteerSystemBridge.ramp_eq_one_of_hypH hH.1 hη htI.1
  have hramp : S.ramp P N1 k (n + 1 - 1) t = 1 := hramps n (Finset.mem_Ico.2 ⟨hn, by omega⟩)
  have hχpos : 0 < chi S (n + 1) t := norm_pos_iff.2 hζne
  have hrho : Real.exp (S.rho (n + 1) t) = chi S (n + 1) t := Real.exp_log hχpos
  obtain ⟨hκlo, hκhi, hεA⟩ := hκA t htI
  obtain ⟨hχlo, hχhi, -, -⟩ := hBS t htS
  obtain ⟨hχ1lo, hχ1hi⟩ := hχ1
  have hχ1lo' : 1 / 2 ≤ chiOne S (n + 1) := by
    have := hsmall.halfChi1; unfold Window.relTol at hχ1lo; simp only at hχ1lo; linarith
  have hχ1hi' : chiOne S (n + 1) ≤ 3 / 2 := by
    have := hsmall.halfChi1; unfold Window.relTol at hχ1hi; simp only at hχ1hi; linarith
  obtain ⟨-, -, -, -, -, -, hgold, -⟩ := hb13 h2m hBJ hH hB t htI
  have hold : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 - 2 → S.ramp P N1 k i t = 1 :=
    fun i hi1 hi2 ↦ hramps i (Finset.mem_Ico.2 ⟨hi1, by omega⟩)
  have hG : |SteerSystemBridge.calGold P N1 k S (n + 1) t| ≤
      L.kOldGrad * εs * S.sigma (n + 1 - 1) ^ 2 * S.sTilt P N1 k (n + 1) := by
    rw [SteerAcoefWindow.calGold_eq_sum hold]; exact hgold
  exact SteerAcoefWindow.acoef_pos_and_le (m := n + 1) (by omega) hF.sigma_pos.ne'
    (zero_lt_one.trans (signs_one_lt_N hsched hH))
    hacoef hramp hrho hεA (by linarith) hF.sinTilt_pos hκlo hκhi (by linarith [hsmall.halfKappa])
    hχlo hχhi hχ1lo' hχ1hi' hG hF.sTilt_pos.le (by linarith [hF.sTilt_le, Real.pi_gt_three])
    (by nlinarith [hL.kOldGrad_pos.le, hεs.le]) (by linarith)

/-- For an admissible design, `eta ≤ 1`, `eta = 1` on `[1, ∞)`, `eta2 = 0` on `(-∞, 0]` and
`|eta2| ≤ H2`. -/
private theorem signs_eta_facts {P : DesignParams} (hP : P.Admissible) :
    (∀ y : ℝ, P.eta y ≤ 1) ∧ (∀ y : ℝ, 1 ≤ y → P.eta y = 1) ∧
      (∀ y : ℝ, y ≤ 0 → P.eta2 y = 0) ∧ (∀ y : ℝ, |P.eta2 y| ≤ P.H2) := by
  refine ⟨fun y ↦ ?_, hP.eta_one, fun y hy ↦ ?_, hP.eta2_bound⟩
  · have h := hP.eta_mono (le_max_right 1 y)
    rwa [hP.eta_one _ (le_max_left 1 y)] at h
  · obtain ⟨δ, hδ, h⟩ := (Protocol.profileFacts_of_admissible hP).eta2_left
    exact h y (hy.trans hδ.le)

/-- The sign facts of the steer model on the family readout: positive slope during the first clock
unit of the steer and a lower bound `-cLam H2 (1 + kRed εs)` on the normalised slope. -/
theorem signs_body {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hsmall : SmallEnough W L P ε εs) (hεs : 0 < εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    {n : ℕ} {lam t' : ℝ} (hF : SteerClosedFacts.SteerFacts W P εs N1 k n lam t')
    (hhyp :
      SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam)
        (n + 1) lam t')
    (hb13 : OldStrainErrors W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t')
    (hEpsA : 2 * L.kEpsA * εs ≤ 1) (hOld : 20 * L.kOldGrad * εs ≤ 1) :
    ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) t < 0 ∧
      0 < (Protocol.familyReadout W P N1 k (n + 1) lam).Pamp (n + 1) t ∧
      ((Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) *
          (t - (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) ≤ 1 →
        0 < (Protocol.familyReadout W P N1 k (n + 1) lam).slope (n + 1) t) ∧
      -(P.cLam * P.H2 * (1 + L.kRed * εs)) ≤
        vsh P N1 (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t := by
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  set t₁ := Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n
  have hhyp' := hhyp
  obtain ⟨-, _, hH, -, -, -, -, -, -, -, hsteer, -, -, -, hκ1, hz1eq, he4, hΘ1, hΩ1, -⟩ := hhyp'
  have ht1S : S.tOne (n + 1) = t₁ := hF.tOne_eq
  obtain ⟨hη1, hηone, hη2, hH2⟩ := signs_eta_facts hP
  set σ := S.sigma n
  set κ₀ := sinTilt P N1 k S (n + 1)
  set Λ := SkeletonReadout.Lam P N1 k (n + 1)
  set χ₁ := chiOne S (n + 1)
  set Nn := N P N1 (n + 1)
  set abar := 13 * σ ^ 2 * κ₀ / (Nn * χ₁) with habar
  set bbar := Nn * (P.cLam * Λ * κ₀) * χ₁ * P.H2 with hbbar
  set kf := Real.sqrt (abar * bbar) with hkf
  set cf := Real.sqrt (bbar / abar) with hcf
  have hσ : 0 < σ := hF.sigma_pos
  have hκ₀ : 0 < κ₀ := hF.sinTilt_pos
  have hΛ : 0 < Λ := hF.Lam_pos
  have hχ₁ : 0 < χ₁ := hF.chiOne_pos
  have hN : 0 < Nn := zero_lt_one.trans (signs_one_lt_N hsched hH)
  have hcL : 0 < P.cLam := hP.cLam_pos
  have hH2pos : 0 < P.H2 := zero_lt_one.trans_le hP.one_le_H2
  have habar0 : 0 < abar := by rw [habar]; positivity
  have hbbar0 : 0 < bbar := by rw [hbbar]; positivity
  have hkf0 : 0 < kf := by rw [hkf]; exact Real.sqrt_pos.2 (mul_pos habar0 hbbar0)
  have hcf0 : 0 < cf := by rw [hcf]; exact Real.sqrt_pos.2 (div_pos hbbar0 habar0)
  obtain ⟨hck1, hck2⟩ := signs_sqrt_pair habar0 hbbar0
  have hck1' : cf * abar = kf := by rw [hcf, hkf]; exact hck1
  have hck2' : cf * kf = bbar := by rw [hcf, hkf]; exact hck2
  have hCv : 0 ≤ W.Cvth := le_trans zero_le_one hW.Cvth_gt.le
  have hΛε : Λ⁻¹ ≤ εs := hF.Lam_inv_le
  have hq : 13 * P.cLam * P.H2 / Λ ≤ 16 * (W.Cvth + 1) * P.cLam * P.H2 * εs := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by nlinarith [mul_pos hcL hH2pos]) hΛε (inv_pos.2 hΛ).le (by positivity)
  have hsmallA : 13 * P.cLam * P.H2 / Λ ≤ 1 / 2 := hq.trans hsmall.vfloor_eps
  have hdomA : 13 * P.cLam * P.H2 / Λ ≤ L.kRed * εs :=
    hq.trans (mul_le_mul_of_nonneg_right hDom.kRed_dom_vfloor hεs.le)
  have hz1 : 0 ≤ (S.zeta (n + 1) t₁) 0 := by
    rw [← ht1S, hz1eq]
    have : 0 ≤ 1 + e4 S (n + 1) := by
      have h := (abs_le.1 he4).1; linarith [hsmall.halfE4]
    exact mul_nonneg hκ1.le this
  have hΘ1' : S.Theta (n + 1) t₁ < 0 := by rw [← ht1S]; exact hΘ1
  have hΩ1' : S.Omega (n + 1) t₁ < 0 := by rw [← ht1S]; exact hΩ1
  have hsteer' : ∀ t ∈ Icc t₁ t', (S.zeta (n + 1) t) 0 = S.ZsteerAt P N1 k (n + 1) lam t := by grind
  have hA : ∀ t ∈ Icc t₁ t', 0 < S.acoef P N1 k (n + 1) t ∧ S.acoef P N1 k (n + 1) t ≤ abar := by
    intro t ht
    have h := signs_acoef_at hL hP hsmall hεs hsched hF hhyp hb13 hEpsA hOld ht
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [habar]; ring
  have hGam : S.Gam P N1 k (n + 1) = σ * κ₀ := hF.Gam_eq
  obtain ⟨_, hY1⟩ := SteerSigns.dip_angle_le_one (A := 13) hσ hN hχ₁ hcL hH2pos hΛ hκ₀
    (by norm_num) hsmallA
  have hℓ : t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹) ≤ (Λ * (σ * κ₀))⁻¹ := by
    have htb : t' ≤ S.tB (n + 1) := hF.tB_eq.symm ▸ hF.le_tB
    rw [hF.tB_eq_tOne, ht1S, hGam] at htb
    rw [hGam]
    have : t₁ + (1 + Λ⁻¹) / (σ * κ₀) = t₁ + (σ * κ₀)⁻¹ + (Λ * (σ * κ₀))⁻¹ := by ring
    linarith
  have hlen : kf * (t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹)) < Real.pi / 2 := by
    have h1 : kf * (t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹)) ≤ kf * (Λ * (σ * κ₀))⁻¹ :=
      mul_le_mul_of_nonneg_left hℓ hkf0.le
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact lt_of_le_of_lt (h1.trans hY1) hpi
  have hT := SteerSigns.top_signs W P N1 k hF hη1 hηone hη2 hH2 hsteer' hz1 hΘ1' hΩ1'
    (fun t ht ↦ (hA t (Ioo_subset_Icc_self ht)).1) hkf0 hcf0 hlen
    (fun t ht _ ↦ by
      have h := mul_le_mul_of_nonneg_left (hA t (Ioo_subset_Icc_self ht)).2 hcf0.le
      rwa [hck1'] at h)
    hN.le (by rw [hck2', hbbar, hF.lamMax_eq]; apply le_of_eq; ring)
  intro t ht
  have ht' : t ∈ Icc t₁ t' := by rw [← ht1S]; exact ht
  obtain ⟨hΘ, hP0, hramp, hdip⟩ := hT t ht'
  refine ⟨hΘ, hP0, fun h ↦ hramp (by rwa [ht1S] at h), ?_⟩
  have hbound0 : 0 ≤ P.cLam * P.H2 * (1 + L.kRed * εs) := by
    have := hL.kRed_pos; positivity
  rcases le_or_gt t (t₁ + (S.Gam P N1 k (n + 1))⁻¹) with hle | hgt
  · have hu : 0 < S.slope (n + 1) t := hramp (by
      have hG0 : 0 < S.Gam P N1 k (n + 1) := hF.Gam_pos
      have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hle) hG0.le
      rwa [mul_inv_cancel₀ hG0.ne'] at this)
    have : 0 ≤ vsh P N1 S (n + 1) t := by
      unfold vsh; exact div_nonneg (mul_nonneg hσ.le hu.le) (mul_pos hN hχ₁).le
    linarith
  · have hu := hdip hgt.le
    have hℓ0 : 0 ≤ t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹) := by linarith [ht'.2]
    have hconv := SteerSigns.dip_slope_floor (A := 13) hσ hN hχ₁ hcL hH2pos hΛ hκ₀ (by norm_num)
      hsmallA hℓ0 hℓ
    have hv : vsh P N1 S (n + 1) t = σ * S.slope (n + 1) t / (Nn * χ₁) := rfl
    rw [hv]
    have h1 : σ * (-(cf * Real.tan (kf * (t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹))))) / (Nn * χ₁) ≤
        σ * S.slope (n + 1) t / (Nn * χ₁) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hσ.le) (mul_pos hN hχ₁).le
    have h2 : σ * (cf * Real.tan (kf * (t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹)))) / (Nn * χ₁) ≤
        P.cLam * P.H2 * (1 + 13 * P.cLam * P.H2 / Λ) := by omega
    have h3 : P.cLam * P.H2 * (1 + 13 * P.cLam * P.H2 / Λ) ≤ P.cLam * P.H2 * (1 + L.kRed * εs) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hcL hH2pos).le
    have e : σ * (-(cf * Real.tan (kf * (t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹))))) / (Nn * χ₁) =
        -(σ * (cf * Real.tan (kf * (t' - (t₁ + (S.Gam P N1 k (n + 1))⁻¹)))) / (Nn * χ₁)) := by ring
    linarith

/-- The signs clause of Lemma 4.14 from Lemma 4.13 (b) and the smallness conditions `2 kEpsA εs ≤ 1`
and `20 kOldGrad εs ≤ 1`. -/
private theorem signs_proof_of_small (hb : OldStrainErrorsStatement)
    (hEpsA : ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ),
      L.Valid → L.Dominates W P → 0 < εs → SmallEnough W L P ε εs → 2 * L.kEpsA * εs ≤ 1)
    (hOld : ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ),
      L.Valid → L.Dominates W P → 0 < εs → SmallEnough W L P ε εs → 20 * L.kOldGrad * εs ≤ 1) :
    SteerReductionSignsStatement := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hk hsched m lam t' hND hhyp t ht
  have h2m : 2 ≤ m := hhyp.2.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hl : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) :=
    ⟨hhyp.2.2.2.2.2.2.2.2.1, hhyp.2.2.2.2.2.2.2.2.2.1⟩
  have hND' : NoDefaultRuns (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n) := by
    rw [Nat.add_sub_cancel] at hND; exact hND
  have hF := SteerClosedFacts.facts_of_hypRuns hW hP hsmall hsched hND' hhyp
  have hb13 :=
    hb W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hk hsched (n + 1) hND lam hl t'
  exact signs_body hW hL hDom hP hsmall hεs hsched hF hhyp hb13
    (hEpsA W L P ε εs hL hDom hεs hsmall) (hOld W L P ε εs hL hDom hεs hsmall) t ht

/-- The signs clause of Lemma 4.14 from Lemma 4.13 (b). -/
theorem steerReductionSignsStatement_of_oldStrainErrors (hb : OldStrainErrorsStatement) :
    SteerReductionSignsStatement :=
  fun W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall ↦
    signs_proof_of_small hb
      (fun W' L' P' ε' εs' hL' hDom' hεs' hsmall' ↦ by
        have h1 := hDom'.kRed_dom_c2
        have h2 := hsmall'.kRed_eighth
        have h4 := hL'.kKappa_pos
        nlinarith)
      (fun W' L' P' ε' εs' _ hDom' hεs' hsmall' ↦ by
        have h1 := hDom'.kRed_dom_d4
        have h2 := hsmall'.kRed_eighth
        nlinarith)
      W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall

end SignsClosedTerm
end StageAux
end Skeleton
end AffineCore
