/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge

import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
public import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.RecoverS

/-!
# Items M1 and M4 of Lemma 4.14

We prove the items M1 (`SteerReductionLength`, the coefficient boxes of the covector length equation
of the steer model) and M4 (`SteerReductionAmplitude`, the gain equation) on the family readouts.
The item M1 rests on `frakS ≤ 2 εs^2 Gam` along the steer (`itemM1_frakS_le`) and two arithmetic
steps, and M4 on the derivative `Theta' = acoef Omega` with `Theta` negative.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ReductionItemCores

open StageAnalysis SkeletonReadout

/-- `3/4 · s ≤ sin s` for `0 < s ≤ 1/2`. -/
private theorem itemM1_sin_ge {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 2) :
    3 / 4 * s ≤ Real.sin s := by
  have h := Real.sin_gt_sub_cube h0
  have h3 : s ^ 3 ≤ s / 4 := by
    have : s ^ 3 = s * (s * s) := by ring
    rw [this]
    have : s * s ≤ 1 / 4 := by nlinarith
    nlinarith
  nlinarith

/-- Arithmetic for the coefficient `c₁` of M1: `k ε + (2Cs)^2/2 + k ε (2Cs)^2/2 ≤ K ε`. -/
theorem itemM1_c1_arith {k C s ε K : ℝ} (hk : 0 ≤ k) (hs0 : 0 ≤ s) (hs : s ≤ ε)
    (hε : ε ≤ 1 / 2) (hK : k * (1 + C ^ 2) + 2 * C ^ 2 ≤ K) :
    k * ε + (2 * C * s) ^ 2 / 2 + k * ε * ((2 * C * s) ^ 2 / 2) ≤ K * ε := by
  have hε0 : 0 ≤ ε := hs0.trans hs
  have h1 : (2 * C * s) ^ 2 / 2 = 2 * C ^ 2 * s ^ 2 := by ring
  rw [h1]
  have hs2 : s ^ 2 ≤ ε * ε := by nlinarith
  have h2 : 2 * C ^ 2 * s ^ 2 ≤ 2 * C ^ 2 * ε := by nlinarith [sq_nonneg C]
  have hs21 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have h3 : k * ε * (2 * C ^ 2 * s ^ 2) ≤ k * C ^ 2 * ε := by
    have : k * ε * (2 * C ^ 2 * s ^ 2) = k * C ^ 2 * ε * (2 * s ^ 2) := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hs21
  nlinarith [sq_nonneg C]

/-- Arithmetic for the tolerance `d₁` of M1: `2 χ₁ kE fs / Γ ≤ K ε` when `fs ≤ 2 ε^2 Γ`. -/
theorem itemM1_d1_arith {χ₁ kE K fs Γ ε : ℝ} (hχ : χ₁ ≤ 3 / 2)
    (hkE : 0 ≤ kE) (hfs : 0 ≤ fs) (hΓ : 0 < Γ) (hratio : fs ≤ 2 * ε ^ 2 * Γ) (hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hK : 6 * kE ≤ K) : 2 * χ₁ * (kE * fs) / Γ ≤ K * ε := by
  rw [div_le_iff₀ hΓ]
  have h1 : 2 * χ₁ * (kE * fs) ≤ 3 * (kE * fs) := by nlinarith [mul_nonneg hkE hfs]
  have h2 : 3 * (kE * fs) ≤ 3 * kE * (2 * ε ^ 2 * Γ) := by nlinarith
  have h3 : 3 * kE * (2 * ε ^ 2 * Γ) ≤ K * ε * Γ := by
    have : 6 * kE * ε ≤ K := by nlinarith
    nlinarith [mul_nonneg hε hΓ.le]
  linarith

/-- Under the steer facts, `0 ≤ frakS ≤ 2 εs^2 Gam` for the family readout. -/
theorem itemM1_frakS_le {W : StageWindows} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ}
    (hF : Skeleton.StageAux.SteerClosedFacts.SteerFacts W P εs N1 k n lam t') :
    0 ≤ frakS P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) ∧
      frakS P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) ≤
        2 * εs ^ 2 * (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1) := by
  set S := Protocol.familyReadout W P N1 k (n + 1) lam with hS
  have hΓ := hF.Gam_pos
  unfold frakS
  split_ifs with h2
  · exact ⟨le_rfl, by positivity⟩
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have hσ1 : 0 < S.sigma (n' + 1) := hF.sigma_pos_all _ (by omega)
    have hσ2 : 0 < S.sigma (n' + 2) := hF.sigma_pos_all _ (by omega)
    have hsle : S.sTilt P N1 k (n' + 2) ≤ εs := hF.sTilt_le_epsS (n' + 2) (by omega) (by omega)
    have hs0 : 0 < S.sTilt P N1 k (n' + 2) := hF.sTilt_pos_all (n' + 2) (by omega) (by omega)
    have hst : 0 < S.sTilt P N1 k (n' + 2 + 1) := hF.sTilt_pos
    have hst2 : S.sTilt P N1 k (n' + 2 + 1) ≤ 1 / 2 := hF.sTilt_le
    have hεs : 0 ≤ εs := hs0.le.trans hsle
    have htilt : S.sTilt P N1 k (n' + 2 + 1) =
        logGain P N1 k (n' + 2 + 1) * S.sigma (n' + 1) / S.sigma (n' + 2) := by rfl
    have hL : SkeletonReadout.Lam P N1 k (n' + 2 + 1) = logGain P N1 k (n' + 2 + 1) := by rfl
    have hLpos := hF.Lam_pos
    have hLinv := hF.Lam_inv_le
    rw [hL] at hLpos hLinv
    have hεL : 1 ≤ εs * logGain P N1 k (n' + 2 + 1) := by
      rwa [inv_le_iff_one_le_mul₀ hLpos] at hLinv
    have hsin := itemM1_sin_ge hst hst2
    have hΓge : 3 / 4 * (logGain P N1 k (n' + 2 + 1) * S.sigma (n' + 1)) ≤
        S.Gam P N1 k (n' + 2 + 1) := by
      rw [hF.Gam_eq]
      unfold sinTilt
      have h1 : S.sigma (n' + 2) * (3 / 4 * S.sTilt P N1 k (n' + 2 + 1)) ≤
          S.sigma (n' + 2) * Real.sin (S.sTilt P N1 k (n' + 2 + 1)) :=
        mul_le_mul_of_nonneg_left hsin hσ2.le
      have h2 : S.sigma (n' + 2) * (3 / 4 * S.sTilt P N1 k (n' + 2 + 1)) =
          3 / 4 * (logGain P N1 k (n' + 2 + 1) * S.sigma (n' + 1)) := by grind
      change 3 / 4 * (logGain P N1 k (n' + 2 + 1) * S.sigma (n' + 1)) ≤
        S.sigma (n' + 2 + 1 - 1) * Real.sin (S.sTilt P N1 k (n' + 2 + 1))
      have hidx : S.sigma (n' + 2 + 1 - 1) = S.sigma (n' + 2) := rfl
      rw [hidx]; linarith
    refine ⟨mul_nonneg hs0.le hσ1.le, ?_⟩
    show S.sTilt P N1 k (n' + 2 + 1 - 1) * S.sigma (n' + 2 + 1 - 2) ≤ _
    change S.sTilt P N1 k (n' + 2) * S.sigma (n' + 1) ≤ _
    calc S.sTilt P N1 k (n' + 2) * S.sigma (n' + 1) ≤ εs * S.sigma (n' + 1) :=
          mul_le_mul_of_nonneg_right hsle hσ1.le
      _ ≤ εs * S.sigma (n' + 1) * (εs * logGain P N1 k (n' + 2 + 1)) := by
          have : 0 ≤ εs * S.sigma (n' + 1) := mul_nonneg hεs hσ1.le
          nlinarith
      _ = 4 / 3 * εs ^ 2 * (3 / 4 * (logGain P N1 k (n' + 2 + 1) * S.sigma (n' + 1))) := by ring
      _ ≤ 4 / 3 * εs ^ 2 * S.Gam P N1 k (n' + 2 + 1) :=
          mul_le_mul_of_nonneg_left hΓge (by positivity)
      _ ≤ 2 * εs ^ 2 * S.Gam P N1 k (n' + 2 + 1) := by nlinarith [sq_nonneg εs, hΓ.le]

/-- Item M4 of Lemma 4.14 from the derivative `Theta' = acoef Omega` and `Theta < 0` on the steer
window. -/
theorem steerReductionAmplitude_of_theta {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {lam t' : ℝ}
    (hΓ : 0 < S.Gam P N1 k m) (hσ : S.sigma (m - 1) ≠ 0) (hN : N P N1 m ≠ 0)
    (hχ₁ : chiOne S m ≠ 0)
    (hΘd : ∀ t ∈ Ioo (S.tOne m) t', HasDerivAt (S.Theta m) (S.acoef P N1 k m t * S.Omega m t) t)
    (hΘc : ContinuousOn (S.Theta m) (Icc (S.tOne m) t'))
    (hneg : ∀ t ∈ Icc (S.tOne m) t', S.Theta m t < 0) :
    SteerReductionAmplitude W L P ε εs N1 k S m lam t' := by
  intro _
  refine ⟨?_, ?_⟩
  · change ContinuousOn (fun σ' ↦ Real.log (S.Pamp m (steerTime P N1 k S m σ')))
      (Icc 0 (S.Gam P N1 k m * (t' - S.tOne m)))
    unfold SkeletonReadout.Pamp steerTime
    have h := Skeleton.StageAux.RecoverS.continuousOn_rescale hΓ hΘc
    refine (h.neg).log ?_
    intro σ' hσ'
    have := hneg _ (Skeleton.StageAux.RecoverS.timeOf_mem_Icc hΓ hσ')
    change -S.Theta m (S.tOne m + σ' / S.Gam P N1 k m) ≠ 0
    linarith
  · intro τ hτ
    have ht : steerTime P N1 k S m τ ∈ Ioo (S.tOne m) t' :=
      Skeleton.StageAux.RecoverS.timeOf_mem_Ioo hΓ hτ
    have hlog := SteerSystemBridge.hasDerivAt_log_negAmp (hΘd _ ht)
        (hneg _ (Ioo_subset_Icc_self ht))
    have h := Skeleton.StageAux.RecoverS.hasDerivAt_rescale
      (f := fun s ↦ Real.log (-S.Theta m s)) (t₁ := S.tOne m) (Γ := S.Gam P N1 k m) (τ := τ) hlog
    rw [SteerSystemBridge.ksteer_steerSystemOf]
    change HasDerivAt (fun σ' ↦ Real.log (S.Pamp m (steerTime P N1 k S m σ')))
      (kLoop P N1 k S m (steerTime P N1 k S m τ) * vsh P N1 S m (steerTime P N1 k S m τ)) τ
    unfold kLoop vsh SkeletonReadout.slope SkeletonReadout.Pamp
    rw [SteerSystemBridge.ktilde_mul_vsh hσ hN hχ₁]
    exact h.congr_deriv (by unfold steerTime; ring)

/-- Item M1 of Lemma 4.14 on the family readout of layer `n + 1` with kick `lam`, given the steer
facts and the bound on `E2`. -/
theorem steerReductionLength_of_steerFacts {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (hL : L.Valid) (hLD : L.Dominates W P) (hP : P.Admissible) (hεs : 0 < εs)
    {n : ℕ} {lam t' : ℝ} (hF : SteerClosedFacts.SteerFacts W P εs N1 k n lam t')
    (hhyp : SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)
      lam t')
    (hneg : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) t < 0)
    (hE2 : ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) t',
      |(Protocol.familyReadout W P N1 k (n + 1) lam).E2 (n + 1) t| ≤
        L.kE23 * frakS P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1)) :
    SteerReductionLength W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam)
          (n + 1) lam t' := by
  intro _
  have h2m : 2 ≤ n + 1 := hhyp.2.1
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  have hRE := hF.reducedEqs hP hhyp hneg
  obtain ⟨hsm, -, _, hB, _, _, _, hBS, _, _, -, hχ1, -, -, -, -, -, -, -, hκA⟩ := hhyp
  refine ⟨hRE.chi_cont, hRE.c1_cont.1, hRE.c1_cont.2, hRE.eqM1, fun τ hτ ↦ ?_⟩
  set t := steerTime P N1 k S (n + 1) τ
  have ht : t ∈ Icc (S.tOne (n + 1)) t' := RecoverS.timeOf_mem_Icc hF.Gam_pos hτ
  have htJ : t ∈ Icc (S.tIn (n + 1)) t' := by
    refine ⟨?_, ht.2⟩
    have h := ht.1
    rw [hF.tOne_eq] at h
    rw [hF.tIn_eq]; exact hF.tIn_le_tOne.trans h
  obtain ⟨hκlo, hκhi, hεA⟩ := hκA t htJ
  obtain ⟨-, -, hϑ0, hϑ1, -⟩ := hB.1 t htJ
  have hϑ : |S.vartheta (n + 1) t| ≤ 2 * W.Cvth * S.sTilt P N1 k (n + 1) := by grind
  obtain ⟨hc1, -, -⟩ := SteerSystemBridge.coefBoxes_c123 hF.sinTilt_pos hκlo hκhi
    hsm.halfKappa hεA hϑ
  have hc1' : |coefC1 P N1 k S (n + 1) t - 1| ≤ L.kRed * εs :=
    hc1.trans (itemM1_c1_arith hL.kKappa_pos.le hF.sTilt_pos.le
      (hF.sTilt_le_epsS (n + 1) h2m le_rfl) hsm.epss_le_half hLD.kRed_dom_c1)
  have hE2t := hE2 t htJ
  obtain ⟨-, hχhi, -⟩ := hBS t ht
  have hd1 := SteerSystemBridge.coefD1_box (k := k) hF.Gam_pos hχhi hE2t
  obtain ⟨-, hχ1hi⟩ := hχ1
  simp only [Window.relTol] at hχ1hi
  have hχ1le : chiOne S (n + 1) ≤ 3 / 2 := by linarith [hsm.halfChi1]
  obtain ⟨hfs0, hfs⟩ := itemM1_frakS_le hF
  have hd1' : |coefD1 P N1 k S (n + 1) t| ≤ L.kRed * εs :=
    hd1.trans (itemM1_d1_arith hχ1le hL.kE23_pos.le hfs0 hF.Gam_pos
      hfs hεs.le hsm.epss_le_half hLD.kRed_dom_d1)
  exact ⟨hc1', hd1'⟩

end ReductionItemCores
end StageAux
end Skeleton
end AffineCore
