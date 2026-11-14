/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Leaves.ConstsOfLetters

/-!
# The blend and steer budgets for constants chosen from the letters

With the blend and steer box constants chosen from the letters (`BlendBoxConsts.ofLetters`,
`SteerBoxConsts.ofLetters`, `CoreConsts.ofLetters`), the budget bundles of `BoxesGeneric` hold under
the letter ranges and `SmallEnough`: `blendBudget_ofLetters`, `steerBudget_ofLetters`,
`carryBudget_ofLetters`, `steerScaleBudget_ofLetters`, and the budgets for the angle `ψ`
(`psiBudgetB_ofLetters`, `psiBudgetS_ofLetters`). These are fields of `BoxesGeneric.LeafFacts`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxesGeneric

open LemmaS

/-- For valid letters with `Dominates`, `εs > 0` and `SmallEnough`, the blend constants chosen from
the letters satisfy `BlendBudget`. -/
theorem blendBudget_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hεs : 0 < εs)
    (hsm : SmallEnough W L P ε εs) :
    BlendBudget W (BlendBoxConsts.ofLetters W L ε εs) (CoreConsts.ofLetters W L) εs := by
  have hC : 0 < W.Cvth := zero_lt_one.trans hW.Cvth_gt
  have hq : 4 * L.kEpsA * εs ≤ 1 := hsm.epsA_quarter
  have hLad : L.kClock + 4 * L.kRhoIncr + 4 * (L.kARate * W.CT) ≤ L.kEpsA := by
    have h := hD.kEpsA_dom2; linarith
  have hkF := hL.kF_pos
  have hkBP := hL.kBlendPrev_pos
  have hkE1 := hL.kE1_pos
  have hkE23 := hL.kE23_pos
  have hID : 0 ≤ L.blendInnerDrift W := StageLetters.blendInnerDrift_nonneg hW hL
  refine
    { phiPrevA_nonneg := ?_, phiPrevR_nonneg := ?_, omPrevR_nonneg := ?_, vthTopDriftR_nonneg := ?_,
      rhoTopDriftR_nonneg := ?_, phiPrev_loop := ?_, phiPrev_small := ?_, phiPrev_budget := ?_,
      omPrev_budget := ?_, vthTop_budget := ?_, rhoTop_budget := ?_, pTopLoA_pos := ?_ }
  · change 0 ≤ blendScale W; unfold blendScale; positivity
  · change 0 ≤ Real.exp 1 * L.kF * εs; positivity
  · change 0 ≤ L.kBlendPrev * εs; positivity
  · change 0 ≤ L.blendInnerDrift W * εs; positivity
  · change 0 ≤ L.blendInnerDrift W * εs; positivity
  · change 8 * W.Cvth * blendScale W ≤ 1 / 2
    unfold blendScale
    rw [show 8 * W.Cvth * (1 / (16 * W.Cvth)) = 1 / 2 by field_simp; ring]
  · change L.kF * εs ≤ 1 / 2; exact hsm.blend_gronwall
  · change Real.exp 1 * L.kF * εs ≤ Real.exp 1 * L.kF * εs; exact le_rfl
  · change (0 : ℝ) + 2 * (1 + 2 * blendAPrevTol W L εs) * (Real.exp 1 * L.kF * εs) ≤
      L.kBlendPrev * εs
    have hCT : 0 ≤ W.CT := by unfold LemmaSWindows.CT; linarith [hW.CS_gt]
    have hb : blendAPrevTol W L εs ≤ L.kEpsA * εs := by
      unfold blendAPrevTol growthAPrevTol
      have h1 : 0 ≤ L.kARate * W.CT * εs := by
        have := hL.kARate_pos; positivity
      nlinarith [mul_le_mul_of_nonneg_right hLad hεs.le]
    have h4 : 0 ≤ Real.exp 1 * L.kF * εs := by positivity
    nlinarith [hD.kBlendPrev_dom]
  · change L.kE1 * εs + (2 * W.Cvth) ^ 2 * 2 * (L.kBlendPrev * εs) ≤ L.blendInnerDrift W * εs
    unfold StageLetters.blendInnerDrift
    have : 0 ≤ (L.kE23 + 4 * W.Cvth * L.kBlendPrev) * εs := by positivity
    nlinarith
  · change L.kE23 * εs + 2 * W.Cvth * 2 * (L.kBlendPrev * εs) ≤ L.blendInnerDrift W * εs
    unfold StageLetters.blendInnerDrift
    have : 0 ≤ (L.kE1 + 8 * W.Cvth ^ 2 * L.kBlendPrev) * εs := by positivity
    nlinarith
  · show 0 < (BlendBoxConsts.ofLetters W L ε εs).pTopLoA
    norm_num [BlendBoxConsts.ofLetters]

/-- For valid windows, an admissible compatible design and `SmallEnough`, the steer constants chosen
from the letters satisfy `SteerBudget`. -/
theorem steerBudget_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W)
    (hsm : SmallEnough W L P ε εs) :
    SteerBudget W (SteerBoxConsts.ofLetters W L P ε εs) (CoreConsts.ofLetters W L) εs := by
  have hC : 0 < W.Cvth := zero_lt_one.trans hW.Cvth_gt
  refine
    { phiPrevR_nonneg := ?_, lenLoR_pos := ?_, chiRatLoA_pos := ?_, chiRatLoA_lt_one := ?_,
      one_lt_chiRatHiA := ?_, wLoA_neg := ?_, wHiA_pos := ?_, pTopLoA_pos := ?_ }
  · change 0 ≤ W.Cphi + W.Cvth
    have h1 := hPW.Cphi_gt
    have h2 : 0 ≤ P.cLam * P.H2 := mul_nonneg hP.cLam_pos.le (by linarith [hP.one_le_H2])
    linarith
  · change 0 < 1 - 3 * (L.kChi * εs); linarith [hsm.chi_16th]
  · show 0 < (SteerBoxConsts.ofLetters W L P ε εs).chiRatLoA
    norm_num [SteerBoxConsts.ofLetters]
  · change (1 : ℝ) / 2 < 1; norm_num
  · change (1 : ℝ) < 2; norm_num
  · change (-1 : ℝ) < 0; norm_num
  · change (0 : ℝ) < 2 + P.cLam; linarith [hP.cLam_pos]
  · show 0 < (SteerBoxConsts.ofLetters W L P ε εs).pTopLoA
    norm_num [SteerBoxConsts.ofLetters]

/-- The carried bands chosen from the letters for the blend, widened by the steer drift, fit in
those chosen for the steer: `CarryBudget`. -/
theorem carryBudget_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hεs : 0 < εs) :
    CarryBudget (BlendBoxConsts.ofLetters W L ε εs) (SteerBoxConsts.ofLetters W L P ε εs)
      (CoreConsts.ofLetters W L) εs := by
  refine { rhoDriftPrev := ?_, aPrev_hi := ?_, aPrev_lo := ?_ }
  · change (L.kRhoIncr + L.kRhoRate * W.CT) * εs + L.kRhoRate * W.CT * εs ≤
      (L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs
    linarith
  · change (1 + blendAPrevTol W L εs) * Real.exp (L.kARate * W.CT * εs) ≤
      1 + steerAPrevTol W L εs
    unfold steerAPrevTol; linarith
  · change 1 - steerAPrevTol W L εs ≤
      (1 - blendAPrevTol W L εs) * Real.exp (-(L.kARate * W.CT * εs))
    unfold steerAPrevTol
    have hCT' : 0 ≤ W.CS := by linarith [hW.CS_gt]
    set a := blendAPrevTol W L εs with ha
    set E := Real.exp (L.kARate * W.CT * εs)
    have ha0 : 0 ≤ a := by
      rw [ha]; unfold blendAPrevTol growthAPrevTol
      have := hL.kARate_pos; have := hL.kClock_pos; have := hL.kRhoIncr_pos
      have : 0 ≤ W.CT := by unfold LemmaSWindows.CT; linarith
      positivity
    have hCT : 0 ≤ L.kARate * W.CT * εs :=
      mul_nonneg (mul_nonneg hL.kARate_pos.le (by unfold LemmaSWindows.CT; linarith [hCT']))
        hεs.le
    have hE1 : 1 ≤ E := Real.one_le_exp hCT
    have hEpos : 0 < E := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hEpos]
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 hE1), mul_nonneg (sub_nonneg.2 hE1) (sub_nonneg.2 hE1)]

/-- `SteerScaleBudget` at stage `j` for the steer constants chosen from the letters, when the tilt
satisfies `2 Cvth s ≤ 1` and the steer rate `Λ ≥ 2`. -/
theorem steerScaleBudget_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hε4 : ε ≤ 1 / 4) (hεs : 0 < εs)
    (hsm : SmallEnough W L P ε εs) (pd : Protocol.ProtocolData) (j : ℕ)
    (hs : 0 ≤ tiltScaleAt pd j) (hsmall : 2 * W.Cvth * tiltScaleAt pd j ≤ 1)
    (hLam : 2 ≤ (Protocol.Readout.stageSetup pd j).inp.Lam) :
    SteerScaleBudget pd (SteerBoxConsts.ofLetters W L P ε εs) j := by
  have hC : 1 < W.Cvth := hW.Cvth_gt
  set s := tiltScaleAt pd j
  have hϖ : varpiAt pd j = (Protocol.Readout.stageSetup pd j).inp.Lam * s := rfl
  have hsϖ : 2 * s ≤ varpiAt pd j := by rw [hϖ]; nlinarith
  have hkH : L.kVarthetaHi * εs ≤ 1 / 4 := by
    have h := hsm.vartheta_eps
    have : L.kVarthetaHi * εs ≤ max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs :=
      mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hεs.le
    linarith
  have hφ := hsm.phi_window
  refine { phiPrev_lo := ?_, phiPrev_hi := ?_, vthTopLo_ge := ?_, vthTopHi_le := ?_ }
  · change P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * varpiAt pd j +
        (0 + (1 + L.kVarthetaHi * εs)) * s ≤ (W.Cphi + W.Cvth) * varpiAt pd j
    nlinarith
  · change P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * varpiAt pd j +
        (0 - (2 / 3 - L.kVarthetaFloor * εs)) * s ≤ (W.Cphi + W.Cvth) * varpiAt pd j
    have h23 : L.kVarthetaFloor * εs ≤ 2 / 3 := by
      have h := hsm.vartheta_window.1
      have : L.kVarthetaFloor * εs ≤ max L.kVarthetaFloor L.kVarthetaLand * εs :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hεs.le
      linarith [hW.cvth_pos]
    nlinarith
  · change -(Real.pi / 2) ≤ (SteerBoxConsts.ofLetters W L P ε εs).vthTopLoA * s
    have h0 : 0 ≤ (SteerBoxConsts.ofLetters W L P ε εs).vthTopLoA * s := by
      apply mul_nonneg _ hs; norm_num [SteerBoxConsts.ofLetters]
    linarith [Real.pi_pos]
  · change 2 * W.Cvth * s ≤ Real.pi / 2; linarith [Real.pi_gt_three]

/-- Twice the angle tolerance times `sStar` stays below `π / 2`, and the tolerance times `sStar`
covers a first term of at most `2 εs sStar` plus the carried old tilt sum. -/
private theorem psiTolBase_budget {W : LemmaSWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hP : P.Admissible) (hε4 : ε ≤ 1 / 4)
    (hεs : 0 < εs) (hsm : SmallEnough W L P ε εs) (pd : Protocol.ProtocolData) (j : ℕ) {a : ℝ}
    (ha : a ≤ 2 * (εs * P.sStar))
    (hsum : 2 * W.Cvth * (∑ i ∈ Finset.Ico 1 j, tiltScaleAt pd i) ≤ 3 / 2 * (εs * P.sStar)) :
    2 * psiTolBase L εs * P.sStar ≤ Real.pi / 2 ∧
      a + (∑ i ∈ Finset.Ico 1 j, max (-(W.cvth / 2)) (2 * W.Cvth) * tiltScaleAt pd i) ≤
        psiTolBase L εs * P.sStar := by
  have hs0 : 0 < P.sStar := hP.sStar_pos
  have hs1 : P.sStar < 1 := hP.sStar_lt_one
  have hkψ : L.kPsi * εs ≤ 1 / 4 := hsm.psi_eps.trans hε4
  unfold psiTolBase
  refine ⟨?_, ?_⟩
  · have hG : L.kPsiG * εs * εs ≤ 1 / 8 := hsm.psiG_small
    nlinarith [Real.pi_gt_three]
  · rw [max_eq_right (by linarith [hW.Cvth_gt, hW.cvth_pos] : -(W.cvth / 2) ≤ 2 * W.Cvth),
        ← Finset.mul_sum]
    have hGe : L.kPsi * εs * P.sStar ≤ (L.kPsi + L.kPsiG * εs) * εs * P.sStar := by
      have := hL.kPsiG_pos; have : 0 ≤ L.kPsiG * εs * εs * P.sStar := by positivity
      nlinarith
    have hdom : 7 / 2 * (εs * P.sStar) ≤ L.kPsi * εs * P.sStar := by
      have := hD.kPsi_dom; have : 0 < εs * P.sStar := mul_pos hεs hs0; nlinarith
    linarith

/-- Budget for the `ψ` box of the blend: `psiTolA s* ≤ π/2`, and the previous tilt plus the relative
tilts of the older layers fit in `psiTolR s*`, given the sum of the earlier tilts is small against
`εs s*`. -/
theorem psiBudgetB_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hP : P.Admissible) (hε4 : ε ≤ 1 / 4)
    (hεs : 0 < εs) (hsm : SmallEnough W L P ε εs) (pd : Protocol.ProtocolData) (j : ℕ)
    (hsStar : sStarAt pd = P.sStar) (hsj0 : 0 ≤ tiltScaleAt pd j)
    (hsj : 2 * W.Cvth * tiltScaleAt pd j ≤ εs * P.sStar)
    (hsum : 2 * W.Cvth * (∑ i ∈ Finset.Ico 1 j, tiltScaleAt pd i) ≤ 3 / 2 * (εs * P.sStar)) :
    (BlendBoxConsts.ofLetters W L ε εs).psiTolA * sStarAt pd ≤ Real.pi / 2 ∧
      (BlendBoxConsts.ofLetters W L ε εs).phiPrevA * tiltScaleAt pd j +
          (∑ i ∈ Finset.Ico 1 j, max (-(BlendBoxConsts.ofLetters W L ε εs).carried.vthOldLoA)
            (BlendBoxConsts.ofLetters W L ε εs).carried.vthOldHiA * tiltScaleAt pd i) ≤
        (BlendBoxConsts.ofLetters W L ε εs).psiTolR * sStarAt pd := by
  have hC : 1 < W.Cvth := hW.Cvth_gt
  have hb : blendScale W ≤ 1 := by unfold blendScale; rw [div_le_one (by positivity)]; linarith
  rw [hsStar]
  exact psiTolBase_budget hW hL hD hP hε4 hεs hsm pd j (a := blendScale W * tiltScaleAt pd j)
    (by nlinarith [mul_nonneg (sub_nonneg.2 hb) hsj0, mul_pos hεs hP.sStar_pos]) hsum

/-- Budget for the `ψ` box of the steer: `psiTolA s* ≤ π/2`, and the previous tilt band `phiPrevA ϖ`
plus the relative tilts of the older layers fit in `psiTolR s*`. -/
theorem psiBudgetS_ofLetters {W : LemmaSWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hP : P.Admissible)
    (hε4 : ε ≤ 1 / 4) (hεs : 0 < εs) (hsm : SmallEnough W L P ε εs) (pd : Protocol.ProtocolData)
    (j : ℕ) (hsStar : sStarAt pd = P.sStar)
    (hϖ : (W.Cphi + 2 * W.Cvth) * varpiAt pd j ≤ εs * P.sStar) (hϖ0 : 0 ≤ varpiAt pd j)
    (hsum : 2 * W.Cvth * (∑ i ∈ Finset.Ico 1 j, tiltScaleAt pd i) ≤ 3 / 2 * (εs * P.sStar)) :
    (SteerBoxConsts.ofLetters W L P ε εs).psiTolA * sStarAt pd ≤ Real.pi / 2 ∧
      (SteerBoxConsts.ofLetters W L P ε εs).phiPrevA * varpiAt pd j +
          (∑ i ∈ Finset.Ico 1 j, max (-(SteerBoxConsts.ofLetters W L P ε εs).carried.vthOldLoA)
            (SteerBoxConsts.ofLetters W L P ε εs).carried.vthOldHiA * tiltScaleAt pd i) ≤
        (SteerBoxConsts.ofLetters W L P ε εs).psiTolR * sStarAt pd := by
  rw [hsStar]
  exact psiTolBase_budget hW hL hD hP hε4 hεs hsm pd j (a := 2 * (W.Cphi + W.Cvth) * varpiAt pd j)
    (by nlinarith [mul_nonneg (by linarith [hW.Cvth_gt] : (0 : ℝ) ≤ W.Cvth) hϖ0]) hsum

end BoxesGeneric
end StageAux
end Skeleton
end AffineCore
