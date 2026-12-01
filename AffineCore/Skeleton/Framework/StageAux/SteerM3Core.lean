/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Framework.ODE.ElementaryBounds
public import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.StageAux.RecoverS
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefWindow

/-!
# The model equation M3 of the steer

In the reduced steer system of Lemma 4.14, the slope variable `v` solves the Riccati equation M3,
`v' = f - ksteer v^2`, with the first forcing on the first unit of model time and the dip forcing
after it. `steerReductionSlope_core` derives M3 from the hypotheses of Lemma 4.14 and the steer
facts, and bounds the two coefficients of the model: `|c4 - 1| ≤ kRed εs` (`m3_c4_box`) and
`|d4| ≤ kRed εs` along the whole steer (from `m3_d4_est`).
-/

public section

noncomputable section

open Set Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerM3Core

open StageAnalysis

/-- If `kappa` at `tOne` lies in `[(1 - kKappa εs) sinTilt, sinTilt]`, `|e4| ≤ kE4 εs` and
`kKappa + kE4 + kKappa kE4 ≤ kRed`, then the model coefficient satisfies `|c4 - 1| ≤ kRed εs`. -/
private theorem m3_c4_box {L : StageLetters} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {εs : ℝ} (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1) (hKκ : 0 ≤ L.kKappa)
    (hKe : 0 ≤ L.kE4) (hhalf : L.kKappa * εs ≤ 1 / 2)
    (hdom : L.kKappa + L.kE4 + L.kKappa * L.kE4 ≤ L.kRed)
    (hκ₀ : 0 < sinTilt P N1 k S m)
    (hκ1lo : (1 - L.kKappa * εs) * sinTilt P N1 k S m ≤ kappa S m (S.tOne m))
    (hκ1hi : kappa S m (S.tOne m) ≤ sinTilt P N1 k S m) (he : |e4 S m| ≤ L.kE4 * εs) :
    |coefC4 P N1 k S m - 1| ≤ L.kRed * εs := by
  have h :=
    (Skeleton.StageAux.SteerSystemBridge.coefBoxes_c4_d3 (t := S.tOne m) hκ₀ hκ1lo hκ1hi hκ1lo
    hκ1hi hhalf he).1
  refine h.trans ?_
  have e1 : L.kKappa * εs * (L.kE4 * εs) ≤ L.kKappa * L.kE4 * εs := by
    have h2 : εs * εs ≤ εs * 1 := mul_le_mul_of_nonneg_left hεs1 hεs
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hKκ hKe)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hdom hεs]

/-- Arithmetic for the model error `d4`: with `Γ = σ sin s`, `0 < s ≤ 1`, `χ ≥ χ₁ / 2`,
`|d| ≤ G χ₁ / (χ σ Γ)` and `G ≤ K εs σ^2 s`, `|d| ≤ 4 K εs`. -/
private theorem m3_d4_est {d G χ χ₁ σ Γ s K εs : ℝ} (hσ : 0 < σ) (hχ₁ : 0 < χ₁) (hχ : χ₁ / 2 ≤ χ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hK : 0 ≤ K) (hεs : 0 ≤ εs) (hΓ : Γ = σ * Real.sin s)
    (hd : |d| ≤ G * χ₁ / (χ * σ * Γ)) (hG : G ≤ K * εs * σ ^ 2 * s) : |d| ≤ 4 * K * εs := by
  have hsin : s / 2 ≤ Real.sin s := ODE.half_le_sin hs0.le hs1
  have hsinpos : 0 < Real.sin s := by linarith
  have hχpos : 0 < χ := by linarith
  have hΓpos : 0 < Γ := by rw [hΓ]; positivity
  have hden : 0 < χ * σ * Γ := by positivity
  refine hd.trans ?_
  rw [div_le_iff₀ hden, hΓ]
  have h1 : G * χ₁ ≤ K * εs * σ ^ 2 * s * χ₁ := mul_le_mul_of_nonneg_right hG hχ₁.le
  have h2 : K * εs * σ ^ 2 * s * χ₁ ≤ K * εs * σ ^ 2 * s * (2 * χ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : K * εs * σ ^ 2 * s * (2 * χ) ≤ K * εs * σ ^ 2 * (2 * Real.sin s) * (2 * χ) := by
    have := mul_le_mul_of_nonneg_left (show s ≤ 2 * Real.sin s by linarith)
      (show 0 ≤ K * εs * σ ^ 2 by positivity)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  nlinarith

/-- On the stage window `[tIn, tB]` of stage `m`, the readout `calG` of the top layer `m + 1` of a
family member is `calGState` of the top layer of the member state. -/
theorem m3_calG_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) :
    (Protocol.familyReadout W P N1 k (m + 1) l).calG P N1 k (m + 1) t =
      Skeleton.StageAux.GrowthReadings.calGState (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (Fin.last m) := by
  set S := Protocol.familyReadout W P N1 k (m + 1) l
  set pd := Protocol.protocolData W.CS P N1 k
  set y := (Protocol.Readout.stageSetup pd m).family pd.pr pd.th l t
  have hφtop : S.phi (m + 1) t =
      Real.arcsin (Readings.ehat (Protocol.Readout.stageSetup pd m).P y (Fin.last m) 0) :=
    Skeleton.StageAux.Bridge.familyReadout_phi_eq W P N1 k l hw (Fin.last m)
  have hψ : S.psi t = y.psi := Skeleton.StageAux.Bridge.familyReadout_psi_eq W P N1 k l hw
  unfold SkeletonReadout.calG Skeleton.StageAux.GrowthReadings.calGState
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
    Skeleton.StageAux.ReadoutAlong.sum_Ico_one_eq_sum_fin _ (Nat.le_succ _)]
  congr 1
  · unfold SkeletonReadout.ramp SkeletonReadout.Aamp SkeletonReadout.thetaPair SkeletonReadout.tilt
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero m),
        one_mul, hφtop, hψ,
      ← Skeleton.ReadoutDict.stageOut_P_A0_eq W P N1 k m, sub_neg_eq_add]
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlast : (i < Fin.last m) ↔ i.val + 1 < m + 1 := by grind
    by_cases hi : i.val + 1 < m + 1
    · rw [ite_eq_left hi, ite_eq_left (hlast.2 hi)]
      have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq W P N1 k l hw i
      have hφi : S.phi (i.val + 1) t =
          Real.arcsin (Readings.ehat (Protocol.Readout.stageSetup pd m).P y i 0) :=
        Skeleton.StageAux.Bridge.familyReadout_phi_eq W P N1 k l hw i
      unfold SkeletonReadout.Aamp SkeletonReadout.Pamp SkeletonReadout.thetaPair
          SkeletonReadout.tilt
        Readings.Aamp Readings.Pamp
      rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _),
          ite_eq_right (Nat.succ_ne_zero _),
        Skeleton.StageAux.ReadoutAlong.familyReadout_ramp_eq, hz,
        Skeleton.StageAux.Bridge.familyReadout_Theta_eq W P N1 k l hw i,
        ← Skeleton.StageAux.ReadoutAlong.stageSetup_P_Nlay W P N1 k m i, hφtop, hφi]
      rfl
    · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi (hlast.1 h))]

/-- The equation M3 and the coefficient bounds of the reduced steer system. Under the hypotheses of
Lemma 4.14 up to `t'`, the steer facts, `Theta < 0` for the top layer on the steer and an old-layer
bound `kOldGrad εs σ^2 s` on the old part of `calG`, the model variables `v` and `d4` are
continuous, `v` solves `v' = fsteerFirst - ksteer v^2` on `(0, 1)` and `v' = fsteerDip - ksteer v^2`
after `1`, `|c4 - 1| ≤ kRed εs`, and `|d4| ≤ kRed εs` on the whole model interval. -/
theorem steerReductionSlope_core {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {lam t' : ℝ} (hP : P.Admissible) (hL : L.Valid) (hLD : L.Dominates W P)
    (hεs : 0 < εs) (hSE : StageAnalysis.SmallEnough W L P ε εs)
    (hF : SteerClosedFacts.SteerFacts W P εs N1 k n lam t')
    (hhyp : StageAnalysis.SteerReductionHyp W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t')
    (hneg : ∀ t ∈ Icc (Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1) t < 0)
    (hold : ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) t',
      |∑ i ∈ Finset.range (n + 1 - 1), (Protocol.familyReadout W P N1 k (n + 1) lam).Aamp P N1 i t *
          Real.sin ((Protocol.familyReadout W P N1 k (n + 1) lam).thetaPair i (n + 1) t)| ≤
        L.kOldGrad * εs * (Protocol.familyReadout W P N1 k (n + 1) lam).sigma (n + 1 - 1) ^ 2 *
          (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1)) :
    let M := StageAnalysis.steerSystemOf P N1 k
      (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam t'
    ContinuousOn M.v (Icc 0 M.tauEnd) ∧ ContinuousOn M.d4 (Icc 0 M.tauEnd) ∧
    (∀ τ ∈ Ioo 0 (min 1 M.tauEnd),
      HasDerivAt M.v (M.fsteerFirst ⟨P.eta, P.eta2⟩ τ - M.ksteer τ * M.v τ ^ 2) τ) ∧
    (∀ τ ∈ Ioo 1 M.tauEnd, HasDerivAt M.v (M.fsteerDip ⟨P.eta, P.eta2⟩ τ -
      M.ksteer τ * M.v τ ^ 2) τ) ∧
    |M.c4 - 1| ≤ L.kRed * εs ∧ ∀ τ ∈ Icc 0 M.tauEnd, |M.d4 τ| ≤ L.kRed * εs := by
  obtain ⟨-, h2m, hH, hB, hBJ, ht1, ht'B, hBS, _, hlamle, hZid, hχ1, -, -, hκ1,
      hζ1, he4, -, -, hbox⟩ :=
    id hhyp
  have hn : 1 ≤ n := by omega
  set S := Protocol.familyReadout W P N1 k (n + 1) lam
  set pd := Protocol.protocolData W.CS P N1 k
  have RE := hF.reducedEqs hP hhyp hneg
  have hεs0 : 0 ≤ εs := hεs.le
  have htInOne : S.tIn (n + 1) ≤ S.tOne (n + 1) ∧ S.tOne (n + 1) ≤ t' := by
    rw [hF.tIn_eq, hF.tOne_eq]; exact ⟨hF.tIn_le_tOne, hF.tOne_le⟩
  obtain ⟨hκ1lo, hκ1hi, -⟩ := hbox (S.tOne (n + 1)) htInOne
  have hc4 : |coefC4 P N1 k S (n + 1) - 1| ≤ L.kRed * εs :=
    m3_c4_box hεs0 (by linarith [hSE.epss_le_half]) hL.kKappa_pos.le hL.kE4_pos.le
      hSE.halfKappa hLD.kRed_dom_c4 hF.sinTilt_pos hκ1lo hκ1hi he4
  refine ⟨RE.v_cont, RE.d4_cont, RE.eqM3a, RE.eqM3b, hc4, fun τ hτ ↦ ?_⟩
  have ht : steerTime P N1 k S (n + 1) τ ∈ Icc (S.tOne (n + 1)) t' :=
    RecoverS.timeOf_mem_Icc hF.Gam_pos hτ
  set t := steerTime P N1 k S (n + 1) τ with htdef
  have htw : Protocol.Readout.tIn pd n ≤ t ∧ t ≤ Protocol.Readout.tB pd n := by
    rw [hF.tOne_eq] at ht; exact ⟨hF.tIn_le_tOne.trans ht.1, ht.2.trans hF.le_tB⟩
  have htIn : S.tIn (n + 1) ≤ t := by rw [hF.tIn_eq]; exact htw.1
  have hth : 0 ≤ pd.th.detLo ∧ 0 ≤ pd.th.lenLo ∧ 0 ≤ pd.th.z2Lo := by
    have h := ReadoutAlong.thresholds_protocolData W.CS P N1 k
    exact ⟨h.det, h.len, h.z2⟩
  have hnd := fun j : Fin (n + 1) ↦
    SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hF.sol hth j htw htw
  have hχne : S.zeta (n + 1) t ≠ 0 := by
    have := (hnd (Fin.last n)).2.1; simpa [Fin.val_last] using this
  have hχ : 0 < chi S (n + 1) t := norm_pos_iff.2 hχne
  have hz2top : 0 < S.zeta (n + 1) t 1 := by
    have := (hnd (Fin.last n)).2.2 (by simp [Fin.val_last]); simpa [Fin.val_last] using this
  have hacoef : S.acoef P N1 k (n + 1) t =
      S.calG P N1 k (n + 1) t / (N P N1 (n + 1) * ‖S.zeta (n + 1) t‖) :=
    SteerAcoefWindow.familyReadout_acoef_eq_calG W P N1 k lam htw hz2top
  have hramps := SteerSystemBridge.ramp_eq_one_of_hypH hH.1 hP.eta_one htIn
  have hramp : S.ramp P N1 k (n + 1 - 1) t = 1 := hramps n (Finset.mem_Ico.2 ⟨hn, by omega⟩)
  have hGam := SteerSystemBridge.Gam_eq_sigma_mul_sinTilt P N1 k S (n + 1)
  have hσ : 0 < S.sigma (n + 1 - 1) := by rw [Nat.add_sub_cancel]; exact hF.sigma_pos
  have hold := hold t ⟨htIn, ht.2⟩
  have hramps_old : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 - 2 → S.ramp P N1 k i t = 1 :=
    fun i hi1 hi2 ↦ hramps i (Finset.mem_Ico.2 ⟨hi1, by omega⟩)
  have hGold : |SteerSystemBridge.calGold P N1 k S (n + 1) t| ≤
      L.kOldGrad * εs * S.sigma (n + 1 - 1) ^ 2 * S.sTilt P N1 k (n + 1) := by
    rw [SteerAcoefWindow.calGold_eq_sum hramps_old]; exact hold
  have hd4 := SteerSystemBridge.coefD4_box (by omega) (hF.N_ne (n + 1) (by omega)) hχ hσ
    hF.sinTilt_pos hF.chiOne_pos.le hacoef hramp hGold
  obtain ⟨hbs1, -, -, -⟩ := hBS t ht
  have h4 := m3_d4_est (d := coefD4 P N1 k S (n + 1) t) hσ hF.chiOne_pos
    (by unfold chi chiOne at *; linarith [hbs1]) hF.sTilt_pos (by linarith [hF.sTilt_le])
      hL.kOldGrad_pos.le
    hεs0 hGam hd4 le_rfl
  change |coefD4 P N1 k S (n + 1) t| ≤ L.kRed * εs
  have := mul_le_mul_of_nonneg_right hLD.kRed_dom_d4 hεs0
  linarith

end SteerM3Core
end StageAux
end Skeleton
end AffineCore
