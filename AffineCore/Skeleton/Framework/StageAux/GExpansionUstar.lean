/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Framework.StageAux.GExpansion
import AffineCore.Skeleton.Framework.StageAux.GExpansionArith

/-!
# Windows for the growing-mode slope along a growth run

`u* = sqrt (b / a)` of the new layer equals `N |ζ| / σ` times `sqrt` of the ratio of the sine window
and the `calGState` window (`ustar_eq_base_mul_sqrt`). The windows of the expansion then put `u*`
within `1 ± (K3 + Kg) εs` of `N |ζ| / σ` (`ustarWindowAlong_of`) and `(N / σ) / u*` near one
(`eigenRatioAlong_of`), with monotone versions in the constants.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansion

open BoxesGrowth Protocol Leaves GrowthReadings RecoverGTop

/-- If `r ∈ [1 - K3 ε, 1]` and `g ∈ 1 ± Kg ε` with `Kg ε ≤ 1/2`, then `sqrt (r / g)` lies in
`1 ± (K3 + Kg) ε`. -/
private theorem sqrt_ratio_window {r g K3 Kg ε : ℝ} (hε : 0 ≤ ε) (hK3 : 0 ≤ K3) (hKg : 0 ≤ Kg)
    (hK31 : K3 * ε ≤ 1) (hKg2 : Kg * ε ≤ 1 / 2) (hr : 1 - K3 * ε ≤ r ∧ r ≤ 1)
    (hg : 1 - Kg * ε ≤ g ∧ g ≤ 1 + Kg * ε) :
    1 - (K3 + Kg) * ε ≤ Real.sqrt (r / g) ∧ Real.sqrt (r / g) ≤ 1 + (K3 + Kg) * ε := by
  have hginv := GExpansionArith.inv_window hKg2 hg.1 hg.2
  have hr' : 1 - K3 * ε ≤ r ∧ r ≤ 1 + 0 := ⟨hr.1, by linarith [hr.2]⟩
  have hm := GExpansionArith.mul_window (mul_nonneg hK3 hε) le_rfl (mul_nonneg hKg hε)
    hK31 (by linarith) hr' hginv
  rw [div_eq_mul_inv]
  have hlo := (GExpansionArith.sqrt_window (by positivity : (0 : ℝ) ≤ K3 * ε + Kg * ε)
    (by positivity : (0 : ℝ) ≤ 0 + 2 * (Kg * ε) + 0 * (2 * (Kg * ε))) hm.1 hm.2).1
  have hhi : Real.sqrt (r * g⁻¹) ≤ 1 + Kg * ε := by
    have h1 : r * g⁻¹ ≤ (1 + Kg * ε) ^ 2 := by nlinarith [hm.2, mul_nonneg hKg hε]
    calc Real.sqrt (r * g⁻¹) ≤ Real.sqrt ((1 + Kg * ε) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 + Kg * ε := Real.sqrt_sq (by nlinarith [mul_nonneg hKg hε])
  constructor
  · nlinarith [hlo]
  · nlinarith [hhi, mul_nonneg hK3 hε]

/-- `u* = (N |ζ| / σ) sqrt ((sin (relTilt) / sin s) / (calGState / (σ² sin s)))` for the top layer,
when the previous layer has zero tilt. -/
private theorem ustar_eq_base_mul_sqrt {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) (hm : 1 ≤ m) {σ s : ℝ} (hσ : 0 < σ) (hsin : 0 < Real.sin s)
    (hN : 0 < P.Nlay (Fin.last m))
    (hχ : 0 < ‖Readings.zeta P y (Fin.last m)‖)
    (hζ2 : 0 < Readings.zeta P y (Fin.last m) 1)
    (hchart : ∀ k : Fin (m + 1), k < Fin.last m → 0 < Readings.zeta P y k 1)
    (hpar : BoxesGrowth.tiltChart P y ⟨m - 1, by omega⟩ = 0)
    (hG : 0 < GrowthReadings.calGState eta P t y (Fin.last m)) :
    Readings.ustar eta P t y (Fin.last m) =
      (P.Nlay (Fin.last m) * ‖Readings.zeta P y (Fin.last m)‖ / σ) *
        Real.sqrt ((Real.sin (BoxesGrowth.relTilt P y (Fin.last m)) / Real.sin s) /
          (GrowthReadings.calGState eta P t y (Fin.last m) / (σ ^ 2 * Real.sin s))) := by
  set N := P.Nlay (Fin.last m)
  set χ := ‖Readings.zeta P y (Fin.last m)‖
  set G := GrowthReadings.calGState eta P t y (Fin.last m)
  have hrel : BoxesGrowth.relTilt P y (Fin.last m) = BoxesGrowth.tiltChart P y (Fin.last m) := by
    unfold BoxesGrowth.relTilt
    rw [dite_eq_right (by simp [Fin.val_last]; omega)]
    have : (⟨(Fin.last m).val - 1, by rw [Fin.val_last]; omega⟩ : Fin (m + 1)) =
        ⟨m - 1, by omega⟩ := Fin.ext (by simp [Fin.val_last])
    rw [this, hpar, sub_zero]
  set ϑ := BoxesGrowth.tiltChart P y (Fin.last m)
  have hb : Readings.bcoef P y (Fin.last m) = N * χ * Real.sin ϑ :=
    GrowthReadings.bcoef_eq_chart P y (Fin.last m)
  have ha : Readings.acoef eta P t y (Fin.last m) = G / (N * χ) :=
    GrowthReadings.acoef_eq_calGState_div eta P t y (Fin.last m) hζ2 hchart
  have hNχ : 0 < N * χ := mul_pos hN hχ
  have hratio : Readings.bcoef P y (Fin.last m) / Readings.acoef eta P t y (Fin.last m) =
      (N * χ) ^ 2 * (Real.sin ϑ / G) := by grind
  have hrg : (Real.sin ϑ / Real.sin s) / (G / (σ ^ 2 * Real.sin s)) = σ ^ 2 * (Real.sin ϑ / G) := by
    grind
  unfold Readings.ustar
  rw [hrel, hratio, hrg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNχ.le,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le]
  field_simp

/-- `UstarWindowAlong` is monotone in its constant. -/
private theorem ustarWindowAlong_mono (d : LeafData) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    {K K' : ℝ} (hKK : K ≤ K') (hεs : 0 ≤ d.epsS) (hN : 0 ≤ NTopG d) (hσ : 0 ≤ sigJ d)
    (h : UstarWindowAlong d c x K) : UstarWindowAlong d c x K' := by
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  have hX : 0 ≤ NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ /
      sigJ d := div_nonneg (mul_nonneg hN (norm_nonneg _)) hσ
  have hKε : K * d.epsS ≤ K' * d.epsS := mul_le_mul_of_nonneg_right hKK hεs
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hX) h1
  · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hX)

/-- Along a growth run of leaf data in standing, the relative tilt input `I3` holds with
`kGrowthDrift`. -/
theorem i3_of_along (d : LeafData) (hst : GenStanding d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hA : Along d c x) : I3 d c x d.L.kGrowthDrift := by
  obtain ⟨-, -, -, hF⟩ := hA
  have hv := growthValues_ofLetters d hst.hcGeq
  intro t ht
  obtain ⟨h1, h2⟩ := (hF t ht).vth
  have hlo : (specVthTop d.cG d.pd d.j).lo' =
      d.cG.box.vthTopLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := rfl
  have hhi : (specVthTop d.cG d.pd d.j).hi' =
      d.cG.box.vthTopHiR * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := rfl
  have hf : (specVthTop d.cG d.pd d.j).f (x t) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := rfl
  rw [hlo, hf, hv.vthTopLoR, sAngG_eq] at h1
  rw [hhi, hf, hv.vthTopHiR, sAngG_eq, one_mul] at h2
  exact ⟨h1, h2⟩

/-- Along a growth run with the window `GWindowAlong` and the input `I3`, `UstarWindowAlong` holds
with constant `K3 + Kg`. -/
private theorem ustarWindowAlong_of (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} {Kg K3 : ℝ} (hA : Along d c x) (hGw : GWindowAlong d c x Kg)
    (hI3 : I3 d c x K3) (hKg : 0 ≤ Kg) (hK3 : 0 ≤ K3) (hKg2 : Kg * d.epsS ≤ 1 / 2)
    (hK31 : K3 * d.epsS ≤ 1) :
    UstarWindowAlong d c x (K3 + Kg) := by
  obtain ⟨hx, hx0, hass, hF⟩ := hA
  have hj := hst.one_le
  have hεs : 0 < d.epsS := hst.hεs
  obtain ⟨hs0, hsε, hε4⟩ := sAngG_window d hst
  have hs1 : sAngG d ≤ 1 := by linarith
  have hsin : 0 < Real.sin (sAngG d) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hσ : 0 < sigJ d := by
    unfold sigJ
    exact hst.hH.sigma_pos d.j (Nat.lt_succ_self _)
  have hN : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) := by
    rw [NTopG_eq]
    unfold NTopG
    exact lt_of_lt_of_le zero_lt_one (ScheduleAux.one_le_N d.P d.N1
      (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le (d.j + 1))
  have hv := growthValues_ofLetters d hst.hcGeq
  have hcb := chartBudgetG_of_standing d hst
  intro t ht
  obtain ⟨hζ2, -, hchart⟩ := run_charts_of d hst hcb ⟨hx, hx0, hass⟩ t ht
  have hχ : 0 < ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    rw [h0] at hζ2
    exact lt_irrefl _ hζ2
  have hpar :
      BoxesGrowth.tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ = 0 := by
    obtain ⟨h1, h2⟩ := (hF t ht).phiPrev
    have hlo : (specPhiPrev d.cG d.pd d.j).lo' =
        -(d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi) := rfl
    have hhi : (specPhiPrev d.cG d.pd d.j).hi' =
        d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := rfl
    have hf : (specPhiPrev d.cG d.pd d.j).f (x t) =
        BoxesGrowth.tiltChart (Readout.stageSetup d.pd d.j).P (x t) (BoxesGrowth.prevIdx d.j) := rfl
    rw [hlo, hf, hv.phiPrevR] at h1
    rw [hhi, hf, hv.phiPrevR] at h2
    have hidx : (BoxesGrowth.prevIdx d.j : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ := rfl
    rw [← hidx]
    linarith
  obtain ⟨hg1, hg2⟩ := hGw t ht
  obtain ⟨hϑ1, hϑ2⟩ := hI3 t ht
  have hr := GExpansionArith.sin_ratio_window hs0 hs1 hϑ2 hϑ1 hK31
  have hG : 0 < GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
      (Fin.last d.j) := by
    have hden : 0 < sigJ d ^ 2 * Real.sin (sAngG d) := by positivity
    have h1 : 0 < 1 - Kg * d.epsS := by linarith
    have := lt_of_lt_of_le h1 hg1
    rw [lt_div_iff₀ hden, zero_mul] at this
    exact this
  have hsq := sqrt_ratio_window hεs.le hK3 hKg hK31 hKg2 hr ⟨hg1, hg2⟩
  have heq := ustar_eq_base_mul_sqrt d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) hj hσ hsin
    hN hχ hζ2 hchart hpar hG
  have hX : 0 ≤ NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ /
      sigJ d := by
    have : 0 ≤ NTopG d := by rw [← NTopG_eq]; exact hN.le
    positivity
  rw [NTopG_eq] at heq
  rw [heq]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsq.1 hX
  · rw [mul_comm (1 + _)]
    exact mul_le_mul_of_nonneg_left hsq.2 hX

/-- If `χ ∈ [1 - a ε, 1 + 2 a ε]` and `q ∈ 1 ± b ε`, then `1/(χ q)` lies in
`[1 - (3a + b) ε, 1 + 2 (3a + b) ε]`. -/
private theorem inv_mul_window {χ q a b ε : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (3 * a + b) * ε ≤ 1 / 2)
    (hχ : 1 - a * ε ≤ χ ∧ χ ≤ 1 + 2 * (a * ε)) (hq : 1 - b * ε ≤ q ∧ q ≤ 1 + b * ε) :
    1 - (3 * a + b) * ε ≤ (χ * q)⁻¹ ∧ (χ * q)⁻¹ ≤ 1 + 2 * ((3 * a + b) * ε) := by
  have hb2 : b * ε ≤ 1 / 2 := by linarith
  have ha1 : a * ε ≤ 1 := by linarith
  have hm := GExpansionArith.mul_window (mul_nonneg ha hε) (by positivity : (0 : ℝ) ≤ 2 * (a * ε))
    (mul_nonneg hb hε) ha1 (by linarith) hχ hq
  have hlo : 1 - (3 * a + b) * ε ≤ χ * q := by nlinarith [hm.1]
  have hhi : χ * q ≤ 1 + (3 * a + b) * ε := by nlinarith
  exact GExpansionArith.inv_window hc hlo hhi

/-- Along a growth run with `GWindowAlong` and `I3`, `EigenRatioAlong` holds with constant
`2 (3 kGrowthDrift + K3 + Kg)`. -/
private theorem eigenRatioAlong_of (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} {Kg K3 : ℝ} (hA : Along d c x) (hGw : GWindowAlong d c x Kg)
    (hI3 : I3 d c x K3) (hKg : 0 ≤ Kg) (hK3 : 0 ≤ K3)
    (hsmall : (3 * d.L.kGrowthDrift + (K3 + Kg)) * d.epsS ≤ 1 / 2) :
    EigenRatioAlong d c x (2 * (3 * d.L.kGrowthDrift + (K3 + Kg))) := by
  have hεs : 0 < d.epsS := hst.hεs
  have hkGD : 0 < d.L.kGrowthDrift := hst.hL.kGrowthDrift_pos
  have hKg2 : Kg * d.epsS ≤ 1 / 2 := by nlinarith
  have hK31 : K3 * d.epsS ≤ 1 := by nlinarith
  have hKu2 : (K3 + Kg) * d.epsS ≤ 1 / 2 := by nlinarith
  have hχ1 : d.L.kGrowthDrift * d.epsS ≤ 1 := by nlinarith
  have hU := ustarWindowAlong_of d hst hA hGw hI3 hKg hK3 hKg2 hK31
  obtain ⟨hx, hx0, hass, hF⟩ := hA
  have hσ : 0 < sigJ d := by
    unfold sigJ
    exact hst.hH.sigma_pos d.j (Nat.lt_succ_self _)
  have hN : 0 < NTopG d := by
    unfold NTopG
    exact lt_of_lt_of_le zero_lt_one (ScheduleAux.one_le_N d.P d.N1
      (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le (d.j + 1))
  have hv := growthValues_ofLetters d hst.hcGeq
  have hcb := chartBudgetG_of_standing d hst
  intro t ht
  set χ := ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖
  set u := Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j)
  obtain ⟨hζ2, -, -⟩ := run_charts_of d hst hcb ⟨hx, hx0, hass⟩ t ht
  have hχ0 : 0 < χ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    rw [h0] at hζ2
    exact lt_irrefl _ hζ2
  have hχw : 1 - d.L.kGrowthDrift * d.epsS ≤ χ ∧ χ ≤ 1 + 2 * (d.L.kGrowthDrift * d.epsS) := by
    obtain ⟨h1, h2⟩ := (hF t ht).chi
    have hlo : (specChi d.cG d.pd d.j).lo' = d.cG.box.chiLoR := rfl
    have hhi : (specChi d.cG d.pd d.j).hi' = d.cG.box.chiHiR := rfl
    have hf : (specChi d.cG d.pd d.j).f (x t) = χ := rfl
    rw [hlo, hf, hv.chiLoR] at h1
    rw [hhi, hf, hv.chiHiR] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hu1, hu2⟩ := hU t ht
  have hbase : 0 < NTopG d * χ / sigJ d := by positivity
  set q := u / (NTopG d * χ / sigJ d) with hqdef
  have hq : 1 - (K3 + Kg) * d.epsS ≤ q ∧ q ≤ 1 + (K3 + Kg) * d.epsS := by
    constructor
    · rw [hqdef, le_div_iff₀ hbase]; exact hu1
    · rw [hqdef, div_le_iff₀ hbase]; exact hu2
  have hratio : (NTopG d / sigJ d) / u = (χ * q)⁻¹ := by grind
  rw [hratio]
  have hw := inv_mul_window hεs.le hkGD.le (by positivity : (0 : ℝ) ≤ K3 + Kg) hsmall
    hχw hq
  constructor
  · linarith [hw.1]
  · linarith [hw.2]

/-- `ustarWindowAlong_of` with any larger constant `K` with `K εs ≤ 1/2`. -/
theorem ustarWindowAlong_of_le (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} {Kg K3 K : ℝ} (hA : Along d c x) (hGw : GWindowAlong d c x Kg)
    (hI3 : I3 d c x K3) (hKg : 0 ≤ Kg) (hK3 : 0 ≤ K3) (hK : K3 + Kg ≤ K)
    (hKε : K * d.epsS ≤ 1 / 2) : UstarWindowAlong d c x K := by
  have hεs : 0 < d.epsS := hst.hεs
  have hKg2 : Kg * d.epsS ≤ 1 / 2 := by nlinarith
  have hK31 : K3 * d.epsS ≤ 1 := by nlinarith
  have hσ : 0 ≤ sigJ d := by
    unfold sigJ
    exact (hst.hH.sigma_pos d.j (Nat.lt_succ_self _)).le
  have hN : 0 ≤ NTopG d := by
    unfold NTopG
    exact zero_le_one.trans (ScheduleAux.one_le_N d.P d.N1
      (ScheduleAux.one_le_N0 d.P hst.hP.one_le_A0) hst.hN1.le (d.j + 1))
  exact ustarWindowAlong_mono d hK hεs.le hN hσ
    (ustarWindowAlong_of d hst hA hGw hI3 hKg hK3 hKg2 hK31)

/-- `EigenRatioAlong` is monotone in its constant. -/
private theorem eigenRatioAlong_mono (d : LeafData) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    {K K' : ℝ} (hKK : K ≤ K') (hεs : 0 ≤ d.epsS) (h : EigenRatioAlong d c x K) :
    EigenRatioAlong d c x K' := by
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  have hKε : K * d.epsS ≤ K' * d.epsS := mul_le_mul_of_nonneg_right hKK hεs
  exact ⟨by linarith, by linarith⟩

/-- `eigenRatioAlong_of` with any larger constant `K` with `K εs ≤ 1/2`. -/
theorem eigenRatioAlong_of_le (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)} {Kg K3 K : ℝ} (hA : Along d c x) (hGw : GWindowAlong d c x Kg)
    (hI3 : I3 d c x K3) (hKg : 0 ≤ Kg) (hK3 : 0 ≤ K3)
    (hK : 2 * (3 * d.L.kGrowthDrift + (K3 + Kg)) ≤ K) (hKε : K * d.epsS ≤ 1 / 2) :
    EigenRatioAlong d c x K := by
  have hεs : 0 < d.epsS := hst.hεs
  have hsmall : (3 * d.L.kGrowthDrift + (K3 + Kg)) * d.epsS ≤ 1 / 2 := by nlinarith
  exact eigenRatioAlong_mono d hK hεs.le (eigenRatioAlong_of d hst hA hGw hI3 hKg hK3 hsmall)

end GExpansion
end StageAux
end Skeleton
end AffineCore
