/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.Landing.PreCrossing.DressedPrefix

/-!
# The dressed run as a flat manoeuvre and the sign of the landing function

After the crossing `Φ ≤ 2.75` (`dressed_post_clock`), and the crossing time of a dressed
pre-crossing run lies in `[1.8990, 1.9087]` (`dressed_cert`). With its slopes at the crossing and
at landing, the dressed prefix of a stage is a flat manoeuvre (`dressed_run_is_flatManoeuvre`).
Defines the dressing errors `realEps1`, `realEps2`, `realEps3`, the coefficients `aGen`, `bGen`
with their rows `GenRows`, and the fan sum `Ufan`, and shows that the landing function changes sign
on the window `[1.47, 1.60]` (`hii_of_W`). The pre-crossing run, the excursion and the slope bounds
are in `BoussinesqBlowup.StageStep.Landing.PreCrossing.DressedPrefix`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- The numerical step of `dressed_post_clock`: the energy inequality for `Φ` and `log C` with
`Φv ≤ 1.42`, `Cv ≥ 0.9999` and `C ≤ 32/5` forces `Φ ≤ 2.75`. -/
private theorem dressed_post_clock_aux_num {Φ Φv Cv C : ℝ} (hΦv : 1 ≤ Φv ∧ Φv ≤ 1.42)
    (hCv : 0.9999 ≤ Cv) (hC0 : 0 < C) (hC : C ≤ 32 / 5)
    (hE : Φ ^ 2 / 2 - 1.346 * Real.log C ≤ Φv ^ 2 / 2 - 1.346 * Real.log Cv) : Φ ≤ 2.75 := by
  have hlog64 : Real.log (32 / 5) ≤ 1.9864 := by cega
  have hlogC : Real.log C ≤ 1.9864 := (Real.log_le_log hC0 hC).trans hlog64
  have hlogCv : -0.00011 ≤ Real.log Cv := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Cv)
    have hi : Cv⁻¹ ≤ 0.9999⁻¹ := by rw [inv_le_inv₀ (by linarith) (by norm_num)]; exact hCv
    norm_num at hi
    linarith
  have hΦv2 : Φv ^ 2 ≤ 1.42 ^ 2 := pow_le_pow_left₀ (by linarith [hΦv.1]) hΦv.2 2
  have hsq : Φ ^ 2 ≤ 2.75 ^ 2 := by nlinarith [hE, hlogC, hlogCv, hΦv2]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

/-- After the crossing, a dressed trajectory that starts at `C = ψ0 / tan ψ0` with `Φ ∈ [1, 1.42]`
and keeps `C ≤ 32/5` has `Φ ≤ 2.75`, the bound on the parent's clock during the hump. -/
theorem dressed_post_clock (ψ₀ σv D sv S : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (hσ : 0 ≤ σv ∧ σv ≤ 1.4112)
    (hD : 0 < D ∧ D ≤ 1.60) (hsv : 1 ≤ sv) (hS : sv < S) (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (y : ℝ → St) (hyc : ContinuousOn y (Icc sv S)) (Cfun : ℝ → ℝ)
    (hCfun : ∀ s ∈ Icc sv S, Cfun s = (y s).C)
    (hyd : ∀ s ∈ Ioo sv S, HasDerivAt y
      (ReducedSystem.dressedRsField ψ₀ d s
        (ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun s) (y s)) s)
    (hCv : (y sv).C = ψ₀ / Real.tan ψ₀) (hΦv : 1 ≤ (y sv).Φ ∧ (y sv).Φ ≤ 1.42)
    (hcap : ∀ s ∈ Icc sv S, (y s).C ≤ 32 / 5) :
    ∀ s ∈ Icc sv S, (y s).Φ ≤ 2.75 := by
  have hψ01 : ψ₀ ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  have hψhalf : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨htanpos, htan1, htan2⟩ := excursion_le_aux_tan ψ₀ hψ hψ01
  set m : ℝ := ψ₀ / Real.tan ψ₀ with hmdef
  have hm1 : m ≤ 1 := (div_le_one htanpos).2 htan1
  have hm0 : 0.9999 ≤ m := by rw [hmdef, le_div_iff₀ htanpos]; linarith [htan2]
  have hmpos : 0 < m := div_pos hψ htanpos
  have hτ : Real.tan ψ₀ / ψ₀ ≤ 1.0001 := by rw [div_le_iff₀ hψ]; linarith
  have hsv0 : 0 < sv := by linarith
  have hmon := dressed_post_monotone ψ₀ σv D sv S hψ hψhalf hσ.1 d heps hΛ hη (y sv)
      (by rw [hCv]; exact hmpos)
    (by rw [hCv]; exact hm1) hΦv.1 y rfl hyc Cfun hCfun hyd
  have hfloor : ∀ s ∈ Icc sv S, m ≤ (y s).C := fun s hs ↦ hCv.symm.trans_le (hmon s hs).1
  have hcap7 : ∀ s ∈ Icc sv S, |(y s).C| ≤ 7 := fun s hs ↦
    abs_le.2 ⟨by linarith [hfloor s hs, hmpos], by linarith [hcap s hs]⟩
  have hcapL := dressed_post_cap ψ₀ σv D sv S hψ hψ01 hσ hD hsv0 hS d heps hΛ hη y hyc Cfun hCfun
      hyd hfloor hcap7
  have hCd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 0
  have hΦd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀))
        t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 1
  have hp : ∀ t ∈ Ioo sv S, 0 ≤ ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t ∧
      ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t ≤ 1.337 / (y t).C := by
    intro t ht
    have htI : t ∈ Icc sv S := ⟨ht.1.le, ht.2.le⟩
    have hC0 : 0 < (y t).C := hmpos.trans_le (hfloor t htI)
    have hpt : ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t =
        ReducedSystem.flatRealizedControl ψ₀ σv D sv (fun _ ↦ (y t).C) t := by
      unfold ReducedSystem.flatRealizedControl; rw [hCfun t htI]
    rw [hpt]
    refine dressed_post_clock_aux_p hψ hψ1 hσ hD ht.1 hC0 (fun hnr ↦ ?_)
    have h3 := (hcapL t htI).2
    have hd0 : 0 ≤ t - sv := by linarith [ht.1]
    have hq1 : ((y sv).Φ + 0.0043) * (t - sv) ≤ 1.4243 * (1 / 5) :=
      mul_le_mul (by linarith [hΦv.2]) hnr hd0 (by norm_num)
    have hq2 : (t - sv) ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hd0 hnr 2
    have hCt : (y t).C ≤ 1.312 := by rw [hCv] at h3; linarith [hm1]
    calc (y t).C * (Real.tan ψ₀ / ψ₀) ≤
          1.312 * 1.0001 := mul_le_mul hCt hτ (by positivity) (by norm_num)
      _ ≤ 1.313 := by norm_num
  set a : ℝ := 1.346 with ha
  set E : ℝ → ℝ := fun s ↦ (y s).Φ ^ 2 / 2 - a * Real.log ((y s).C) with hE
  have hEd : ∀ t ∈ Ioo sv S,
      HasDerivAt E
      ((y t).Φ * ((1 + d.ε₁ t) *
        (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀))
      - a * (((y t).Φ + d.η t (y t).C) / (y t).C)) t := by
    intro t ht
    have hC0 : 0 < (y t).C := hmpos.trans_le (hfloor t ⟨ht.1.le, ht.2.le⟩)
    have h1 := (hΦd t ht).mul (hΦd t ht)
    have h2 := ((hCd t ht).log hC0.ne').const_mul a
    have h3 := (h1.div_const 2).sub h2
    have hfun : E = fun s' ↦ (y s').Φ * (y s').Φ / 2 - a * Real.log ((y s').C) := by cas
    rw [hfun]
    exact h3.congr_deriv (by ring)
  have hEle : ∀ t ∈ Ioo sv S,
      (y t).Φ * ((1 + d.ε₁ t) *
        (Real.sin (ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t) / ψ₀))
      - a * (((y t).Φ + d.η t (y t).C) / (y t).C) ≤ 0 := by
    intro t ht
    have htI : t ∈ Icc sv S := ⟨ht.1.le, ht.2.le⟩
    have hC0 : 0 < (y t).C := hmpos.trans_le (hfloor t htI)
    have hΦ1 : 1 ≤ (y t).Φ := hΦv.1.trans (hmon t htI).2
    obtain ⟨hp0, hp1⟩ := hp t ht
    set p := ReducedSystem.flatRealizedControl ψ₀ σv D sv Cfun t
    have hsin : Real.sin (ψ₀ * p) ≤ ψ₀ * p := Real.sin_le hp0
    have hpC : ψ₀ * p ≤ ψ₀ * (1.337 / (y t).C) := mul_le_mul_of_nonneg_left hp1 hψ.le
    have hε := abs_le.mp (heps t).1
    have hrate : (1 + d.ε₁ t) * (Real.sin (ψ₀ * p) / ψ₀) ≤ 1.0015 * (1.337 / (y t).C) := by
      have hs0 : 0 ≤ Real.sin (ψ₀ * p) / ψ₀ := by
        refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp0 ?_) hψ.le
        have : 1.337 / (y t).C ≤ 1.337 / 0.9999 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hm0.trans (hfloor t htI))
        nlinarith [Real.pi_gt_three, hψ01]
      have hs1 : Real.sin (ψ₀ * p) / ψ₀ ≤ 1.337 / (y t).C := by
        rw [div_le_iff₀ hψ]; linarith
      calc (1 + d.ε₁ t) * (Real.sin (ψ₀ * p) / ψ₀) ≤ 1.0015 * (Real.sin (ψ₀ * p) / ψ₀) :=
            mul_le_mul_of_nonneg_right (by linarith [hε.2]) hs0
        _ ≤ 1.0015 * (1.337 / (y t).C) := mul_le_mul_of_nonneg_left hs1 (by norm_num)
    have hηt : -0.0041 ≤ d.η t (y t).C := by
      unfold ReducedSystem.Dressing.η
      have h1 : |d.Λ t * (y t).C| ≤ 0.00032 * (32 / 5) := by
        rw [abs_mul]; exact mul_le_mul (hΛ t) (abs_le.2 ⟨by linarith, hcap t htI⟩)
            (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp h1).1, (abs_le.mp (hη t)).1]
    have hΦ0 : 0 ≤ (y t).Φ := by linarith
    have hA : (y t).Φ * ((1 + d.ε₁ t) * (Real.sin (ψ₀ * p) / ψ₀)) ≤
        (y t).Φ * (1.0015 * (1.337 / (y t).C)) :=
      mul_le_mul_of_nonneg_left hrate hΦ0
    have hB : a * ((0.9959 * (y t).Φ) / (y t).C) ≤ a * (((y t).Φ + d.η t (y t).C) / (y t).C) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hC0.le) (by rw [ha]; norm_num)
      nlinarith [hηt, hΦ1]
    have hkey : (y t).Φ * (1.0015 * (1.337 / (y t).C)) ≤ a * ((0.9959 * (y t).Φ) / (y t).C) := by
      rw [ha]
      have : (y t).Φ * (1.0015 * (1.337 / (y t).C)) =
          (1.0015 * 1.337) * ((y t).Φ / (y t).C) := by ring
      have : 1.346 * (0.9959 * (y t).Φ / (y t).C) =
          (1.346 * 0.9959) * ((y t).Φ / (y t).C) := by ring
      have hq : 0 ≤ (y t).Φ / (y t).C := div_nonneg hΦ0 hC0.le
      nlinarith [hq]
    linarith
  have hanti : AntitoneOn E (Icc sv S) := by
    have hEc : ContinuousOn E (Icc sv S) := by
      have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv S) :=
        (continuous_apply 0).comp_continuousOn hyc
      have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv S) :=
        (continuous_apply 1).comp_continuousOn hyc
      simp only [hE]
      exact ((hΦc.pow 2).div_const 2).sub
        ((hCc.log (fun s hs ↦ (hmpos.trans_le (hfloor s hs)).ne')).const_smul a |>.congr
          (fun s _ ↦ by simp [smul_eq_mul]))
    refine antitoneOn_of_deriv_nonpos (convex_Icc sv S) hEc ?_ ?_
    · rw [interior_Icc]; exact fun t ht ↦ (hEd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hEd t ht).deriv]; exact hEle t ht
  intro s hs
  have hEs : E s ≤ E sv := hanti (left_mem_Icc.2 hS.le) hs hs.1
  have hC0 : 0 < (y s).C := hmpos.trans_le (hfloor s hs)
  have hEs' : (y s).Φ ^ 2 / 2 - 1.346 * Real.log ((y s).C) ≤
      (y sv).Φ ^ 2 / 2 - 1.346 * Real.log ((y sv).C) := by
    omega
  exact dressed_post_clock_aux_num hΦv (hm0.trans_eq hCv.symm) hC0 (hcap s hs) hEs'

/-- The certified crossing: for a box point and a dressing in the realised box, the crossing time of
a dressed pre-crossing run lies in `[1.8990, 1.9087]` and the coast slope there in
`[1.3965, 1.4112]`. -/
theorem dressed_cert (hlw : LandingWindowsW) (k : ℕ) (hk : 1 ≤ k) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d)
    (hΦsv : 0 < (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) :
    R.sv ∈ Icc (1.8990 : ℝ) 1.9087 ∧ ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∈
      Icc (1.3965 : ℝ) 1.4112 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have h1 : k = 1 := by omega
    obtain ⟨hs, hσ, -, -⟩ := hlw.realizedBig.crossing ψ₀ c₀ Θ₀ w hbox d hd1 (hbig h1) R
    exact ⟨hs, hσ⟩
  · have hr := hsmall h
    have heps : ∀ s, |d.ε₁ s| ≤ 0.0008 ∧ |d.ε₂ s| ≤ 0.0008 ∧ |d.ε₃ s| ≤ 0.0008 :=
      fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
    have hψ := hbox.1.ψ₀_pos
    have hψ' : ψ₀ ≤ 1 / 2 := hbox.1.ψ₀_le.trans (by norm_num)
    have hCv : 0 < (R.x R.sv).C := by
      have h1 := R.crossing
      have hH : flatControl R.sv ≤ 1 := (flatRealizedControl_smooth_step_aux R.sv).2
      by_contra hle
      have hC0 : (R.x R.sv).C ≤ 0 := le_of_not_gt hle
      have htan : 0 ≤ Real.tan (ψ₀ * flatControl R.sv) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two
          (mul_nonneg hψ.le (flatRealizedControl_smooth_step_aux R.sv).1)
          (by nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hH hψ.le])
      have : overTilt ψ₀ (flatControl R.sv) (R.x R.sv).C ≤ 0 := by
        unfold overTilt; exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hC0 htan) hψ.le
      linarith
    have hσpos : 0 < ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by
      unfold ReducedSystem.dressedCoastSigma
      refine div_pos (mul_pos hΦsv
          (Real.tan_pos_of_pos_of_lt_pi_div_two hψ (by linarith [Real.pi_gt_three]))) hψ
    obtain ⟨Y, -, hy⟩ := ReducedSystem.flatOverTilt_endState_continuous ψ₀ _ R.sv d hd1 (R.x R.sv)
        hψ hψ' hCv hσpos
    obtain ⟨y, hy1, -⟩ := hy 1 one_pos
    have hD : (1 : ℝ) ∈ Ioc 0 rbD2 := ⟨one_pos, by unfold rbD2; norm_num⟩
    obtain ⟨Cfun, R', _, hsv, hm1, hm2, hσ, -⟩ :=
      realized_firstRoot_exists_fold_aux hbox hd1 heps hr.lam hr.eta
      (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : (4e-12 : ℝ) * 6 + 1e-10 ≤ 0.0002) R hD hy1
    obtain ⟨hs', hσ', -, -⟩ := hlw.dressedSmall.crossing ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R'
    rw [hsv] at hs'
    rw [hσ] at hσ'
    exact ⟨⟨by linarith [hs'.1], by linarith [hs'.2]⟩, ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩⟩

/-- A dressed run that has crossed and landed, with `C > 0` during the hump and `Φ ≥ 1` at landing,
is a flat manoeuvre of the dressed system with the same hump length and crossing time, whose
trajectory is the reduced state of the tower. -/
theorem DressedRun.flatManoeuvre {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1))
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.psi0 (k + 1) ≤ 1 / 2) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k t₁))
    (sv : ℝ) (hsv : 0 < sv)
    (hbefore : ∀ s ∈ Ico 0 sv,
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1)
    (hcross : overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1)
    (hland : T'.ofSlow k (sv + c.D) ≤ t₁)
    (hC : ∀ s ∈ Icc sv (sv + c.D), 0 < (T'.zOf k s).C) (hΦ : 1 ≤ (T'.zOf k (sv + c.D)).Φ) :
    ∃ M : ReducedSystem.FlatManoeuvre (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1)
      (T'.manStart (k + 1)))
        (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
          T'.growth (k + 1) (T'.manStart (k + 1))) d,
      M.D = c.D ∧ M.sv = sv ∧ ∀ s ∈ Icc 0 M.SD, M.traj s = T'.zOf k s := by
  have hsizes : (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧
      (∀ s, |d.Λ s| ≤ 0.00032) ∧
      ∀ s, |d.ηadd s| ≤ 0.002 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have h1 : k = 1 := by omega
      have hb := hbig h1
      exact ⟨fun s ↦ ⟨hb.eps1 s, hb.eps2 s, hb.eps3 s⟩, hb.lam, fun s ↦
          (hb.eta s).trans (by norm_num)⟩
    · have hb := hsmall h2
      exact ⟨fun s ↦ ⟨(hb.eps1 s).trans (by norm_num), (hb.eps2 s).trans (by norm_num),
          (hb.eps3 s).trans (by norm_num)⟩,
        fun s ↦ (hb.lam s).trans (by norm_num), fun s ↦ (hb.eta s).trans (by norm_num)⟩
  have hD : 0 < c.D := c.pos
  have hslow_of : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s
    unfold TowerData.slow TowerData.ofSlow
    have : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) = T'.varpiS k := rfl
    rw [this, show T'.manStart (k + 1) + s / T'.varpiS k - T'.manStart (k + 1) =
        s / T'.varpiS k by ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := by
    intro a b hab
    unfold TowerData.slow
    have : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) = T'.varpiS k := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hland' : sv + c.D ≤ T'.slow k t₁ := by grind
  have hms : T'.manStart (k + 1) ≤ t₁ := by
    have h1 : T'.manStart (k + 1) ≤ T'.ofSlow k (sv + c.D) := by
      unfold TowerData.ofSlow
      have : 0 ≤ (sv + c.D) / T'.varpiS k := div_nonneg (by linarith) hϖ.le
      linarith
    exact h1.trans hland
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ by rfl
  obtain ⟨sv', σv, _, _, _, _, _, hbef, hX, -⟩ :=
    hR.preCrossing hϖ hψ₀ hΘ₀ hsvc hψ₀' t₁ ⟨hms, le_rfl⟩
      d hd1 hsol
  have hle1 : sv' ≤ sv := by
    by_contra hcon
    push Not at hcon
    have hmem : sv ∈ Ico 0 (min (T'.slow k t₁) sv') := ⟨hsv.le, lt_min (by linarith) hcon⟩
    have := hbef sv hmem
    rw [hzC] at this
    linarith [hcross]
  have hsv'U : sv' ≤ T'.slow k t₁ := by linarith
  obtain ⟨_, _, _, _, hσ, ⟨R, hRx, hRsv⟩, hctrlOT, hsolOT⟩ := hX hsv'U
  have hsvEq : sv' = sv := by grind
  subst hsvEq
  have hmin : min (T'.slow k t₁) (sv' + c.D) = sv' + c.D := min_eq_right hland'
  rw [hmin] at hsolOT hctrlOT
  have hOT : ReducedSystem.IsFlatOverTiltTrajectory (T'.psi0 (k + 1))
      (ReducedSystem.dressedCoastSigma (T'.psi0 (k + 1)) d R.sv (R.x R.sv)) c.D
      R.sv d (R.x R.sv) (T'.zOf k) := by
    rw [hRx, hRsv, ← hσ]
    refine ⟨rfl, hsolOT.1, fun s hs ↦ ?_⟩
    have h := hsolOT.2 s hs
    rw [ReducedSystem.flat_bridge _ _ _ _ _ d _ hψ₀ (hC s ⟨hs.1.le, hs.2.le⟩)] at h
    exact h
  obtain ⟨h, hh⟩ := ReducedSystem.holdTrajectory_exists (T'.psi0 (k + 1)) hψ₀ hψ₀' d hd1 hsizes.1
      hsizes.2.1 hsizes.2.2
    (R.sv + c.D) (T'.zOf k (R.sv + c.D)) (by rw [hRsv]; exact hC _ ⟨by linarith, le_rfl⟩)
      (by rw [hRsv]; exact hΦ)
  refine ⟨⟨R, c.D, hD, T'.zOf k, hOT, h, hh⟩, rfl, hRsv, fun s hs ↦ ?_⟩
  unfold ReducedSystem.FlatManoeuvre.traj
  simp only [ReducedSystem.FlatManoeuvre.SD] at hs
  split_ifs with h1 h2
  · rw [hRx]
  · rfl
  · exact absurd hs.2 h2

/-- The dressed prefix of a partial stage run that has crossed and landed is a flat manoeuvre whose
trajectory is the tower's reduced state. -/
theorem dressed_run_is_flatManoeuvre {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (Cg : ℝ → ℝ) (hS : T.State Cg k) (hwfk : (T'.bg k t₁).WellFormed) (hϖ : 0 < T'.varpiS k)
    (hψ₀ : 0 < T'.psi0 (k + 1))
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (hψ₀' : T'.psi0 (k + 1) ≤ 1 / 2) (d : ReducedSystem.Dressing) (hd1 : d.IsC1)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k t₁))
    (sv : ℝ) (hsv : 0 < sv)
    (hbefore : ∀ s ∈ Ico 0 sv,
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) < 1)
    (hcross : overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1)
    (hland : T'.ofSlow k (sv + c.D) ≤ t₁)
    (hC : ∀ s ∈ Icc sv (sv + c.D), 0 < (T'.zOf k s).C) (hΦ : 1 ≤ (T'.zOf k (sv + c.D)).Φ) :
    ∃ M : ReducedSystem.FlatManoeuvre (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1)
      (T'.manStart (k + 1)))
        (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
          T'.growth (k + 1) (T'.manStart (k + 1))) d,
      M.D = c.D ∧ M.sv = sv ∧ ∀ s ∈ Icc 0 M.SD, M.traj s = T'.zOf k s :=
  (hrun.dressedRun hk Cg hS hwfk).flatManoeuvre hk hϖ hψ₀ hΘ₀ hsvc hψ₀' d hd1 hbig hsmall hsol sv
    hsv hbefore hcross hland hC hΦ

namespace TowerData
variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The first dressing error, the drift `A_k(t) / A_k(t_ms) - 1` of the parent's gradient size at
slow time `s` (equation (9.8) of the book). -/
@[expose] def realEps1 (k : ℕ) (s : ℝ) : ℝ :=
  T.Agrad k (T.ofSlow k s) / T.Agrad k (T.manStart (k + 1)) - 1

/-- The second dressing error, the relative deviation of the child's feed coefficient from its value
in the reduced equation, at slow time `s`. -/
@[expose] def realEps2 (k : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (κ * T.Aflat4 (k + 1)) *
      (-(inner ℝ (perp (T.xiN (k + 1) (T.ofSlow k s))) (T.Glt (k + 1) (T.ofSlow k s))) /
        (‖T.xiN (k + 1) (T.ofSlow k s)‖ ^ 2 * T.Aflat4 (k + 1))) *
      feedDen (T.psi0 (k + 1)) (T.childC k (T.ofSlow k s)) /
        (T.psi0 (k + 1) * T.levelScale k * T.varpiS k) - 1

/-- The third dressing error, the relative deviation of the child's torque coefficient from its
value in the reduced equation, at slow time `s`. -/
@[expose] def realEps3 (k : ℕ) (s : ℝ) : ℝ :=
  T.psi0 (k + 1) * T.levelScale k * Real.sqrt (κ * T.Aflat4 (k + 1)) *
      inner ℝ (perp (T.xiN (k + 1) (T.ofSlow k s)))
        ((‖T.xiN k (T.ofSlow k s)‖)⁻¹ • T.xiN k (T.ofSlow k s)) / T.varpiS k - 1

/-- The weight `varpi (k - 1)^a + (psi0 (k + 1) varpi k / (psi0 k varpi (k - 1))) varpi k^a` of the
`a`-th time derivatives at stage `k`. -/
@[expose] def Wst (k a : ℕ) : ℝ :=
  T.varpiS (k - 1) ^ a + (T.psi0 (k + 1) * T.varpiS k / (T.psi0 k * T.varpiS (k - 1))) *
    T.varpiS k ^ a

/-- The torque coefficient of layer `l`, the first coordinate of its unit wave vector. -/
@[expose] def bGen (l : ℕ) (t' : ℝ) : ℝ := (unitVec (T.xiN l t')) 0

/-- The feed coefficient of layer `l`, `-⟨ξ^⊥, G⟩ / (‖ξ‖^2 Aflat4 l)`. -/
@[expose] def aGen (l : ℕ) (t' : ℝ) : ℝ :=
  -(inner ℝ (perp (T.xiN l t')) (T.Glt l t')) / (‖T.xiN l t'‖ ^ 2 * T.Aflat4 l)

/-- The time regularity rows up to order `n`: the `a`-th time derivatives of the coefficients
`bGen l` and `aGen l` are bounded by a constant times the fan sums `∑ psi0 (m + 1) varpi m^a` of the
stages from `l` on. -/
@[expose] def GenRows (n : ℕ) : Prop :=
  ∃ Cgen : ℝ, ∀ a ≤ n, ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin a (T.bGen l) (Ici 0) t'| ≤ Cgen * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ a ∧
      |iteratedDerivWithin a (T.aGen l) (Ici 0) t'| ≤ Cgen * ∑ m ∈ Finset.Icc (l - 1) k,
          T.psi0 (m + 1) * T.varpiS m ^ a

/-- The fan sum `∑_{m=l}^{k} psi0 (m + 1) varpi m^a`, normalised by `psi0 (l + 1)`. -/
@[expose]
def Ufan (l k a : ℕ) : ℝ := (∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ a) / T.psi0 (l + 1)

end TowerData

/-- The dictionary between a member and its flat manoeuvre: the manoeuvre ends at `t (k + 1)` and
there the reduced state reads `V = psi0 λ_k whatD`, the child tilt, the growth and the change of the
parent's vorticity. -/
theorem landing_positive_below_aux_dict {κ : ℝ} {Pr : Profiles} (T S : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext : ℝ) (hr : T.IsStageRun flatScheme S k c βnext)
    {c₀ Θ₀ w : ℝ} {d : ReducedSystem.Dressing}
    (M : ReducedSystem.FlatManoeuvre (S.psi0 (k + 1)) c₀ Θ₀ w d)
    (hMD : M.D = c.D)
    (htraj : ∀ s ∈ Icc 0 M.SD, M.traj s = S.zOf k s) :
    0 < S.varpiS k ∧ M.SD = S.slow k (S.t (k + 1)) ∧ S.ofSlow k M.SD = S.t (k + 1) ∧
      M.y (M.R.sv + M.D) = S.zOf k M.SD ∧
      (S.zOf k M.SD).V = S.psi0 (k + 1) * S.levelScale k * S.whatD (k + 1) (S.t (k + 1)) ∧
      (S.zOf k M.SD).C = S.childC k (S.t (k + 1)) ∧
      (S.zOf k M.SD).Θ = S.growth (k + 1) (S.t (k + 1)) ∧
      (S.zOf k M.SD).Φ = (S.Omega k (S.t (k + 1)) - S.Omega k (S.manStart (k + 1))) /
        Real.sqrt (κ * S.Agrad k (S.manStart (k + 1))) := by
  obtain ⟨ψref, -, -, hexc⟩ := hr.manoeuvre
  obtain ⟨sv, σv, hsv, h1, h2, -, -, h5⟩ := hexc
  have hSDdef : M.SD = M.R.sv + M.D := rfl
  have hSDge : M.R.sv ≤ M.SD := by rw [hSDdef]; linarith [M.D_pos]
  have hxC : ∀ s ∈ Icc 0 M.R.sv, (M.R.x s).C = S.childC k (S.ofSlow k s) := by
    intro s hs
    have ht := htraj s ⟨hs.1, hs.2.trans hSDge⟩
    unfold ReducedSystem.FlatManoeuvre.traj at ht
    rw [ite_eq_left hs.2] at ht
    rw [ht]; rfl
  have hsv_eq : M.R.sv = sv := by
    rcases lt_trichotomy M.R.sv sv with hlt | heq | hgt
    · exfalso
      have hb := h1 M.R.sv ⟨M.R.sv_pos.le, hlt⟩
      have hc := M.R.crossing
      rw [hxC _ ⟨M.R.sv_pos.le, le_rfl⟩] at hc
      beta_reduce at hb
      linarith
    · exact heq
    · exfalso
      have hb := M.R.before sv ⟨hsv.le, hgt⟩
      rw [hxC sv ⟨hsv.le, hgt.le⟩] at hb
      have hc := h2
      beta_reduce at hc
      linarith
  have hSD : M.SD = S.slow k (S.t (k + 1)) := by rw [hSDdef, hsv_eq, hMD, h5]
  have hslow : ∀ t', S.slow k t' = S.varpiS k * (t' - S.manStart (k + 1)) := by
    intro t'; unfold TowerData.slow TowerData.varpiS; ring
  have hϖ : 0 < S.varpiS k := by
    have hpos : 0 < S.slow k (S.t (k + 1)) := by rw [h5]; linarith [c.pos]
    rw [hslow] at hpos
    have hdt : 0 < S.t (k + 1) - S.manStart (k + 1) := by linarith [hr.tD_gt.2]
    by_contra hle
    push Not at hle
    nlinarith
  have hof : S.ofSlow k M.SD = S.t (k + 1) := by
    rw [hSD, hslow]
    unfold TowerData.ofSlow
    have hne := hϖ.ne'
    field_simp
    ring
  have hy : M.y (M.R.sv + M.D) = S.zOf k M.SD := by
    have ht := htraj M.SD ⟨M.R.sv_pos.le.trans hSDge, le_rfl⟩
    unfold ReducedSystem.FlatManoeuvre.traj at ht
    rw [ite_eq_right (by rw [hSDdef]; linarith [M.D_pos]), ite_eq_left (le_of_eq hSDdef)] at ht
    rw [← hSDdef]; exact ht
  refine ⟨hϖ, hSD, hof, hy, ?_, ?_, ?_, ?_⟩
  · change S.zOf k M.SD 3 = _; simp [TowerData.zOf, hof]
  · change S.zOf k M.SD 0 = _; simp [TowerData.zOf, hof]
  · change S.zOf k M.SD 2 = _; simp [TowerData.zOf, hof]
  · change S.zOf k M.SD 1 = _; simp [TowerData.zOf, hof]

/-- The part of the dictionary that `hii_of_W` uses: the end of the manoeuvre is `t (k + 1)`, and
there `V = psi0 λ_k whatD` and `Θ` is the growth. -/
private theorem hii_of_W_aux_dict {κ : ℝ} {Pr : Profiles} (T S : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext : ℝ) (hr : T.IsStageRun flatScheme S k c βnext)
    {c₀ Θ₀ w : ℝ} {d : ReducedSystem.Dressing}
    (M : ReducedSystem.FlatManoeuvre (S.psi0 (k + 1)) c₀ Θ₀ w d)
    (hMD : M.D = c.D)
    (htraj : ∀ s ∈ Icc 0 M.SD, M.traj s = S.zOf k s) :
    0 < S.varpiS k ∧ S.ofSlow k M.SD = S.t (k + 1) ∧ M.y (M.R.sv + M.D) = S.zOf k M.SD ∧
      (S.zOf k M.SD).V = S.psi0 (k + 1) * S.levelScale k * S.whatD (k + 1) (S.t (k + 1)) ∧
      (S.zOf k M.SD).Θ = S.growth (k + 1) (S.t (k + 1)) := by
  obtain ⟨hϖ, -, hof, hy, hV, -, hΘ, -⟩ :=
    landing_positive_below_aux_dict T S k c βnext hr M hMD htraj
  exact ⟨hϖ, hof, hy, hV, hΘ⟩

/-- The level factor is positive when the child's wave vector has positive component across the
parent's. -/
theorem hii_of_W_aux_lambda {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (k : ℕ)
    (hϖ : 0 < S.varpiS k)
    (hkhat : 0 < inner ℝ (perp (S.xiN (k + 1) (S.manStart (k + 1)))) (S.xiN k (S.manStart (k + 1))))
    (hne : S.levelScale k ≠ 0) : 0 < S.levelScale k := by
  have hψσ : 0 < S.psi0 (k + 1) * Real.sqrt (κ * S.Agrad k (S.manStart (k + 1))) := hϖ
  have hnum : 0 < Real.sqrt (κ * S.Agrad k (S.manStart (k + 1))) := by
    rcases (Real.sqrt_nonneg (κ * S.Agrad k (S.manStart (k + 1)))).eq_or_lt with h | h
    · rw [← h, mul_zero] at hψσ; exact absurd hψσ (lt_irrefl 0)
    · exact h
  have hb : S.xiN k (S.manStart (k + 1)) ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hkhat; exact lt_irrefl 0 hkhat
  have hkn : 0 < inner ℝ (perp (S.xiN (k + 1) (S.manStart (k + 1))))
      ((‖S.xiN k (S.manStart (k + 1))‖)⁻¹ • S.xiN k (S.manStart (k + 1))) := by
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hb)) hkhat
  unfold TowerData.levelScale at hne ⊢
  have hden : Real.sqrt (κ * S.Aflat4 (k + 1)) *
      inner ℝ (perp (S.xiN (k + 1) (S.manStart (k + 1))))
        ((‖S.xiN k (S.manStart (k + 1))‖)⁻¹ • S.xiN k (S.manStart (k + 1))) ≠ 0 := by grind
  have hsq : 0 < Real.sqrt (κ * S.Aflat4 (k + 1)) := by
    rcases (Real.sqrt_nonneg (κ * S.Aflat4 (k + 1))).eq_or_lt with h | h
    · exfalso; apply hden; rw [← h, zero_mul]
    · exact h
  exact div_pos hnum (mul_pos hsq hkn)

/-- If every flat manoeuvre with hump length `c.D` lands with `Θ > 0` and `ς V / Θ > 0`, then
`ς · landingFn c.D > 0`. -/
private theorem hii_of_W_aux_member {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext)
    (hdress : RunDressed T k run)
    (hlevel : ∀ c, 0 < inner ℝ (perp ((run c).xiN (k + 1) ((run c).manStart (k + 1))))
      ((run c).xiN k ((run c).manStart (k + 1))))
    (c : ControlMember flatScheme) (ς : ℝ)
    (hcell : ∀ (c₀ Θ₀ w : ℝ) (d : ReducedSystem.Dressing),
      IsBoxPoint ((run c).psi0 (k + 1)) c₀ Θ₀ w → d.IsC1 →
      (k = 1 → d.InRealizedBigBox) → (2 ≤ k → d.InRealizedSmallBox) →
      ∀ M : ReducedSystem.FlatManoeuvre ((run c).psi0 (k + 1)) c₀ Θ₀ w d, M.D = c.D →
        0 < (M.y (M.R.sv + M.D)).Θ ∧ 0 < ς * ((M.y (M.R.sv + M.D)).V / (M.y (M.R.sv + M.D)).Θ)) :
    0 < ς * TowerData.landingFn flatScheme k run c.D := by
  unfold TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]
  obtain ⟨_, c₀, Θ₀, w, hbox, d, hd, hbig, hsmall, M, hMD, htraj⟩ := hdress c
  have hr := hrun c
  obtain ⟨hϖ, _, hy, hV, -⟩ := hii_of_W_aux_dict T (run c) k c βnext hr M hMD htraj
  have hψ := hbox.1.ψ₀_pos
  obtain ⟨hΘ, hς⟩ := hcell c₀ Θ₀ w d hbox hd hbig hsmall M hMD
  have hVς : 0 < ς * (M.y (M.R.sv + M.D)).V := by
    have : ς * (M.y (M.R.sv + M.D)).V = ς * ((M.y (M.R.sv + M.D)).V / (M.y (M.R.sv + M.D)).Θ) *
        (M.y (M.R.sv + M.D)).Θ := by
      grind
    rw [this]; exact mul_pos hς hΘ
  rw [hy, hV] at hVς
  have hlamne : (run c).levelScale k ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul, mul_zero] at hVς; exact lt_irrefl 0 hVς
  have hlam := hii_of_W_aux_lambda (run c) k hϖ (hlevel c) hlamne
  have hsc : 0 < (run c).psi0 (k + 1) * (run c).levelScale k := mul_pos hψ hlam
  have heq :
      ς * ((run c).psi0 (k + 1) * (run c).levelScale k *
        (run c).whatD (k + 1) ((run c).t (k + 1))) =
      ((run c).psi0 (k + 1) * (run c).levelScale k) *
        (ς * (run c).whatD (k + 1) ((run c).t (k + 1))) := by ring
  rw [heq] at hVς
  exact pos_of_mul_pos_right hVς hsc.le

/-- The sign change of the landing function: under the windows `hW`, every dressed family of stage
runs has hump lengths `D₁`, `D₂ ∈ [1.47, 1.60]` with `landingFn D₁ ≤ 0 ≤ landingFn D₂`. -/
theorem hii_of_W {κ : ℝ} {Pr : Profiles} (hW : LandingWindowsW) (Cg : ℝ → ℝ) :
    ∀ (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ), 1 ≤ k → T.State Cg k →
      ∀ run : ControlMember flatScheme → TowerData κ Pr,
        (∀ c, T.IsStageRun flatScheme (run c) k c βnext) → RunDressed T k run →
        (∀ c, 0 < inner ℝ (perp ((run c).xiN (k + 1) ((run c).manStart (k + 1))))
          ((run c).xiN k ((run c).manStart (k + 1)))) →
        ∃ D₁ ∈ Icc (1.47 : ℝ) 1.60, ∃ D₂ ∈ Icc (1.47 : ℝ) 1.60,
          TowerData.landingFn flatScheme k run D₁ ≤ 0 ∧
          0 ≤ TowerData.landingFn flatScheme k run D₂ := by
  intro T k βnext hk _ run hrun hdress hlevel
  have hDhi : flatScheme.Dhi = 1.60 := flatScheme.Dhi_eq
  have hu0 : flatScheme.u0 = 0.2 := flatScheme.u0_eq
  have hC0 : ∀ c (c₀ Θ₀ w : ℝ), IsBoxPoint ((run c).psi0 (k + 1)) c₀ Θ₀ w →
      (run c).psi0 (k + 1) * c₀ ≤ 1 / 800 := by
    intro c c₀ Θ₀ w hbox
    have hc₀ := hbox.1.c₀_mem
    have hψle := (hdress c).1
    nlinarith [hc₀.1, hc₀.2, hbox.1.ψ₀_pos]
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1' : k = 1 := by omega
    obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = (6674268347 : ℝ) / 2 ^ 32 := ⟨_, rfl⟩
    obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = (6468109919 : ℝ) / 2 ^ 32 := ⟨_, rfl⟩
    have hD₁I : D₁ ∈ Icc (1.47 : ℝ) 1.60 := by rw [hD₁]; constructor <;> norm_num
    have hD₂I : D₂ ∈ Icc (1.47 : ℝ) 1.60 := by rw [hD₂]; constructor <;> norm_num
    have hzhi : ∀ C0 : ℝ, C0 ≤ 1 / 800 → rbZhi C0 = D₁ := fun C0 h ↦ by
      rw [hD₁]; unfold rbZhi; rw [ite_eq_left (by linarith)]
    have hzlo : ∀ C0 : ℝ, C0 ≤ 1 / 800 → rbZlo C0 = D₂ := fun C0 h ↦ by
      rw [hD₂]; unfold rbZlo; rw [ite_eq_left (by linarith)]
    have hD₁2 : D₁ ≤ rbD2 := by rw [hD₁]; unfold rbD2; norm_num
    have hD₂2 : D₂ ≤ rbD2 := by rw [hD₂]; unfold rbD2; norm_num
    have hc₁ : flatScheme.u0 ≤ D₁ ∧ D₁ ≤ flatScheme.Dhi := by
      rw [hu0, hDhi]; exact ⟨by linarith [hD₁I.1], hD₁I.2⟩
    have hc₂ : flatScheme.u0 ≤ D₂ ∧ D₂ ≤ flatScheme.Dhi := by
      rw [hu0, hDhi]; exact ⟨by linarith [hD₂I.1], hD₂I.2⟩
    refine ⟨D₁, hD₁I, D₂, hD₂I, ?_, ?_⟩
    · have h := hii_of_W_aux_member T k βnext run hrun hdress hlevel ⟨D₁, hc₁.1, hc₁.2⟩ (-1)
        (fun c₀ Θ₀ w d hbox hd hbig _ M hMD ↦ by
          have hMpos : 0 < M.D := M.D_pos
          obtain ⟨hΘ, -, hneg⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd
              (hbig hk1') M.R
            (D := M.D) ⟨hMpos, by rw [hMD]; exact hD₁2⟩ M.overTilt
          have hx := hneg (by rw [hMD, hzhi _ (hC0 _ c₀ Θ₀ w hbox)])
          exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
      simp only [neg_mul, one_mul, Left.neg_pos_iff] at h
      exact h.le
    · have h := hii_of_W_aux_member T k βnext run hrun hdress hlevel ⟨D₂, hc₂.1, hc₂.2⟩ 1
        (fun c₀ Θ₀ w d hbox hd hbig _ M hMD ↦ by
          have hMpos : 0 < M.D := M.D_pos
          obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd
              (hbig hk1') M.R
            (D := M.D) ⟨hMpos, by rw [hMD]; exact hD₂2⟩ M.overTilt
          have hx := hpos (by rw [hMD, hzlo _ (hC0 _ c₀ Θ₀ w hbox)])
          exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
      rw [one_mul] at h
      exact h.le
  · obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = (6596958937 : ℝ) / 2 ^ 32 := ⟨_, rfl⟩
    obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = (6528239461 : ℝ) / 2 ^ 32 := ⟨_, rfl⟩
    have hD₁I : D₁ ∈ Icc (1.47 : ℝ) 1.60 := by rw [hD₁]; constructor <;> norm_num
    have hD₂I : D₂ ∈ Icc (1.47 : ℝ) 1.60 := by rw [hD₂]; constructor <;> norm_num
    have hzhi : ∀ C0 : ℝ, C0 ≤ 1 / 800 → rsZhi C0 = D₁ := fun C0 h ↦ by
      rw [hD₁]; unfold rsZhi; rw [ite_eq_left h]
    have hzlo : ∀ C0 : ℝ, C0 ≤ 1 / 800 → rsZlo C0 = D₂ := fun C0 h ↦ by
      rw [hD₂]; unfold rsZlo; rw [ite_eq_left (by linarith)]
    have hD₁2 : D₁ ≤ rsD2 := by rw [hD₁]; unfold rsD2; norm_num
    have hD₂2 : D₂ ≤ rsD2 := by rw [hD₂]; unfold rsD2; norm_num
    have hc₁ : flatScheme.u0 ≤ D₁ ∧ D₁ ≤ flatScheme.Dhi := by
      rw [hu0, hDhi]; exact ⟨by linarith [hD₁I.1], hD₁I.2⟩
    have hc₂ : flatScheme.u0 ≤ D₂ ∧ D₂ ≤ flatScheme.Dhi := by
      rw [hu0, hDhi]; exact ⟨by linarith [hD₂I.1], hD₂I.2⟩
    refine ⟨D₁, hD₁I, D₂, hD₂I, ?_, ?_⟩
    · have h := hii_of_W_aux_member T k βnext run hrun hdress hlevel ⟨D₁, hc₁.1, hc₁.2⟩ (-1)
        (fun c₀ Θ₀ w d hbox hd _ hsmall M hMD ↦ by
          have hMpos : 0 < M.D := M.D_pos
          obtain ⟨hΘ, -, hneg, -⟩ :=
            realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd (hsmall hk2) M.R
            (D := M.D) ⟨hMpos, by rw [hMD]; exact hD₁2⟩ M.overTilt
          have hx := hneg (by rw [hMD, hzhi _ (hC0 _ c₀ Θ₀ w hbox)])
          exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
      simp only [neg_mul, one_mul, Left.neg_pos_iff] at h
      exact h.le
    · have h := hii_of_W_aux_member T k βnext run hrun hdress hlevel ⟨D₂, hc₂.1, hc₂.2⟩ 1
        (fun c₀ Θ₀ w d hbox hd _ hsmall M hMD ↦ by
          have hMpos : 0 < M.D := M.D_pos
          obtain ⟨hΘ, hpos, -, -⟩ :=
            realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd (hsmall hk2) M.R
            (D := M.D) ⟨hMpos, by rw [hMD]; exact hD₂2⟩ M.overTilt
          have hx := hpos (by rw [hMD, hzlo _ (hC0 _ c₀ Θ₀ w hbox)])
          exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
      rw [one_mul] at h
      exact h.le

end Tower
end BoussinesqBlowup
