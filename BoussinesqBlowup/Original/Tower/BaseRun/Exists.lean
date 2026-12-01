/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Num.PreCrossing
import BoussinesqBlowup.Original.StageStep.NextStage.ChainStep.ClosedHalf
import BoussinesqBlowup.Original.Tower.BaseRun.Drive
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Tower.BaseRun.Exists.ChildRecords

/-!
# Existence of the base run

Selecting the member of the family that lands gives a base tower in the state of stage one.
`base_select` finds a member of the family of base runs that lands with hump length in
`[1.47, 1.60]` and positive growth, from the crossing and the parking of the undressed over-tilt
trajectory (`base_select_aux_cross`, `base_select_aux_parking`). `base_state` puts the landed base
run in the state of stage `1` with `rho 1 ≥ 2.8e23`, and `base_exists` chooses the growth length
`L` so that the frequency of layer 1 is above every threshold. The pre-crossing prefix and the
stage records of the child are in `BoussinesqBlowup.Tower.BaseRun.Exists.ChildRecords`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- An undressed pre-crossing run from a box point crosses after slow time `1` at `C = ψ0 / tan ψ0`,
with positive coast slope, positive `Θ` and `V` before, and `Θ` at least its initial value. -/
private theorem base_select_aux_cross {ψ₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ 0 Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl ReducedSystem.Dressing.trivial) :
    1 < R.sv ∧ (R.x R.sv).C = ψ₀ / Real.tan ψ₀ ∧ 0 < (R.x R.sv).C ∧
      0 < ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv) ∧
      (∀ s ∈ Ioc 0 R.sv, 0 < (R.x s).Θ ∧ 0 < (R.x s).V) ∧
      Θ₀ ≤ (R.x R.sv).Θ := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  obtain ⟨h1, hC, -, -, -, hσ, hCpos, -⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη R
  have h21 := Num.preRun_isRunToCrossing ⟨hB, hΘ₀⟩ R
  have hpos := ReducedSystem.amplitudes_pos h21
  have hmono := (ReducedSystem.amplitudes_monotoneOn h21).1
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  refine ⟨h1, hC, hCpos, hσ, hpos, ?_⟩
  have hle := hmono (left_mem_Icc.2 R.sv_pos.le) (right_mem_Icc.2 R.sv_pos.le) R.sv_pos.le
  simp only [hΘ0] at hle
  exact hle

/-- Two undressed pre-crossing runs from the same box point cross at the same time and state. -/
private theorem base_select_aux_same {ψ₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ 0 Θ₀ w)
    (R₁ R₂ : ReducedSystem.DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl
      ReducedSystem.Dressing.trivial) :
    R₁.sv = R₂.sv ∧ R₁.x R₁.sv = R₂.x R₂.sv := by
  have hψ := hbox.1.ψ₀_pos
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have heq := stretch_bound_runeq_aux hψ heps hΛ R₁ R₂
  have hsv : R₁.sv = R₂.sv := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e : R₁.x R₁.sv = R₂.x R₁.sv := heq ⟨R₁.sv_pos.le, le_min le_rfl hlt.le⟩
      have := R₂.before R₁.sv ⟨R₁.sv_pos.le, hlt⟩
      rw [← e, R₁.crossing] at this
      exact lt_irrefl _ this
    · have e : R₁.x R₂.sv = R₂.x R₂.sv := heq ⟨R₂.sv_pos.le, le_min hgt.le le_rfl⟩
      have := R₁.before R₂.sv ⟨R₂.sv_pos.le, hgt⟩
      rw [e, R₂.crossing] at this
      exact lt_irrefl _ this
  refine ⟨hsv, ?_⟩
  have := heq ⟨R₁.sv_pos.le, le_min le_rfl (le_of_eq hsv)⟩
  rw [this, hsv]

/-- The over-tilt trajectory after the crossing is unique, and has positive `V` and `Θ` before the
first root. -/
private theorem base_select_aux_shoot {ψ₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ 0 Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl
      ReducedSystem.Dressing.trivial) {D : ℝ}
    (hD : 0 < D) {y : ℝ → St}
    (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv)) D R.sv
      ReducedSystem.Dressing.trivial (R.x R.sv) y) :
    (∀ y' : ℝ → St, ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv)) D R.sv
        ReducedSystem.Dressing.trivial (R.x R.sv) y' → EqOn y y' (Icc R.sv (R.sv + D))) ∧
    (∀ Dstar : ℝ, ReducedSystem.IsFlatFirstRoot ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv)) R.sv
        ReducedSystem.Dressing.trivial
        (R.x R.sv) Dstar → D < Dstar → 0 < (y (R.sv + D)).V ∧ 0 < (y (R.sv + D)).Θ) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ' : ψ₀ ≤ 1 / 2 := by linarith [hB.ψ₀_le]
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  obtain ⟨-, hxC, hxΘ, _, hxΦ1, hσ, -, -⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη R
  set σ := ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv)
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψpi
  have hCv0 : 0 < ψ₀ / Real.tan ψ₀ := div_pos hψ htan
  have hτ : ψ₀ / Real.tan ψ₀ * (Real.tan ψ₀ / ψ₀) = 1 := by field_simp
  have hxΦ : 0 ≤ (R.x R.sv).Φ := by linarith
  refine ⟨fun y' hy' ↦
      (ReducedSystem.flat_parking_exists_uniqT_aux hψ hψ' hCv0 hσ.le hD hxC hxΦ).2 y y' hy hy',
    fun Dstar hfr hDlt ↦ ?_⟩
  obtain ⟨⟨ϑ, hϑ⟩, -, hpolar⟩ :=
    ReducedSystem.flat_parking_exists_angle_aux hψ hψ' hCv0 hσ.le hD hxC hxΦ hxΘ hy
  have hpol := hpolar ϑ hϑ
  have hstrict := ReducedSystem.flat_parking_exists_strict_aux hψ hψ' hCv0 hτ hσ hD hxC hxΦ hy hϑ
  have hg : 0 < ϑ (R.sv + D) := hfr.2.2 D hD hDlt (ϑ (R.sv + D)) ⟨y, ϑ, hy, hϑ, rfl⟩
  have hsvI : R.sv ∈ Icc R.sv (R.sv + D) := left_mem_Icc.mpr (by linarith)
  have heI : R.sv + D ∈ Icc R.sv (R.sv + D) := right_mem_Icc.mpr (by linarith)
  have hϑsv : ϑ R.sv = Real.arctan ((R.x R.sv).V / (R.x R.sv).Θ) := by rw [hϑ.1, hy.1]
  have hlt : ϑ (R.sv + D) < π / 2 := by
    have h2 : ϑ (R.sv + D) < ϑ R.sv := hstrict hsvI heI (by linarith)
    rw [hϑsv] at h2
    exact h2.trans (Real.arctan_lt_pi_div_two _)
  obtain ⟨hΘ, hV, hρ⟩ := hpol (R.sv + D) heI
  refine ⟨?_, ?_⟩
  · rw [hV]; exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hg (by linarith [Real.pi_pos]))
  · rw [hΘ]; exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)

/-- Under the undressed windows the over-tilt trajectory has a first root `D⋆ ∈ [1.47, 1.60]` where
it parks with `Φ ∈ [2.12, 2.42]`, `C ∈ [3.94, 4.06]`, the angle in `[0.175, 0.311] ψ0` and total
slow time at most `3.8`. -/
private theorem base_select_aux_parking (hW : FlatWindowsUndressed) {ψ₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ 0 Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl ReducedSystem.Dressing.trivial) :
    ∃ Dstar : ℝ, Dstar ∈ Icc (1.47 : ℝ) 1.60 ∧
      ReducedSystem.IsFlatFirstRoot ψ₀
        (ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv)) R.sv
        ReducedSystem.Dressing.trivial
        (R.x R.sv) Dstar ∧
      ∃ y : ℝ → St, ReducedSystem.IsFlatOverTiltTrajectory ψ₀
        (ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv))
          Dstar R.sv
          ReducedSystem.Dressing.trivial (R.x R.sv) y ∧
        (y (R.sv + Dstar)).V = 0 ∧ 0 < (y (R.sv + Dstar)).Θ ∧ (R.x R.sv).Θ ≤ (y (R.sv + Dstar)).Θ ∧
        (∀ s ∈ Ioo R.sv (R.sv + Dstar), 0 < (y s).V) ∧
        (y (R.sv + Dstar)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + Dstar)).C ∈ Icc (3.94 : ℝ) 4.06 ∧
        Real.arctan (ψ₀ / (y (R.sv + Dstar)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
        R.sv + Dstar ≤ 3.8 := by
  have hbox' := hbox
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ' : ψ₀ ≤ 1 / 2 := by linarith [hB.ψ₀_le]
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  obtain ⟨-, hxC, hxΘ, hxV, hxΦ1, hσ, hCpos, -⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη R
  set σ := ReducedSystem.dressedCoastSigma ψ₀ ReducedSystem.Dressing.trivial R.sv (R.x R.sv)
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hψpi
  have hCv0 : 0 < ψ₀ / Real.tan ψ₀ := div_pos hψ htan
  have hxΦ : 0 ≤ (R.x R.sv).Φ := by linarith
  obtain ⟨Dstar, hfr, y, hy, hV0, hΘend, hmono, hVpos⟩ :=
    ReducedSystem.flat_parking_exists ψ₀ hψ hψ' ⟨R.sv, R.x R.sv, σ, R.sv_pos,
      hxΘ, hxV, hCpos, hxΦ, hσ⟩ hxC
  have hDs0 : 0 < Dstar := hfr.1
  have hsvI : R.sv ∈ Icc R.sv (R.sv + Dstar) := left_mem_Icc.mpr (by linarith)
  have heI : R.sv + Dstar ∈ Icc R.sv (R.sv + Dstar) := right_mem_Icc.mpr (by linarith)
  have hΘmono : (R.x R.sv).Θ ≤ (y (R.sv + Dstar)).Θ := by
    have h := hmono hsvI heI (by linarith)
    have h0 : y R.sv = R.x R.sv := hy.1
    simp only [h0] at h
    exact h
  obtain ⟨hCΦ, -, -, -, -⟩ :=
    ReducedSystem.flat_parking_exists_traj_aux hψ hψ' hCv0 hσ.le hxC hxΦ hy
  obtain ⟨hCend, hΦend⟩ := hCΦ (R.sv + Dstar) heI
  have hCend' : 0 < (y (R.sv + Dstar)).C := lt_of_lt_of_le hCv0 hCend
  have hΦend' : 1 ≤ (y (R.sv + Dstar)).Φ := hxΦ1.trans hΦend
  obtain ⟨h, hh⟩ := ReducedSystem.holdTrajectory_exists ψ₀ hψ hψ'
      ReducedSystem.Dressing.trivial hd heps hΛ hη
      (R.sv + Dstar) (y (R.sv + Dstar))
    hCend' hΦend'
  have hland : ReducedSystem.FlatManoeuvre.IsLanding
      (⟨R, Dstar, hDs0, y, hy, h, hh⟩ : ReducedSystem.FlatManoeuvre ψ₀ 0 Θ₀ w
        ReducedSystem.Dressing.trivial) := hfr
  have hW7 := hW.W7 ψ₀ Θ₀ w hbox' _ hland
  have hW4 := hW.W4 ψ₀ Θ₀ w hbox' _ hland
  have hW1 := hW.W1 ψ₀ Θ₀ w hbox' _ hland
  have hW3 := hW.W3_hull ψ₀ Θ₀ w hbox' _ hland
  have hW2 := hW.W2 ψ₀ Θ₀ w hbox' _ hland
  exact ⟨Dstar, hW7, hfr, y, hy, hV0, hΘend, hΘmono, hVpos, hW1, hW3, hW2, hW4⟩

/-- The base stage starts at a box point: the base tilt is in `(0, 1/100]` and `(cosh L, tanh L)` is
a box point. -/
theorem base_select_aux_box (L : ℝ) (hL : 2 ≤ L) :
    0 < (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 1 / 100 ∧
      IsBoxPoint (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) 0 (Real.cosh L) (Real.tanh L) ∧
      Real.exp (L - 1) ≤ Real.cosh L ∧ 0 < Real.tanh L ∧ Real.tanh L * Real.cosh L =
        Real.sinh L := by
  have hpos : 0 < (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) := by positivity
  have hle := base_drive_aux_psi0_small
  have hcosh : 0 < Real.cosh L := Real.cosh_pos L
  have hsinh : 0 < Real.sinh L := Real.sinh_pos_iff.2 (by linarith)
  have htanh : Real.tanh L = Real.sinh L / Real.cosh L := Real.tanh_eq_sinh_div_cosh L
  have ht0 : 0 < Real.tanh L := by rw [htanh]; exact div_pos hsinh hcosh
  have ht1 : Real.tanh L ≤ 1 := by
    rw [htanh, div_le_one hcosh]; exact (Real.sinh_lt_cosh L).le
  refine ⟨hpos, hle, ⟨⟨hpos, hle, ⟨le_rfl, zero_le_one⟩, ⟨ht0.le, ht1.trans (by norm_num)⟩⟩, hcosh⟩,
      ?_, ht0, ?_⟩
  · rw [Real.cosh_eq, Real.exp_sub]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : 0 < Real.exp (-L) := Real.exp_pos _
    rw [div_le_div_iff₀ (Real.exp_pos 1) two_pos]
    nlinarith [Real.exp_pos L]
  · rw [htanh, div_mul_cancel₀ _ hcosh.ne']

/-- The tilt of the base layer is the stirrer angle while `|ψ| < π`. -/
theorem base_select_aux_tau {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (t' : ℝ)
    (hψ : |S.ψ t'| < Real.pi) :
    S.tauTilt 0 t' = S.ψ t' := by
  unfold TowerData.tauTilt TowerData.zc
  have h0 : S.xiN 0 t' 0 = -Real.sin (S.ψ t') := by simp [TowerData.xiN, frameE2, e]
  have h1 : S.xiN 0 t' 1 = Real.cos (S.ψ t') := by simp [TowerData.xiN, frameE2, e]
  rw [h0, h1]
  have : (⟨-Real.sin (S.ψ t'), Real.cos (S.ψ t')⟩ : ℂ) * (starRingEnd ℂ) Complex.I =
      Complex.cos (S.ψ t') + Complex.sin (S.ψ t') * Complex.I := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [this]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [neg_abs_le (S.ψ t')],
      (le_abs_self _).trans hψ.le⟩

/-- The scalars and the dictionary of the base stage: tilt, rates, `V` in terms of `whatD`, the
clock in terms of `Om0`, and the slow clock and its inverse. -/
private theorem base_select_aux_scalars {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ) (hκ' : κ ≤ 1e5)
    (L : ℝ) (hL : 2 ≤ L)
    (S : TowerData κ Pr) (hb : S.base = baseParamsOf κ hκ hκ' L (by linarith)) (hB : S.BaseOK) :
    S.psi0 1 = (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ∧ Real.sqrt (κ * S.base.A0) =
      Real.sqrt 1e5 ∧
      S.manStart 1 = L / Real.sqrt 1e5 ∧ Real.sqrt (κ * S.base.A0) * S.manStart 1 = L ∧
      S.growth 1 (S.manStart 1) = Real.cosh L ∧ S.whatD 1 (S.manStart 1) = Real.sinh L ∧
      (S.varpiS 0 = (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) *
        Real.sqrt 1e5 ∧ 0 < S.varpiS 0) ∧
      (∀ u, S.Agrad 0 u = S.base.A0) ∧ S.Om0 (S.manStart 1) = 0 ∧
      (∀ u, S.xiN 0 u = frameE2 (S.ψ u) ∧ ‖S.xiN 0 u‖ = 1) ∧ S.t 0 = 0 ∧ 0 < S.manStart 1 ∧
      (∀ s, (S.zOf 0 s).C = S.childC 0 (S.ofSlow 0 s)) ∧
      (∀ s, (S.zOf 0 s).Φ = S.Om0 (S.ofSlow 0 s) / Real.sqrt 1e5) ∧
      (∀ s, (S.zOf 0 s).Θ = S.growth 1 (S.ofSlow 0 s)) ∧
      (∀ s, (S.zOf 0 s).V = S.psi0 1 * S.levelScale 0 * S.whatD 1 (S.ofSlow 0 s)) ∧
      (∀ t', S.clock 0 t' = S.Om0 t' / Real.sqrt 1e5) ∧
      (∀ s, S.slow 0 (S.ofSlow 0 s) = s) ∧ (∀ t', S.ofSlow 0 (S.slow 0 t') = t') ∧
      S.ofSlow 0 0 = S.manStart 1 := by
  have hκA : κ * S.base.A0 = 1e5 := hB.normalisation
  obtain ⟨hψ, hϖ, -, -, hms, -⟩ := base_drive_aux_scalars S hB
  have hL1 : S.base.firstFreeLength = L := by rw [hb]; rfl
  rw [hL1] at hms
  have hσ : Real.sqrt (κ * S.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have h5 : 0 < Real.sqrt (1e5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hσms : Real.sqrt (κ * S.base.A0) * S.manStart 1 = L := by grind
  have hmspos : 0 < S.manStart 1 := by rw [hms]; positivity
  have hmsI : S.manStart 1 ∈ Icc 0 (S.manStart 1) := ⟨hmspos.le, le_rfl⟩
  obtain ⟨hG, hWd⟩ := hB.free_growth (S.manStart 1) hmsI
  rw [hσms] at hG hWd
  have hψpos : 0 < (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) := by positivity
  have hϖpos : 0 < S.varpiS 0 := by rw [hϖ]; exact mul_pos hψpos h5
  have hAg : ∀ u, S.Agrad 0 u = S.base.A0 := chain_drive_man_budget_aux_Agrad0 S
  have hψwin : ∀ t ∈ Icc (0 : ℝ) (S.manStart 1), S.ψ t = 0 := by
    intro t ht
    refine hB.free_window t ⟨ht.1, ?_⟩
    rw [hL1, hσ, ← hms]; exact ht.2
  have hOm0 : S.Om0 (S.manStart 1) = 0 := by
    unfold TowerData.Om0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) (S.manStart 1) := by rw [uIcc_of_le hmspos.le] at hτ; exact hτ
      change Real.sin (S.ψ τ) = 0
      rw [hψwin τ hτ', Real.sin_zero])]
    simp
  have hx : ∀ u, S.xiN 0 u = frameE2 (S.ψ u) := fun u ↦ by simp [TowerData.xiN]
  have hΩ : ∀ u, S.Omega 0 u = S.Om0 u := fun u ↦ by simp [TowerData.Omega]
  have hofs : ∀ s, S.slow 0 (S.ofSlow 0 s) = s := fun s ↦ by
    unfold TowerData.slow TowerData.ofSlow
    have : S.psi0 1 * Real.sqrt (κ * S.Agrad 0 (S.manStart 1)) = S.varpiS 0 := rfl
    rw [this, show S.manStart 1 + s / S.varpiS 0 - S.manStart 1 = s / S.varpiS 0 by ring,
        mul_div_cancel₀ _ hϖpos.ne']
  have hsof : ∀ t', S.ofSlow 0 (S.slow 0 t') = t' := fun t' ↦ by
    unfold TowerData.slow TowerData.ofSlow
    have : S.psi0 1 * Real.sqrt (κ * S.Agrad 0 (S.manStart 1)) = S.varpiS 0 := rfl
    rw [this]; field_simp [hϖpos.ne']; ring
  refine ⟨hψ, hσ, hms, hσms, hG, hWd, ⟨hϖ, hϖpos⟩, hAg, hOm0, fun u ↦
      ⟨hx u,
        by rw [hx];
            exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _⟩,
    hB.t_zero, hmspos, fun s ↦ rfl, fun s ↦ ?_, fun s ↦ rfl, fun s ↦ rfl, fun t' ↦
      ?_, hofs, hsof, ?_⟩
  · change S.zOf 0 s 1 = _
    simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero, hΩ,
        hOm0, hAg, hσ, sub_zero]
  · unfold TowerData.clock TowerData.sigmaS2
    rw [hΩ, hAg, hσ]
  · unfold TowerData.ofSlow; rw [zero_div, add_zero]

/-- The reading of a landed member of the base family: its reduced state is the undressed over-tilt
trajectory, the stirrer ends at `arctan (ψ0 / C)`, and `khat = 1`, `levelScale = 1`. -/
private theorem base_select_aux_member {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ) (hκ' : κ ≤ 1e5)
    (L : ℝ) (hL : 2 ≤ L)
    (S : TowerData κ Pr) (c : ControlMember flatScheme)
    (hb : S.base = baseParamsOf κ hκ hκ' L (by linarith)) (hB : S.BaseOK)
    (hr : S.IsStageRun flatScheme S 0 c (1 / 80))
    (hdrive : ∀ s ∈ Icc 0 (S.t 1), BaseDrive S S s)
    (hsol : ReducedSystem.SolvesDressedRs (S.psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
      S.ψ (S.ofSlow 0 s) / S.psi0 1) (S.zOf 0) 0
      (S.slow 0 (S.t 1)))
    (hz0 : S.zOf 0 0 = rsInit (S.psi0 1) 0 (S.growth 1 (S.manStart 1))
      (Real.tanh (Real.sqrt (κ * S.base.A0) * S.manStart 1) * S.growth 1 (S.manStart 1))) :
    ∃ R : ReducedSystem.DressedPreCrossingRun (0.45 / Real.sqrt 2 *
      (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) 0 (Real.cosh L) (Real.tanh L) flatControl
        ReducedSystem.Dressing.trivial,
      R.x = S.zOf 0 ∧
      ReducedSystem.IsFlatOverTiltTrajectory (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))
        (ReducedSystem.dressedCoastSigma (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))
          ReducedSystem.Dressing.trivial R.sv (R.x R.sv)) c.D R.sv
        ReducedSystem.Dressing.trivial (R.x R.sv) (S.zOf 0) ∧
      R.sv + c.D = S.slow 0 (S.t 1) ∧ S.ofSlow 0 (R.sv + c.D) = S.t 1 ∧ S.manStart 1 < S.t 1 ∧
      S.ψ (S.t 1) = Real.arctan ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) /
        (S.zOf 0 (R.sv + c.D)).C) ∧
      (∀ u ∈ Icc 0 (S.t 1), S.khat 0 u = 1) ∧ S.levelScale 0 = 1 ∧
      (∀ s ∈ Icc R.sv (R.sv + c.D), 0 < (S.zOf 0 s).C) := by
  obtain ⟨hψ, _, _, hσms, hG, hWd, ⟨_, hϖpos⟩, _, _, hx, ht0, hmspos, hzC, _, _, hzV,
      _, hofs, hsof, hof00⟩ :=
    base_select_aux_scalars hκ hκ' L hL S hb hB
  obtain ⟨hψpos, hψ100, _, -, _, htc⟩ := base_select_aux_box L hL
  have hψpos' : 0 < S.psi0 1 := by rw [hψ]; exact hψpos
  have hψ100' : S.psi0 1 ≤ 1 / 100 := by rw [hψ]; exact hψ100
  have hψhalf : S.psi0 1 ≤ 1 / 2 := hψ100'.trans (by norm_num)
  have hD : 0 < c.D := c.pos
  obtain ⟨h01, h1t⟩ := hr.tD_gt
  rw [ht0] at h01
  have hpr : IsPartialRun S S 0 c (1 / 80) (S.t 1) :=
    isPartialRun_of_isStageRun S S 0 c (1 / 80) hr (by rw [ht0]) _ ⟨by rw [ht0]; linarith, le_rfl⟩
  have hΘ₀ : 0 < S.growth 1 (S.manStart 1) := by rw [hG]; exact Real.cosh_pos L
  have hSD : ∀ s ∈ Icc 0 (S.t 1), StageDrive S S 0 s :=
    fun s hs ↦ ((hdrive s hs).1 s ⟨hs.1, le_rfl⟩).1
  have hsvc0 := base_stepFacts_aux_svCoast S S (S.t 1) ht0 hSD hmspos hϖpos hψpos' hψ100'
  have hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (S.psi0 1) (flatControl s) (S.childC 0 (S.ofSlow 0 s)) < 1) →
      overTilt (S.psi0 1) (flatControl sv) (S.childC 0 (S.ofSlow 0 sv)) = 1 →
      S.ofSlow 0 sv ≤ S.t 1 → 1 ≤ sv :=
    fun sv h1 h2 h3 h4 ↦ hsvc0 sv ⟨h1, h2, h3⟩ h4
  have hofmono : ∀ a b', a ≤ b' → S.ofSlow 0 a ≤ S.ofSlow 0 b' := fun a b' hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖpos.le]
  have hof0 : ∀ s, 0 ≤ s → S.manStart 1 ≤ S.ofSlow 0 s := fun s hs ↦ by grind
  obtain ⟨ψref, -, -, hexc⟩ := hr.manoeuvre
  obtain ⟨sv', σv', hsv'pos, hbefore', hcross', -, -, hSD'⟩ := hexc
  obtain ⟨sv, σv, hsvpos, -, -, -, hsolF, hbef, hX⟩ :=
    base_prefix_is_preCrossing S S c (1 / 80) (S.t 1) hpr hB hϖpos hψpos' hΘ₀ hsvc hψhalf (S.t 1)
      ⟨h1t.le, le_rfl⟩ hsol
  have hle1 : sv ≤ sv' := by
    by_contra hcon
    push Not at hcon
    have hmem : sv' ∈ Ico 0 (min (S.slow 0 (S.t 1)) sv) := ⟨hsv'pos.le, lt_min (by linarith) hcon⟩
    have := hbef sv' hmem
    rw [hzC] at this
    linarith [hcross']
  have hsvU : sv ≤ S.slow 0 (S.t 1) := by linarith
  obtain ⟨hbefore, hcross, -, hsv1, hσv, -, hctrlOT, hsolOT⟩ := hX hsvU
  have hsvEq : sv' = sv := by grind
  subst hsvEq
  have hsvD : sv' + c.D = S.slow 0 (S.t 1) := hSD'.symm
  have hoft1 : S.ofSlow 0 (sv' + c.D) = S.t 1 := by rw [hsvD, hsof]
  have hmin : min (S.slow 0 (S.t 1)) (sv' + c.D) = sv' + c.D := min_eq_right hsvD.le
  have hmeq : min (S.slow 0 (S.t 1)) sv' = sv' := min_eq_right hsvU
  rw [hmin] at hsolOT hctrlOT
  rw [hmeq] at hsolF hbef
  have htan : 0 < Real.tan (S.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos' (by linarith [Real.pi_gt_three])
  have hCpos : ∀ s ∈ Icc sv' (sv' + c.D), 0 < (S.zOf 0 s).C := by
    intro s hs
    rw [hzC]
    have hu0 : 0 ≤ S.ofSlow 0 s := (hmspos.le.trans (hof0 s (by linarith [hs.1])))
    have hu1 : S.ofSlow 0 s ≤ S.t 1 := by rw [← hoft1]; exact hofmono _ _ hs.2
    have hfl := (hSD _ ⟨hu0, hu1⟩).2.2.1 (hof0 s (by linarith [hs.1]))
      ⟨sv', ⟨hsvpos.le, by rw [hofs]; exact hs.1⟩, hcross⟩
    exact lt_of_lt_of_le (div_pos hψpos' htan) hfl
  have hsinh : 0 < Real.sinh L := Real.sinh_pos_iff.2 (by linarith)
  have hlam : S.levelScale 0 = 1 := by
    have h3 : (S.zOf 0 0).V = (rsInit (S.psi0 1) 0 (S.growth 1 (S.manStart 1))
      (Real.tanh (Real.sqrt (κ * S.base.A0) * S.manStart 1) *
        S.growth 1 (S.manStart 1))).V := by rw [hz0]
    rw [hzV, hof00, hWd, hσms, hG, htc] at h3
    have h3' : S.psi0 1 * S.levelScale 0 * Real.sinh L = S.psi0 1 * Real.sinh L := by cas
    have h4 : (S.levelScale 0 - 1) * (S.psi0 1 * Real.sinh L) = 0 := by linear_combination h3'
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · exact absurd h (mul_pos hψpos' hsinh).ne'
  have hkhat : ∀ u ∈ Icc 0 (S.t 1), S.khat 0 u = 1 := by
    intro u hu
    have hl := base_drive_level S S c (1 / 80) (S.t 1) hpr hB u ⟨by rw [ht0]; exact hu.1, hu.2⟩
    unfold TowerData.khat
    rw [(hx u).2, inv_one, one_smul, hl]
  have hDu0 : (0.2 : ℝ) ≤ c.D := by have := c.lo; rwa [flatScheme.u0_eq] at this
  have hu05 : ReducedSystem.u0 = 1 / 5 := rfl
  have hβ1 : ∀ C σ : ℝ, ReducedSystem.flatBeta (S.psi0 1) σ c.D c.D C = 1 := by
    intro C σ
    have hD5 : (1 : ℝ) ≤ c.D / (1 / 5) := by rw [le_div_iff₀ (by norm_num)]; linarith
    unfold ReducedSystem.flatBeta ReducedSystem.flatHump
    rw [hu05, ReducedSystem.flatStep_of_one_le _ hD5, show (c.D - c.D + 1 / 5) / (1 / 5) =
        (1 : ℝ) by norm_num,
      ReducedSystem.flatStep_of_one_le 1 le_rfl]
    ring
  have hψt1 : S.ψ (S.t 1) =
      Real.arctan ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) /
        (S.zOf 0 (sv' + c.D)).C) := by
    have h := hctrlOT (sv' + c.D) ⟨by linarith, le_rfl⟩
    rw [hoft1, show sv' + c.D - sv' = c.D by ring] at h
    unfold ReducedSystem.flatOverTiltControl at h
    rw [hβ1, mul_one, div_left_inj₀ hψpos'.ne'] at h
    rw [h, hψ]
  refine ⟨⟨S.zOf 0, sv', Real.cosh_pos L, hsvpos, ?_, ?_, ?_, ?_⟩, rfl, ?_, hsvD, hoft1, h1t,
      hψt1, hkhat, hlam, hCpos⟩
  · rw [← hψ]; exact hsolF
  · rw [hz0, hψ, hσms, hG]
  · rw [← hψ]; exact hbef
  · rw [← hψ]; exact hcross
  · change ReducedSystem.IsFlatOverTiltTrajectory _
        (ReducedSystem.dressedCoastSigma _ ReducedSystem.Dressing.trivial sv' (S.zOf 0 sv')) c.D sv'
      ReducedSystem.Dressing.trivial (S.zOf 0 sv') (S.zOf 0)
    rw [← hψ, ← hσv]
    refine ⟨rfl, hsolOT.1, fun s hs ↦ ?_⟩
    have h := hsolOT.2 s hs
    rw [ReducedSystem.flat_bridge _ _ _ _ _ _ _ hψpos' (hCpos s ⟨hs.1.le, hs.2.le⟩)] at h
    exact h

/-- Selection on the base stage: the family of base runs has a member that lands with hump length in
`[1.47, 1.60]`, positive growth, `log N 1 ≥ 80 (L - 1)` and a vertical wave vector at `t 1`. -/
theorem base_select (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (Pr : Profiles) (hW : FlatWindowsUndressed)
    (L : ℝ) (hL : 2 ≤ L)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hfam : (∀ c, (run c).base = baseParamsOf κ hκ hκ' L (by linarith) ∧ (run c).BaseOK ∧
      ((run c).P 1).β = 1 / 80 ∧
        (run c).IsStageRun flatScheme (run c) 0 c (1 / 80)) ∧
      (∀ c, ∀ s ∈ Icc 0 ((run c).t 1), BaseDrive (run c) (run c) s) ∧
      (∀ c, ReducedSystem.SolvesDressedRs ((run c).psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
        (run c).ψ ((run c).ofSlow 0 s) / (run c).psi0 1)
          ((run c).zOf 0) 0 ((run c).slow 0 ((run c).t 1)) ∧
        (run c).zOf 0 0 = rsInit ((run c).psi0 1) 0 ((run c).growth 1 ((run c).manStart 1))
          (Real.tanh (Real.sqrt (κ * (run c).base.A0) * (run c).manStart 1) *
            (run c).growth 1 ((run c).manStart 1))) ∧
      ContinuousOn (TowerData.landingFn flatScheme 0 run) (Icc flatScheme.u0 flatScheme.Dhi)) :
    ∃ cstar : ControlMember flatScheme, cstar.D ∈ Icc (1.47 : ℝ) 1.60 ∧
      TowerData.landingFn flatScheme 0 run cstar.D = 0 ∧
      (∀ D, flatScheme.u0 ≤ D → D < cstar.D → 0 < TowerData.landingFn flatScheme 0 run D) ∧
      (run cstar).whatD 1 ((run cstar).t 1) = 0 ∧
      (∀ u ∈ Ico ((run cstar).manStart 1) ((run cstar).t 1), 0 < (run cstar).whatD 1 u) ∧
      (run cstar).clock 0 ((run cstar).t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      (run cstar).delta 0 ((run cstar).t 1) ∈
        Icc (0.175 * (run cstar).psi0 1) (0.311 * (run cstar).psi0 1) ∧
      (run cstar).psi0 1 * ‖(run cstar).xiN 1 ((run cstar).t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      (run cstar).slow 0 ((run cstar).t 1) ≤ 3.8 ∧
      (run cstar).t 1 - (run cstar).manStart 1 ≤
        3.8 / ((run cstar).psi0 1 * Real.sqrt (κ * (run cstar).base.A0)) ∧
      0 < (run cstar).growth 1 ((run cstar).t 1) ∧ 80 * (L - 1) ≤ Real.log ((run cstar).N 1) ∧
      ((run cstar).xiN 1 ((run cstar).t 1) = ((run cstar).xiN 1 ((run cstar).t 1) 1) • e 1 ∧
        0 < (run cstar).xiN 1 ((run cstar).t 1) 1) := by
  obtain ⟨hψpos, hψ100, hbox, hexpL, _, _⟩ := base_select_aux_box L hL
  obtain ⟨hfam1, hdrive, hred, _⟩ := hfam
  have hu0 : flatScheme.u0 = 0.2 := flatScheme.u0_eq
  have hDhi : flatScheme.Dhi = 1.60 := flatScheme.Dhi_eq
  have hsc := fun c ↦ base_select_aux_scalars hκ hκ' L hL (run c) (hfam1 c).1 (hfam1 c).2.1
  have hM := fun c ↦ base_select_aux_member hκ hκ' L hL (run c) c (hfam1 c).1 (hfam1 c).2.1
      (hfam1 c).2.2.2
    (hdrive c) (hred c).1 (hred c).2
  choose R hRx hOT hsvD hoft1 hmt hψt1 hkhat hlam _ using hM
  set c₁ : ControlMember flatScheme := ⟨1.47, by rw [hu0]; norm_num, by rw [hDhi]; norm_num⟩
  obtain ⟨Dstar, hD, hroot, y, hy, hV0, _, hΘmono, hVpos, hΦw, hCw, hδw, hS4⟩ :=
    base_select_aux_parking hW hbox (R c₁)
  have hsame : ∀ c, (R c).sv = (R c₁).sv ∧ (R c).x (R c).sv = (R c₁).x (R c₁).sv :=
    fun c ↦ base_select_aux_same hbox (R c) (R c₁)
  have hOT' : ∀ c, ReducedSystem.IsFlatOverTiltTrajectory
      (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))
      (ReducedSystem.dressedCoastSigma (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))
        ReducedSystem.Dressing.trivial
        (R c₁).sv ((R c₁).x (R c₁).sv)) c.D (R c₁).sv
      ReducedSystem.Dressing.trivial ((R c₁).x (R c₁).sv) ((run c).zOf 0) := by
    intro c
    have h := hOT c
    rwa [(hsame c).2, (hsame c).1] at h
  have hland : ∀ c, TowerData.landingFn flatScheme 0 run c.D = (run c).whatD 1 ((run c).t 1) := by
    intro c
    unfold TowerData.landingFn
    rw [dite_eq_left ⟨c.lo, c.le⟩]
  have hVslot : ∀ c s, ((run c).zOf 0 s).V =
      (run c).psi0 1 * (run c).whatD 1 ((run c).ofSlow 0 s) := by
    intro c s
    rw [(hsc c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlam c, mul_one]
  have hψc : ∀ c, (run c).psi0 1 = (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) :=
    fun c ↦ (hsc c).1
  have hψcpos : ∀ c, 0 < (run c).psi0 1 := fun c ↦ by rw [hψc c]; exact hψpos
  set cstar : ControlMember flatScheme :=
    ⟨Dstar, by rw [hu0]; linarith [hD.1], by rw [hDhi]; exact hD.2⟩
  have hcD : cstar.D = Dstar := rfl
  set T := run cstar
  have hsvT : (R cstar).sv = (R c₁).sv := (hsame cstar).1
  obtain ⟨huniq, -⟩ := base_select_aux_shoot hbox (R c₁) (D := Dstar) (by linarith [hD.1]) hy
  have hEq : EqOn y (T.zOf 0) (Icc (R c₁).sv ((R c₁).sv + Dstar)) := huniq _ (hOT' cstar)
  have hend : T.zOf 0 ((R c₁).sv + Dstar) = y ((R c₁).sv + Dstar) :=
    (hEq ⟨by linarith [hD.1], le_rfl⟩).symm
  have hsvD' : (R c₁).sv + Dstar = T.slow 0 (T.t 1) := by rw [← hsvT]; exact hsvD cstar
  have hoft1' : T.ofSlow 0 ((R c₁).sv + Dstar) = T.t 1 := by rw [← hsvT]; exact hoft1 cstar
  obtain ⟨hψT, hσT, _, _, _, hWdT, ⟨_, hϖTpos⟩, hAgT, _, hxT, _, hmsTpos, hzCT, hzΦT,
      hzΘT, hzVT, hclockT,
    _, hsofT, hof00T⟩ := hsc cstar
  have hzero : T.whatD 1 (T.t 1) = 0 := by
    have h := hVslot cstar ((R c₁).sv + Dstar)
    rw [hend, hV0, hoft1'] at h
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 (hψcpos cstar).ne'
    · exact h1
  have hfirst : ∀ D, flatScheme.u0 ≤ D → D < cstar.D →
      0 < TowerData.landingFn flatScheme 0 run D := by
    intro D hD1 hDlt
    have hD2 : D ≤ flatScheme.Dhi := by rw [hDhi]; rw [hcD] at hDlt; linarith [hD.2]
    have hDpos : 0 < D := by rw [hu0] at hD1; linarith
    unfold TowerData.landingFn
    rw [dite_eq_left ⟨hD1, hD2⟩]
    generalize hc : (⟨D, hD1, hD2⟩ : ControlMember flatScheme) = c
    have hcD' : c.D = D := by rw [← hc]
    obtain ⟨-, hbelow⟩ := base_select_aux_shoot hbox (R c₁) (D := c.D) c.pos (hOT' c)
    have hV := (hbelow Dstar hroot (by rw [hcD']; rw [hcD] at hDlt; exact hDlt)).1
    rw [hVslot c, ← (hsame c).1, hoft1 c] at hV
    exact pos_of_mul_pos_right hV (hψcpos c).le
  have ht1I : T.t 1 ∈ Icc 0 (T.t 1) := ⟨by linarith [hmsTpos, hmt cstar], le_rfl⟩
  have hkh1 : T.khat 0 (T.t 1) = 1 := hkhat cstar _ ht1I
  have hCend : (T.zOf 0 ((R c₁).sv + Dstar)).C = T.childC 0 (T.t 1) := by rw [hzCT, hoft1']
  have hCt1 : T.childC 0 (T.t 1) = (y ((R c₁).sv + Dstar)).C := by rw [← hCend, hend]
  have hCt1pos : 0 < T.childC 0 (T.t 1) := by rw [hCt1]; linarith [hCw.1]
  have hδ : T.delta 0 (T.t 1) =
      Real.arctan ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) /
        (y ((R c₁).sv + Dstar)).C) := by
    rw [theoremH_landing_in_W_aux_delta T 0 (T.t 1) (hψcpos cstar)
        (by rw [hkh1]; exact one_pos) hCt1pos, hψT, hCt1]
  have hψt1' : T.ψ (T.t 1) =
      Real.arctan ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) /
        (y ((R c₁).sv + Dstar)).C) := by
    rw [hψt1 cstar, hsvT, hend]
  obtain ⟨-, -, -, -, hΘVpre, hΘsv⟩ := base_select_aux_cross hbox (R cstar)
  have hGend : T.growth 1 (T.t 1) = (y ((R c₁).sv + Dstar)).Θ := by rw [← hoft1', ← hzΘT, hend]
  have hGge : Real.exp (L - 1) ≤ T.growth 1 (T.t 1) := by
    rw [hGend]
    have h1 : (R cstar).x (R cstar).sv = (R c₁).x (R c₁).sv := (hsame cstar).2
    calc Real.exp (L - 1) ≤ Real.cosh L := hexpL
      _ ≤ ((R cstar).x (R cstar).sv).Θ := hΘsv
      _ = ((R c₁).x (R c₁).sv).Θ := by rw [h1]
      _ ≤ (y ((R c₁).sv + Dstar)).Θ := hΘmono
  have hGpos : 0 < T.growth 1 (T.t 1) := lt_of_lt_of_le (Real.exp_pos _) hGge
  refine ⟨cstar, hD, by rw [hland cstar]; exact hzero, hfirst, hzero, ?_, ?_, ?_, ?_,
      ?_, ?_, hGpos, ?_, ?_⟩
  · intro u hu
    have hs0 : 0 ≤ T.slow 0 u := by
      unfold TowerData.slow
      exact mul_nonneg (le_of_lt
          (by rw [show T.psi0 1 * Real.sqrt (κ * T.Agrad 0 (T.manStart 1)) = T.varpiS 0 from rfl];
               exact hϖTpos)) (by linarith [hu.1])
    have hs1 : T.slow 0 u < (R c₁).sv + Dstar := by
      rw [hsvD']
      unfold TowerData.slow
      rw [show T.psi0 1 * Real.sqrt (κ * T.Agrad 0 (T.manStart 1)) = T.varpiS 0 from rfl]
      exact mul_lt_mul_of_pos_left (by linarith [hu.2]) hϖTpos
    have hu' : T.ofSlow 0 (T.slow 0 u) = u := hsofT u
    have hV : 0 < (T.zOf 0 (T.slow 0 u)).V := by
      rcases eq_or_lt_of_le hs0 with h0 | h0
      · rw [← h0, hzVT, hof00T, hWdT, hlam cstar, mul_one]
        exact mul_pos (hψcpos cstar) (Real.sinh_pos_iff.2 (by linarith))
      rcases le_or_gt (T.slow 0 u) (R c₁).sv with h1 | h1
      · have := (hΘVpre (T.slow 0 u) ⟨h0, by rw [hsvT]; exact h1⟩).2
        rwa [hRx cstar] at this
      · have := hVpos (T.slow 0 u) ⟨h1, hs1⟩
        rwa [hEq ⟨h1.le, hs1.le⟩] at this
    rw [hVslot cstar, hu'] at hV
    exact pos_of_mul_pos_right hV (hψcpos cstar).le
  · rw [hclockT, ← hoft1', ← hzΦT, hend]; exact hΦw
  · rw [hδ, hψT]
    have h := hδw
    constructor
    · have := mul_le_mul_of_nonneg_right h.1 hψpos.le
      rwa [div_mul_cancel₀ _ hψpos.ne'] at this
    · have := mul_le_mul_of_nonneg_right h.2 hψpos.le
      rwa [div_mul_cancel₀ _ hψpos.ne'] at this
  · rw [theoremH_landing_in_W_aux_stretch T 0 (T.t 1) (hψcpos cstar) (by rw [hkh1]; exact one_pos),
        hkh1, one_mul, hCt1, hψT]
    have hC1 := hCw.1
    have hC2 := hCw.2
    have hCp : 0 ≤ (y ((R c₁).sv + Dstar)).C := by linarith
    constructor
    · calc (3.2 : ℝ) ≤ (y ((R c₁).sv + Dstar)).C := by linarith
        _ = Real.sqrt ((y ((R c₁).sv + Dstar)).C ^ 2) := (Real.sqrt_sq hCp).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · calc Real.sqrt ((y ((R c₁).sv + Dstar)).C ^ 2 +
          (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2)
          ≤ Real.sqrt (((y ((R c₁).sv + Dstar)).C +
            (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hCp hψpos.le])
        _ = (y ((R c₁).sv + Dstar)).C + (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) :=
          Real.sqrt_sq (by linarith)
        _ ≤ 5.7 := by linarith
  · rw [← hsvD']; exact hS4
  · have hpos : 0 < T.psi0 1 * Real.sqrt (κ * T.base.A0) := mul_pos (hψcpos cstar)
        (by rw [hσT]; positivity)
    rw [le_div_iff₀ hpos]
    have : (T.t 1 - T.manStart 1) * (T.psi0 1 * Real.sqrt (κ * T.base.A0)) = T.slow 0 (T.t 1) := by
      unfold TowerData.slow; rw [hAgT]; ring
    rw [this, ← hsvD']; exact hS4
  · have hβ : (T.P 1).β = 1 / 80 := (hfam1 cstar).2.2.1
    have hΛ : (T.P 1).Λ = Real.log (T.growth 1 (T.t 1)) := by
      have h := (hfam1 cstar).2.2.2.lam; simpa using h
    have hm0 : (T.P 1).m0 = 0 := by unfold LayerParams.m0; rw [hβ]; norm_num
    have hN : Real.log (T.N 1) = 80 * (T.P 1).Λ := by
      unfold TowerData.N LayerParams.N
      rw [ite_eq_right one_ne_zero, Real.log_exp, hm0, hβ]; push_cast; ring
    rw [hN, hΛ]
    have : L - 1 ≤ Real.log (T.growth 1 (T.t 1)) := by
      rw [Real.le_log_iff_exp_le hGpos]; exact hGge
    linarith
  · have ha : T.xiN 0 (T.t 1) ≠ 0 := by
      intro h; have := (hxT (T.t 1)).2; rw [h, norm_zero] at this; exact zero_ne_one this
    have hb : T.xiN 1 (T.t 1) ≠ 0 := by
      have h := ((hdrive cstar (T.t 1) ht1I).1 (T.t 1) ht1I).2.2.2.2.1
      intro h0
      rw [h0, norm_zero] at h
      exact absurd h (not_le.2 (Real.rpow_pos_of_pos two_pos _))
    have hψpi : |T.ψ (T.t 1)| < Real.pi := by
      rw [hψt1']
      have h1 :=
        Real.arctan_lt_pi_div_two ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) /
            (y ((R c₁).sv + Dstar)).C)
      have h2 := Real.neg_pi_div_two_lt_arctan ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) /
          (y ((R c₁).sv + Dstar)).C)
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    exact theoremH_landing_in_W_aux_vert T 0 (T.t 1) ha hb
        (by rw [base_select_aux_tau T _ hψpi, hψt1', hδ])

/-- `(x / 10)^10 ≤ e^x` for `x ≥ 0`. -/
private theorem base_state_aux_exp10 {x : ℝ} (hx : 0 ≤ x) : (x / 10) ^ 10 ≤ Real.exp x := by
  have h1 : x / 10 + 1 ≤ Real.exp (x / 10) := Real.add_one_le_exp _
  have h2 : (x / 10) ^ 10 ≤ (x / 10 + 1) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
  have h3 : (x / 10 + 1) ^ 10 ≤ Real.exp (x / 10) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
  rw [← Real.exp_nat_mul] at h3
  have h4 : ((10 : ℕ) : ℝ) * (x / 10) = x := by push_cast; ring
  rw [h4] at h3
  exact h2.trans h3

/-- The arithmetic behind the first ratio of the base stage: with `u ≥ 475`, `e^(u^2/80) g / A` is
at least `2.8e23` and large enough for the escalation condition at stage `1`. -/
theorem base_state_aux_arith (u g A : ℝ) (hu : 475 ≤ u) (hA1 : 1 ≤ A) (hAu : A ≤ u) (hg : 320 ≤ g)
    (hg' : g ≤ 1000) :
    (2.8e23 : ℝ) ≤ Real.exp (u ^ 2 / 80) * g / A ∧
    u ^ 2 ≤ 5.07 / 80 * (Real.exp (u ^ 2 / 80) * g / A) ^ (1 / 2 : ℝ) ∧
    6 * Real.log (1e5 * (Real.exp (u ^ 2 / 80) * g / A)) + 4 * (Real.log 1e5 + Real.log A) + 104 ≤
      (Real.exp (u ^ 2 / 80) * g / A) ^ (1 / 2 : ℝ) := by
  set ρ := Real.exp (u ^ 2 / 80) * g / A with hρ
  have hA0 : 0 < A := by linarith
  have hu0 : 0 < u := by linarith
  have hE : (u ^ 2 / 800) ^ 10 ≤ Real.exp (u ^ 2 / 80) := by
    have := base_state_aux_exp10 (x := u ^ 2 / 80) (by positivity)
    rwa [show u ^ 2 / 80 / 10 = u ^ 2 / 800 by ring] at this
  have hρlow : 320 * u ^ 19 / 800 ^ 10 ≤ ρ := by
    rw [hρ]
    have h1 : Real.exp (u ^ 2 / 80) * g / A ≥ Real.exp (u ^ 2 / 80) * 320 / u := by
      have he : 0 < Real.exp (u ^ 2 / 80) := Real.exp_pos _
      rw [ge_iff_le, div_le_div_iff₀ hu0 hA0]
      nlinarith [mul_le_mul_of_nonneg_left hg he.le, mul_le_mul_of_nonneg_left hAu he.le,
        mul_nonneg he.le (by linarith : (0 : ℝ) ≤ g)]
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) hu0]
    have : (u ^ 2 / 800) ^ 10 * (320 * u) = 320 * u ^ 19 / 800 ^ 10 * u ^ 2 := by ring
    nlinarith [hE, pow_pos hu0 19, pow_pos hu0 2]
  have hu19 : (475 : ℝ) ^ 19 ≤ u ^ 19 := pow_le_pow_left₀ (by norm_num) hu 19
  have hu15 : (475 : ℝ) ^ 15 ≤ u ^ 15 := pow_le_pow_left₀ (by norm_num) hu 15
  have hρ1 : (2.8e23 : ℝ) ≤ ρ := by linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ1
  have hsqrt : ρ ^ (1 / 2 : ℝ) = Real.sqrt ρ := (Real.sqrt_eq_rpow ρ).symm
  have hu4 : u ^ 4 ≤ 0.004 * ρ := by nlinarith
  have hR4 : u ^ 2 ≤ 5.07 / 80 * ρ ^ (1 / 2 : ℝ) := by
    rw [hsqrt]
    have h1 : u ^ 2 = Real.sqrt (u ^ 4) := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h1]
    calc Real.sqrt (u ^ 4) ≤ Real.sqrt (0.004 * ρ) := Real.sqrt_le_sqrt hu4
      _ = Real.sqrt 0.004 * Real.sqrt ρ := Real.sqrt_mul (by norm_num) ρ
      _ ≤ 5.07 / 80 * Real.sqrt ρ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hlog5 : Real.log 1e5 ≤ 12 := by cega
  have hlogA : Real.log A ≤ u := (Real.log_le_sub_one_of_pos hA0).trans (by linarith)
  have hlogρ : Real.log ρ ≤ 7 + u ^ 2 / 80 := by
    have hρle : ρ ≤ 1000 * Real.exp (u ^ 2 / 80) := by
      rw [hρ, div_le_iff₀ hA0]
      have he : 0 < Real.exp (u ^ 2 / 80) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left hg' he.le,
          mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ 1000 * Real.exp (u ^ 2 / 80))]
    calc Real.log ρ ≤ Real.log (1000 * Real.exp (u ^ 2 / 80)) := Real.log_le_log hρpos hρle
      _ = Real.log 1000 + u ^ 2 / 80 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ 7 + u ^ 2 / 80 := by
          have : Real.log 1000 ≤ 7 := by cega
          linarith
  have hlhs : 6 * Real.log (1e5 * ρ) + 4 * (Real.log 1e5 + Real.log A) + 104 ≤ 0.1 * u ^ 2 := by
    rw [Real.log_mul (by norm_num) hρpos.ne']
    nlinarith [hlog5, hlogA, hlogρ, hu]
  have hR3 : 0.1 * u ^ 2 ≤ ρ ^ (1 / 2 : ℝ) := by
    rw [hsqrt]
    have hu4' : (0.1 * u ^ 2) ^ 2 ≤ ρ := by linarith
    calc 0.1 * u ^ 2 = Real.sqrt ((0.1 * u ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hu4'
  exact ⟨hρ1, hR4, hlhs.trans hR3⟩

/-- The strain of layer 1 on the base stage is at most `5.7 / psi0 1`. -/
private theorem base_state_aux_strain {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (c : ControlMember flatScheme)
    (hκ : 0 < κ) (hB : T.BaseOK) (hrun : T.IsStageRun flatScheme T 0 c (1 / 80))
    (hexc : ∀ u ∈ Icc (T.manStart 1) (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ 1.35 * T.psi0 1)
    (hgam : T.psi0 1 * ‖T.xiN 1 (T.t 1)‖ ≤ 5.7) (hψ : 0 < T.psi0 1) (hψ' : T.psi0 1 ≤ 1 / 100) :
    T.strain 1 (T.tIn 1) (T.t 1) ≤ 5.7 / T.psi0 1 := by
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [ht0] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T T 0 c (1 / 80) hrun (by rw [ht0]) (T.t 1)
      ⟨by rw [ht0]; exact ht1.le, le_rfl⟩
  have hwin := (base_drive_window T T c (1 / 80) (T.t 1) hpr hB).1
  have hψnn : ∀ u ∈ Icc 0 (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ Real.pi := by
    intro u hu
    rcases le_or_gt u (T.manStart 1) with h | h
    · rw [(hwin u ⟨by rw [ht0]; exact hu.1, le_min hu.2 h⟩).1]; exact ⟨le_rfl, Real.pi_pos.le⟩
    · obtain ⟨h1, h2⟩ := hexc u ⟨h.le, hu.2⟩
      exact ⟨h1, by nlinarith [Real.pi_gt_three]⟩
  obtain ⟨hΩ0, hα0, hint⟩ := base_clock_identity T T c hκ ht0 hB hrun hψnn
  have hαt : inner ℝ (frameE2 (T.ψ (T.t 1))) (T.xiN 1 (T.t 1)) ≤ 5.7 / T.psi0 1 := by
    have h := abs_real_inner_le_norm (frameE2 (T.ψ (T.t 1))) (T.xiN 1 (T.t 1))
    rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h
    rw [le_div_iff₀ hψ]; nlinarith [(le_abs_self _).trans h, norm_nonneg (T.xiN 1 (T.t 1))]
  unfold TowerData.strain
  rw [htIn]
  have heq : ∫ τ in (0 : ℝ)..T.t 1, ∑ i ∈ Finset.range 1, |T.Omega i τ| =
      ∫ τ in (0 : ℝ)..T.t 1, T.Om0 τ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le ht1.le] at hτ
    simp only [Finset.range_one, Finset.sum_singleton]
    show |T.Omega 0 τ| = T.Om0 τ
    unfold TowerData.Omega; rw [ite_eq_left rfl]; exact abs_of_nonneg (hΩ0 τ hτ)
  rw [heq, hint 0 ⟨le_rfl, ht1.le⟩ (T.t 1) ⟨ht1.le, le_rfl⟩, hα0, sub_zero]
  exact hαt

set_option maxHeartbeats 400000 in
-- 256704 heartbeats: 23 `norm_num`, 22 `linarith`, 19 `simp`; 333-line proof, 23-line statement
/-- The landed base run is in the state of stage `1`, is a self run, has `rho 1 ≥ 2.8e23` and meets
the escalation condition at stage `1` for `β = 1/80`. -/
private theorem base_state (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (Pr : Profiles) (Cg : ℝ → ℝ)
    (NStar : ℝ → ℝ) (L : ℝ) (hL : 2 ≤ L)
    (T : TowerData κ Pr) (c : ControlMember flatScheme)
    (hbase : T.base = baseParamsOf κ hκ hκ' L (by linarith))
    (hB : T.BaseOK) (hβ : (T.P 1).β = 1 / 80) (hrun : T.IsStageRun flatScheme T 0 c (1 / 80))
    (hland : T.whatD 1 (T.t 1) = 0 ∧ T.clock 0 (T.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T.delta 0 (T.t 1) ∈ Icc (0.175 * T.psi0 1) (0.311 * T.psi0 1) ∧
      T.psi0 1 * ‖T.xiN 1 (T.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧ T.slow 0 (T.t 1) ≤ 3.8 ∧
      T.t 1 - T.manStart 1 ≤ 3.8 / (T.psi0 1 * Real.sqrt (κ * T.base.A0)) ∧ 0 < T.growth 1 (T.t 1))
    (hD : TowerData.landingFn flatScheme 0 (fun _ ↦ T) c.D = 0)
    (hover : ∃ ε > 0, IsPartialRun T T 0 c (1 / 80) (T.t 1 + ε) ∧
      ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t 1 + ε)) ∧
      ∀ t' ∈ Icc (T.t 1) (T.t 1 + ε),
        HasDerivWithinAt T.ψ (-(T.Strue 1 t')) (Icc (T.t 1) (T.t 1 + ε)) t')
    (hpde : T.StatePDE Cg 1)
    (hvel : ∀ u ∈ Icc 0 (T.t 1), |deriv T.ψ u| ≤ 1)
    (hL0 : ∀ u ∈ Icc 0 (T.t 1), |T.Om0 u| ≤ 3.3 * Real.sqrt (κ * T.base.A0))
    (hexc : ∀ u ∈ Icc (T.manStart 1) (T.t 1), 0 ≤ T.ψ u ∧ T.ψ u ≤ 1.35 * T.psi0 1)
    (hvert : T.xiN 1 (T.t 1) = (T.xiN 1 (T.t 1) 1) • e 1 ∧ 0 < T.xiN 1 (T.t 1) 1)
    (hNA : (T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0)) ^ 2 ≤ Real.log (T.N 1))
    (hNbig : (Real.log (NStar (1 / 80)) + |Real.log κ| + 200) ^ 2 ≤ Real.log (T.N 1)) :
    T.State Cg 1 ∧ T.SelfRun 1 ∧ (2.8e23 : ℝ) ≤ T.rho 1 ∧
    SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho 1 (1 / 80) := by
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [ht0] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T T 0 c (1 / 80) hrun (by rw [ht0]) (T.t 1)
      ⟨by rw [ht0]; exact ht1.le, le_rfl⟩
  obtain ⟨hW0, hclock, hdelta, hgam, _, hdur, hGpos⟩ := hland
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hA0pos : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
  have hN0 : T.base.N0 = Real.sqrt 1e5 := by rw [hbase]; rfl
  have hL1 : T.base.firstFreeLength = L := by rw [hbase]; rfl
  have hσ : Real.sqrt (κ * T.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (1e5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨hψ₀', _, hψS', hsteer', hms', -⟩ := base_drive_aux_scalars T hB
  have hψpos : 0 < T.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact base_drive_aux_psi0_small
  have hmsval : T.manStart 1 = L / Real.sqrt 1e5 := by rw [hms', hL1]
  have hwin := (base_drive_window T T c (1 / 80) (T.t 1) hpr hB).1
  have hdiff : ∀ s ∈ Icc 0 (T.t 1), DifferentiableAt ℝ T.ψ s := by
    intro s hs
    have hψC : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t 1)) := hrun.smooth
    have hends := hrun.smooth_ends
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, ← ht0]; exact hends.1
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; exact hends.2.1
    exact (hψC.differentiableOn (by simp) s hs).differentiableAt (Icc_mem_nhds h0 h1)
  have hderivW : ∀ s ∈ Icc 0 (T.t 1), derivWithin T.ψ (Icc 0 (T.t 1)) s = deriv T.ψ s := fun s hs ↦
    (hdiff s hs).derivWithin (uniqueDiffOn_Icc ht1 s hs)
  have hAg0 : ∀ t', T.Agrad 0 t' = T.base.A0 := chain_drive_man_budget_aux_Agrad0 T
  have hAflat0 : T.Aflat 0 = T.base.A0 := by unfold TowerData.Aflat; exact hAg0 _
  have hN1 : T.N 1 = (T.P 1).N := by unfold TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN1pos : 0 < T.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hramp1 : T.ramp 1 (T.t 1) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    rw [htIn, sub_zero]; unfold TowerData.N; rw [ite_eq_left rfl, hN0]
    have : L / Real.sqrt 1e5 ≤ T.t 1 := by rw [← hmsval]; exact hms.2.le
    have h2 : Real.sqrt 1e5 * (L / Real.sqrt 1e5) = L := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hσpos.le]
  have hseed : 0 < (T.P 1).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hΘ1 : T.Theta 1 (T.t 1) ≠ 0 := by
    unfold TowerData.Theta; rw [ite_eq_right one_ne_zero, hramp1, one_mul]
    unfold TowerData.sgnAmp
    exact mul_ne_zero (by norm_num) (mul_pos hseed hGpos).ne'
  have hξ1pos : 0 < ‖T.xiN 1 (T.t 1)‖ := by
    have h := hgam.1; by_contra h0; push Not at h0
    have : ‖T.xiN 1 (T.t 1)‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, mul_zero] at h; linarith
  have hAflat1 : 0 < T.Aflat 1 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, Real.norm_of_nonneg hN1pos.le]
    exact mul_pos (abs_pos.2 hΘ1) (mul_pos hN1pos hξ1pos)
  have hσS2 : T.sigmaS2 0 = Real.sqrt 1e5 := by unfold TowerData.sigmaS2; rw [hAg0, hκA]
  have hΩ0pos : 0 < T.Omega 0 (T.t 1) := by
    have h := hclock.1; unfold TowerData.clock at h; rw [hσS2, le_div_iff₀ hσpos] at h
    exact (mul_pos (by norm_num) hσpos).trans_le h
  have hΩ1 : T.Omega 1 (T.t 1) = 0 := by
    unfold TowerData.Omega; rw [ite_eq_right one_ne_zero, hW0]; simp
  have htau : ∀ t', |T.ψ t'| < Real.pi → T.tauTilt 0 t' = T.ψ t' := by
    intro t' hψ
    unfold TowerData.tauTilt TowerData.zc TowerData.xiN
    simp only [ite_true]
    have hre : (frameE2 (T.ψ t')) 0 = -Real.sin (T.ψ t') := by simp [frameE2, e]
    have him : (frameE2 (T.ψ t')) 1 = Real.cos (T.ψ t') := by simp [frameE2, e]
    rw [hre, him]
    have hz : (⟨-Real.sin (T.ψ t'), Real.cos (T.ψ t')⟩ : ℂ) * (starRingEnd ℂ) Complex.I =
        Complex.cos (T.ψ t') + Complex.sin (T.ψ t') * Complex.I := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [hz]
    have := Complex.arg_cos_add_sin_mul_I (θ := T.ψ t')
        ⟨by linarith [(abs_lt.1 hψ).1], (abs_lt.1 hψ).2.le⟩
    exact_mod_cast this
  have hψbd : ∀ t' ∈ Icc 0 (T.t 1), |T.ψ t'| ≤ 1.35 * T.psi0 1 := by
    intro t' ht'
    rcases le_total t' (T.manStart 1) with hle | hge
    · have hzero : T.ψ t' = 0 :=
        (hwin t' ⟨by rw [ht0]; exact ht'.1, le_min ht'.2 hle⟩).1
      rw [hzero, abs_zero]
      exact mul_nonneg (by norm_num) hψpos.le
    · obtain ⟨h0, h1⟩ := hexc t' ⟨hge, ht'.2⟩
      rw [abs_of_nonneg h0]
      exact h1
  have hm0 : (T.P 1).m0 = 0 := by
    unfold LayerParams.m0; rw [hβ]; norm_num
  have hlogN1 : Real.log (T.N 1) = 80 * Real.log (T.growth 1 (T.t 1)) := by
    rw [hN1]; unfold LayerParams.N; rw [hm0, hβ, hrun.lam, Real.log_exp]; push_cast; ring
  have hG : T.growth 1 (T.t 1) = Real.exp (Real.log (T.N 1) / 80) := by
    rw [hlogN1, show 80 * Real.log (T.growth 1 (T.t 1)) / 80 =
        Real.log (T.growth 1 (T.t 1)) by ring,
      Real.exp_log hGpos]
  have hseed1 : (T.P 1).thetaSeed = (T.N 1)⁻¹ := by
    unfold LayerParams.thetaSeed; rw [hm0, ← hN1]; simp only [Nat.cast_zero, sub_zero];
        exact Real.rpow_neg_one (T.N 1)
  have hΘabs : |T.Theta 1 (T.t 1)| = (T.N 1)⁻¹ * T.growth 1 (T.t 1) := by
    unfold TowerData.Theta; rw [ite_eq_right one_ne_zero, hramp1, hseed1, one_mul];
        unfold TowerData.sgnAmp
    rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN1pos.le) hGpos.le)]
  have hAflat1eq : T.Aflat 1 = T.growth 1 (T.t 1) * ‖T.xiN 1 (T.t 1)‖ := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, Real.norm_of_nonneg hN1pos.le, hΘabs]; field_simp
  have hlogN_nonneg : 0 ≤ Real.log (T.N 1) := le_trans (sq_nonneg _) hNA
  set u := Real.sqrt (Real.log (T.N 1))
  have hu2 : u ^ 2 = Real.log (T.N 1) := Real.sq_sqrt hlogN_nonneg
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
  have hsum_le_u : T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) ≤ u :=
    (le_abs_self _).trans (Real.abs_le_sqrt hNA)
  have hu633 : (633 : ℝ) ≤ u := by
    rw [hN0, hσ] at hsum_le_u; linarith [T.base.A0_ge]
  have hAu : T.base.A0 ≤ u := by linarith
  set g := ‖T.xiN 1 (T.t 1)‖
  have hψge : (0.0057 : ℝ) ≤ T.psi0 1 := by rw [hψ₀']; exact base_child_records_aux_psi0_ge
  have hg320 : (320 : ℝ) ≤ g := by
    have h1 : T.psi0 1 * g ≤ 1 / 100 * g := mul_le_mul_of_nonneg_right hψsmall (norm_nonneg _)
    linarith [hgam.1]
  have hg1000 : g ≤ 1000 := by
    have h1 : 0.0057 * g ≤ T.psi0 1 * g := mul_le_mul_of_nonneg_right hψge (norm_nonneg _)
    linarith [hgam.2]
  have hrho_eq : T.rho 1 = Real.exp (u ^ 2 / 80) * g / T.base.A0 := by
    unfold TowerData.rho; rw [show 1 - 1 = 0 from rfl, hAflat0, hAflat1eq, hG, hu2]
  obtain ⟨hAr1, hAr2, hAr3⟩ :=
    base_state_aux_arith u g T.base.A0 (le_trans (by norm_num) hu633) T.base.A0_ge hAu hg320 hg1000
  have hrho : (2.8e23 : ℝ) ≤ T.rho 1 := by rw [hrho_eq]; exact hAr1
  have hsweep : T.sweepSep 1 ≤ 0.05 := by
    have hfrak0 : T.frakA 0 = 1e5 := by unfold TowerData.frakA; rw [hAflat0, hκA]
    have hst2 : T.steerSched 2 = 0.45 / Real.sqrt 2 := by rfl
    unfold TowerData.sweepSep
    rw [show 1 - 1 = 0 from rfl, show 1 + 1 = 2 from rfl, hfrak0, hst2]
    exact Schedule.eps2_le _ _ _ le_rfl ((by norm_num : (0 : ℝ) ≤ 2.12).trans hclock.1)
      (hclock.2.trans (by norm_num)) (by rw [div_self (by norm_num), one_pow, mul_one]; exact hrho)
  have hqβ : SolutionConstruction.Escalation.qβ (1 / 80) = 1 := by
    unfold SolutionConstruction.Escalation.qβ SolutionConstruction.Escalation.m0; norm_num
  have hfrak1 : T.frakA 1 = 1e5 * T.rho 1 := by
    unfold TowerData.frakA TowerData.rho; rw [show 1 - 1 = 0 from rfl, hAflat0, ← hκA]; field_simp
  have hlogκ : |Real.log κ| ≤ Real.log 1e5 + Real.log T.base.A0 := by
    have hκeq : κ = 1e5 / T.base.A0 := by rw [← hκA]; field_simp
    have hlk : Real.log κ = Real.log 1e5 - Real.log T.base.A0 := by
      rw [← Real.log_div (by norm_num) hA0pos.ne', ← hκeq]
    have h1 : 0 ≤ Real.log 1e5 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log T.base.A0 := Real.log_nonneg T.base.A0_ge
    rw [hlk, abs_le]; constructor <;> linarith
  have hesc : SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho 1 (1 / 80) := by
    refine ⟨?_, ?_⟩
    · rw [hqβ, one_mul, hfrak1, hrho_eq]
      have h6 : (5 * ((1 : ℕ) : ℝ) + 1) = 6 := by norm_num
      rw [h6]
      calc 6 * Real.log (1e5 * (Real.exp (u ^ 2 / 80) * g / T.base.A0)) + 4 * |Real.log κ| + 104
          ≤ 6 * Real.log (1e5 * (Real.exp (u ^ 2 / 80) * g / T.base.A0)) +
            4 * (Real.log 1e5 + Real.log T.base.A0) + 104 := by
            linarith
        _ ≤ _ := hAr3
    · rcases le_or_gt (Real.log (NStar (1 / 80))) 0 with h | h
      · exact h.trans (by positivity)
      · have hX0 : ∃ X, X = Real.log (NStar (1 / 80)) + |Real.log κ| + 200 := ⟨_, rfl⟩
        obtain ⟨X, hX⟩ := hX0
        have habs : 0 ≤ |Real.log κ| := abs_nonneg _
        have h1 : (1 : ℝ) ≤ X := by rw [hX]; linarith
        have h2 : X ≤ X ^ 2 := by
          calc X = X * 1 := (mul_one X).symm
            _ ≤ X * X := mul_le_mul_of_nonneg_left h1 (by linarith)
            _ = X ^ 2 := (sq X).symm
        have h3 : X ^ 2 ≤ u ^ 2 := by rw [hX, hu2]; exact hNbig
        rw [hrho_eq]; linarith
  have hstrain : T.strain 1 (T.tIn 1) (T.t 1) ≤ 2.2 + 5.7 / T.psi0 1 := by
    have h := base_state_aux_strain T c hκ hB hrun hexc hgam.2 hψpos hψsmall
    linarith
  have hself : T.SelfRun 1 := by
    refine ⟨c, ?_, ?_, ?_⟩
    · show T.IsStageRun flatScheme T (1 - 1) c (T.P 1).β
      rw [hβ]; exact hrun
    · exact hD
    · change ∃ ε > 0, IsPartialRun T T (1 - 1) c (T.P 1).β (T.t 1 + ε) ∧
          ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t 1 + ε)) ∧
        ∀ t' ∈ Icc (T.t 1) (T.t 1 + ε),
          HasDerivWithinAt T.ψ (-(T.Strue 1 t')) (Icc (T.t 1) (T.t 1 + ε)) t'
      rw [hβ]; exact hover
  refine ⟨⟨?_, hpde⟩, hself, hrho, hesc⟩
  · exact
      { hk := le_rfl
        t_zero := ht0
        t_mono := by
          intro i hi j hj hij
          have hj1 : j = 1 := by simp only [Set.mem_ofPred_eq] at hi hj; omega
          have hi0 : i = 0 := by simp only [Set.mem_ofPred_eq] at hi hj; omega
          subst hj1; subst hi0; rw [ht0]; exact ht1
        man_mem := by
          intro m hm hm1
          obtain rfl : m = 1 := le_antisymm hm1 hm
          exact ⟨by change T.t 0 < _; rw [ht0]; exact hms.1, hms.2⟩
        S1_sign := ⟨fun i hi ↦ by grind, hΩ1⟩
        S1_vertical := by
          unfold TowerData.phiAng TowerData.zc
          rw [Complex.arg_eq_pi_div_two_iff]
          have h0 : T.xiN 1 (T.t 1) 0 = 0 := by rw [hvert.1]; simp [e]
          exact ⟨h0, hvert.2⟩
        S1_order := by
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          have h1 := hdelta.1
          have h2 := hdelta.2
          have hd2 : T.delta 0 (T.t 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
          exact ⟨by linarith, hd2⟩
        S2_land := fun m hm ↦ by
          have hm0 : m = 0 := by omega
          subst hm0; exact hclock
        S2_incr := by
          intro m hm t' ht'
          obtain rfl : m = 0 := by omega
          have : t' = T.t 1 := le_antisymm ht'.2 ht'.1
          subst this
          simp
        S3_land := fun m hm ↦ by
          have hm0 : m = 0 := by omega
          subst hm0; exact hdelta
        S3_lower := by
          intro m hm t' ht'
          obtain rfl : m = 0 := by omega
          have ht'eq : t' = T.t 1 := le_antisymm ht'.2 ht'.1
          rw [ht'eq]
          change (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T.psi0 1 ≤
              T.delta 0 (T.t 1)
          have he : Real.exp (-(0.008 * (1 + 1e-5))) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
          have h1 : 0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4 ≤ 0.175 := by linarith
          exact (mul_le_mul_of_nonneg_right h1 hψpos.le).trans hdelta.1
        S3_mono := by
          intro m hm t' ht' t'' ht''
          obtain rfl : m = 0 := by omega
          have h1 : t' = T.t 1 := le_antisymm ht'.2 (by simpa using ht'.1)
          subst h1
          have h2 : t'' = T.t 1 := le_antisymm ht''.2 (by simpa using ht''.1)
          subst h2
          linarith [hψpos]
        S4_grad := by
          intro m hm t' ht'
          have hηa : 0 ≤ TowerData.ηabs := by unfold TowerData.ηabs; norm_num
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
          · rw [hAg0, hAflat0, div_self hA0pos.ne']
            refine ⟨Real.exp_le_one_iff.2 (by norm_num), ?_⟩
            apply Real.one_le_exp_iff.2 ?_
            have : ∑ k' ∈ Finset.Ico 0 1, T.incrA 0 k' = 0 := by simp [TowerData.incrA]
            rw [this, mul_zero, zero_add]; exact hηa
          · have : t' = T.t 1 := le_antisymm ht'.2 ht'.1
            subst this
            unfold TowerData.Aflat
            rw [div_self (by have := hAflat1; unfold TowerData.Aflat at this; exact this.ne')]
            refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp_iff.2 ?_⟩
            have : ∑ k' ∈ Finset.Ico 1 1, T.incrA 1 k' = 0 := by simp
            rw [this, mul_zero, zero_add]; exact hηa
        S5_amp := by
          intro m hm t' ht'
          have hl : Real.exp (-(1e-8 * (1 + 1e-5))) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
          have hu : (1 : ℝ) ≤ Real.exp (1e-8 * (1 + 1e-5)) := Real.one_le_exp_iff.2 (by norm_num)
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
          · have : |T.Theta 0 t'| / |T.Theta 0 (T.t 0)| = 1 := by
              unfold TowerData.Theta; simp only [ite_true]
              exact div_self (abs_ne_zero.2
                  (by unfold BaseParams.Theta0; exact neg_ne_zero.2
                       (div_ne_zero hA0pos.ne' T.base.N0_pos.ne')))
            rw [this]; exact ⟨hl, hu⟩
          · have : t' = T.t 1 := le_antisymm ht'.2 ht'.1
            subst this
            rw [div_self (abs_ne_zero.2 hΘ1)]; exact ⟨hl, hu⟩
        Aflat_pos := fun m hm ↦ by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
          · rw [hAflat0]; exact hA0pos
          · exact hAflat1
        Theta_ne := fun m hm ↦ by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
          · unfold TowerData.Theta; simp only [ite_true]; unfold BaseParams.Theta0
            exact neg_ne_zero.2 (div_ne_zero hA0pos.ne' T.base.N0_pos.ne')
          · exact hΘ1
        S6_strain := by
          intro m hm hm1
          obtain rfl : m = 1 := le_antisymm hm1 hm
          have : ∑ k' ∈ Finset.Ico 1 1, T.incrLambda 1 k' = 0 := by simp
          rw [this, mul_zero, add_zero]; exact hstrain
        W3_stretch := fun m hm hm1 ↦ by grind
        stretch_mono := by
          intro m hm hm1 s hs u' hu'
          obtain rfl : m = 1 := le_antisymm hm1 hm
          have h1 : s = T.t 1 := le_antisymm hs.2 hs.1
          have h2 : u' = T.t 1 := le_antisymm hu'.2 (h1 ▸ hu'.1)
          rw [h1, h2]
          have : (1 : ℝ) ≤ Real.exp 1e-6 := Real.one_le_exp_iff.2 (by norm_num)
          exact le_mul_of_one_le_left (norm_nonneg _) this
        sched := by
          intro m hm hm1
          obtain rfl : m = 1 := le_antisymm hm1 hm
          refine ⟨?_, ?_⟩
          · rw [hsteer']; unfold TowerData.steerSched Schedule.steerR;
                rw [ite_eq_left (by norm_num)]
          · show (T.P 1).aPrev = κ * T.Agrad (1 - 1) (T.manStart 1)
            rw [hB.units1, show 1 - 1 = 0 from rfl, hAg0]
        ramp_end := by
          intro m hm hm1
          obtain rfl : m = 1 := le_antisymm hm1 hm
          rw [htIn, zero_add]; unfold TowerData.N; rw [ite_eq_left rfl, hN0]
          have h1 : (Real.sqrt 1e5)⁻¹ ≤ L / Real.sqrt 1e5 := by
            rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hσpos.le
          rw [← hmsval] at h1; exact h1.trans hms.2.le
        lever_tilt := by
          intro m hm t' ht'
          obtain rfl : m = 0 := by omega
          have ht'' : t' ∈ Icc 0 (T.t 1) := ⟨by rw [← ht0]; exact ht'.1, ht'.2⟩
          have hpi : |T.ψ t'| < Real.pi := by
            have := hψbd t' ht''
            have h2 : 1.35 * T.psi0 1 ≤ 1.35 * (1 / 100) := by gcongr
            linarith [Real.pi_gt_three]
          rw [htau t' hpi]
          refine ⟨fun h ↦ (hwin t' ⟨ht'.1, le_min ht'.2 h⟩).1, fun h ↦ ?_⟩
          obtain ⟨h1, h2⟩ := hexc t' ⟨h, ht'.2⟩; rw [abs_of_nonneg h1]; exact h2
        S9_sup := by
          intro t' ht'
          have h := hψbd t' ht'
          rw [Finset.Icc_self, Finset.sum_singleton]
          change |T.ψ t'| ≤ 1 / 4 + 2 * T.psi0Sched 1
          rw [hψS', ← hψ₀']
          linarith
        S7_rho := fun i hi hi1 ↦ by obtain rfl : i = 1 := le_antisymm hi1 hi; linarith [hrho]
        S7_rho1 := by rw [hκA]; norm_num; linarith [hrho]
        S7_gap := fun i hi hi1 ↦ by omega
        S7_base := by rw [hκA]
        S7_sweep := ⟨hsweep, by linarith [hclock.2]⟩
        S7_gauge := fun n hn hn1 ↦ by omega
        S9_smooth := hrun.smooth
        S9_vel := fun t' ht' ↦ by rw [hderivW t' ht']; exact hvel t' ht'
        S9_rest := by grind
        abs_Om0_le := hL0
        lengths := fun j hj hj1 ↦ by omega
        dur1 := hdur
        man_dur := fun m hm hm1 ↦ by omega
        beta_dyadic := by
          intro i j hi hij hj
          obtain rfl : j = 1 := le_antisymm hj (hi.trans hij)
          obtain rfl : i = 1 := le_antisymm hij hi
          exact ⟨by rw [hβ]; norm_num, by rw [hβ], ⟨0, by simp⟩⟩ }

/-- A choice of the free growth length `L` that makes `80 (L - 1)` exceed every threshold the base
stage needs. -/
private theorem base_exists_aux_Lchoice (κ : ℝ) (hκ : 0 < κ) (n1 n2 n3 n4 c : ℝ) :
    ∃ L : ℝ, 2 ≤ L ∧ ∀ x : ℝ, 80 * (L - 1) ≤ x →
      (Real.sqrt 1e5 + 1e5 / κ + Real.sqrt (κ * (1e5 / κ))) ^ 2 ≤ x ∧ L ≤ x ∧
      (Real.log n1 + |Real.log κ| + 200) ^ 2 ≤ x ∧
      n1 ≤ Real.exp x ∧ n2 ≤ Real.exp x ∧ n3 ≤ Real.exp x ∧ n4 ≤ Real.exp x ∧
      Real.exp (c + 80) ≤ Real.exp x ∧ 139 * Real.sqrt (κ * (1e5 / κ)) ≤ Real.exp x ∧ 4e7 ≤ x := by
  set A : ℝ := (Real.sqrt 1e5 + 1e5 / κ + Real.sqrt (κ * (1e5 / κ))) ^ 2 with hA
  set B : ℝ := (Real.log n1 + |Real.log κ| + 200) ^ 2
  set M : ℝ := A + B + |n1| + |n2| + |n3| + |n4| + |c| + 4e7 with hM
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have h1 := abs_nonneg n1
  have h2 := abs_nonneg n2
  have h3 := abs_nonneg n3
  have h4 := abs_nonneg n4
  have hc := abs_nonneg c
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M / 80 + 2, by linarith [div_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 80)], fun x hx ↦ ?_⟩
  have hex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hs : Real.sqrt (κ * (1e5 / κ)) = Real.sqrt 1e5 := by rw [mul_div_cancel₀ _ hκ.ne']
  have hs5 : Real.sqrt 1e5 ≤ 317 := by cega
  refine ⟨by linarith, by linarith [div_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 80)],
      by linarith, ?_, ?_,
      ?_, ?_, ?_, ?_, by linarith⟩
  · linarith [le_abs_self n1]
  · linarith [le_abs_self n2]
  · linarith [le_abs_self n3]
  · linarith [le_abs_self n4]
  · exact Real.exp_le_exp.2 (by linarith [le_abs_self c])
  · rw [hs]; nlinarith [Real.sqrt_nonneg (1e5 : ℝ)]

/-- With that choice, the frequency of layer 1 is above every threshold. -/
private theorem base_exists_aux_thresholds {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ) (hκ' : κ ≤ 1e5)
    (L : ℝ) (hL : 2 ≤ L)
    (n1 n2 n3 n4 c : ℝ)
    (hbig : ∀ x : ℝ, 80 * (L - 1) ≤ x →
      (Real.sqrt 1e5 + 1e5 / κ + Real.sqrt (κ * (1e5 / κ))) ^ 2 ≤ x ∧ L ≤ x ∧
      (Real.log n1 + |Real.log κ| + 200) ^ 2 ≤ x ∧
      n1 ≤ Real.exp x ∧ n2 ≤ Real.exp x ∧ n3 ≤ Real.exp x ∧ n4 ≤ Real.exp x ∧
      Real.exp (c + 80) ≤ Real.exp x ∧ 139 * Real.sqrt (κ * (1e5 / κ)) ≤ Real.exp x ∧ 4e7 ≤ x)
    (T : TowerData κ Pr) (hbase : T.base = baseParamsOf κ hκ hκ' L (by linarith))
    (hS8 : 80 * (L - 1) ≤ Real.log (T.N 1)) :
    (T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0)) ^ 2 ≤ Real.log (T.N 1) ∧
    L ≤ Real.log (T.N 1) ∧
    (Real.log n1 + |Real.log κ| + 200) ^ 2 ≤ Real.log (T.N 1) ∧
    n1 ≤ T.N 1 ∧ n2 ≤ T.N 1 ∧ n3 ≤ T.N 1 ∧ n4 ≤ T.N 1 ∧ Real.exp (c + 80) ≤ T.N 1 ∧
    139 * Real.sqrt (κ * T.base.A0) ≤ T.N 1 ∧ 4e7 ≤ Real.log (T.N 1) := by
  have hN1 : T.N 1 = (T.P 1).N := by simp [TowerData.N]
  have hNpos : 0 < T.N 1 := by rw [hN1]; unfold LayerParams.N; exact Real.exp_pos _
  have hexp : Real.exp (Real.log (T.N 1)) = T.N 1 := Real.exp_log hNpos
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hbig _ hS8
  rw [hexp] at h4 h5 h6 h7 h8 h9
  have hN0 : T.base.N0 = Real.sqrt 1e5 := by rw [hbase]; rfl
  have hA0 : T.base.A0 = 1e5 / κ := by rw [hbase]; rfl
  rw [hN0, hA0]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The base stage exists: under the undressed windows, for gauges above a constant and with the
analytic rows, there is a tower with its base conditions, the state at stage `1`, layer 1 landed,
`N 1 ≥ 139 sqrt (κ A0)`, `rho 1 ≥ 2.8e23`, the escalation condition and the duration bound. -/
theorem base_exists (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (Pr : Profiles)
    (hW : FlatWindowsUndressed) :
    ∃ C₁ : ℝ, ∀ Cg Cε : ℝ → ℝ, C₁ ≤ Cg (1 / 80) → (∀ β : ℝ, Cg β ≤ Cε β) → ∀ Nrow : ℝ → ℝ,
      BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ) (Pr := Pr) Cg Cε Nrow →
      (∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
        TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow) →
      ∀ NStar : ℝ → ℝ, (∀ β : ℝ, 0 < β → Nrow β ≤ NStar β) → ∃ T : TowerData κ Pr, T.BaseOK ∧
      T.State Cg 1 ∧ T.ChildBuiltAt Cg 1 ∧ T.SelfRun 1 ∧
      T.Abs10Sched Cε 2 ∧ (∀ i, i ≤ 1 → ∀ s ∈ Icc (T.t i) (T.t 1),
        SiteJetBounds T (T.epsJ Cε) i s) ∧
      NStar (T.P 1).β ≤ T.N 1 ∧
      139 * Real.sqrt (κ * T.base.A0) ≤ T.N 1 ∧ (2.8e23 : ℝ) ≤ T.rho 1 ∧
      T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) ∧
      (T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
        Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)) ∧
      T.t 1 - T.manStart 1 ≤ 3.8 / (T.psi0 1 * Real.sqrt (κ * T.base.A0)) ∧
      SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho 1 (1 / 80) ∧
      (∃ c : ControlMember flatScheme, T.IsStageRun flatScheme T 0 c (1 / 80)) ∧
      (∀ t' ∈ Icc (T.t 0) (T.t 1), StageDrive T T 0 t') ∧
      (∀ s ∈ Icc 0 (T.slow 0 (T.t 1)), |T.realEps1 0 s| ≤ 0.0015 ∧ |T.realEps2 0 s| ≤ 0.0015 ∧
        |T.realEps3 0 s| ≤ 0.0015 ∧ |T.realLam 0 s| ≤ 3.2e-4 ∧ |T.realEta 0 s| ≤ 1e-10) ∧
      ReducedSystem.SolvesDressedRs (T.psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
            T.tauTilt 0 (T.ofSlow 0 s) / T.psi0 1)
        (T.zOf 0) 0 (T.slow 0 (T.t 1)) := by
  obtain ⟨C₁, hbuilt⟩ := base_built κ hκ hκ' Pr
  refine ⟨max C₁ 1, fun Cg Cε hC₁ hCε Nrow hrows htaylor NStar _ ↦ ?_⟩
  have hC₁' : C₁ ≤ Cg (1 / 80) := le_trans (le_max_left _ _) hC₁
  have hCg1 : 1 ≤ Cg (1 / 80) := le_trans (le_max_right _ _) hC₁
  obtain ⟨L, hL, hbig⟩ := base_exists_aux_Lchoice κ hκ (NStar (1 / 80)) (Nrow (1 / 80))
      (Tower.NthrAbs (1 / 80) (Cε (1 / 80)))
    (Tower.NStar (Tower.thr4Of Pr Cg 1) Cg (1 / 80)) (Cε (1 / 80))
  obtain ⟨T₀, hT₀, hbase₀, hB₀, _, hψ₀, _, _, -, -⟩ := base_prefix κ hκ hκ' Pr L hL
  have hb' : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith) :=
    ⟨hκ, hκ', L, hL, hbase₀⟩
  have hT₀' : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr :=
    ⟨hκ, hκ', L, hL, hT₀⟩
  obtain ⟨run, hF1, hF2, hF3, hF4, hF5, hF6⟩ := base_family κ hκ hκ' Pr hW L hL
  rw [← hT₀] at hF6
  obtain ⟨cstar, _, _, _, hS1, hS1', hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9⟩ :=
    base_select κ hκ hκ' Pr hW L hL run ⟨hF1, hF2, hF4, hF5⟩
  obtain ⟨hbaseT, hB, hβ, hsr⟩ := hF1 cstar
  obtain ⟨hrun₀, hag, hdrive₀, hexc⟩ := hF6 cstar
  have hbase' : (run cstar).base = T₀.base := by rw [hbaseT, hbase₀]
  obtain ⟨hlam, ⟨CR', hCR'0, hCR'le, hH1⟩, hH2, hIL, ⟨tv, htv, hRhat, hmono, hgrowth⟩, hvel, hL0⟩ :=
    base_child_records hW T₀ (run cstar) hB₀ hψ₀ hb' hT₀' cstar hrun₀ hB hbase' hag hdrive₀
      hS1 hS1' hexc hS4
  obtain ⟨hNA, hNL, hNbig, hN, hNrowN, hNabs, hNthr4, hNexp, _, h4e7⟩ :=
    base_exists_aux_thresholds hκ hκ' L hL _ _ _ _ _ hbig (run cstar) hbaseT hS8
  have ht0 : (run cstar).t 0 = 0 := hB.t_zero
  have hms0 : 0 < (run cstar).manStart 1 := by have h := hsr.tD_gt.1; rw [ht0] at h; exact h
  have hmst1 : (run cstar).manStart 1 < (run cstar).t 1 := hsr.tD_gt.2
  have h0t1 : 0 ≤ (run cstar).t 1 := by linarith
  have hP6a : ∃ c : ControlMember flatScheme,
      (run cstar).IsStageRun flatScheme (run cstar) 0 c (1 / 80) := ⟨cstar, hsr⟩
  have hP6b : ∀ t' ∈ Icc ((run cstar).t 0) ((run cstar).t 1),
      StageDrive (run cstar) (run cstar) 0 t' := by
    intro t' ht'
    rw [ht0] at ht'
    exact ((hF2 cstar ((run cstar).t 1) ⟨h0t1, le_rfl⟩).1 t' ht').1
  have hP6c := base_slotbox T₀ (run cstar) hB₀ hb' cstar hrun₀ hB
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hAg0 : ∀ t', (run cstar).Agrad 0 t' = (run cstar).base.A0 := by
    intro t'
    unfold TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos (run cstar).base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos (run cstar).base.A0_ge),
      div_mul_cancel₀ _ (run cstar).base.N0_pos.ne']
  have hnorm : κ * (run cstar).base.A0 = 1e5 := hB.normalisation
  have hψ1pos : 0 < (run cstar).psi0 1 := by
    change 0 < ((run cstar).P 1).steer * ((run cstar).P 1).aPrev ^ (-(1 / 3 : ℝ))
    rw [hB.steer1, hB.units1, hnorm]
    positivity
  have hϖ : 0 < (run cstar).varpiS 0 := by
    unfold TowerData.varpiS
    rw [hAg0, hnorm]
    exact mul_pos hψ1pos (Real.sqrt_pos.2 (by norm_num))
  have hsched1 : (run cstar).psi0Sched 1 ≤ 1 / 2 := by
    unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR
    rw [ite_eq_left (by norm_num), Nat.sub_self]
    have hF0 : (run cstar).frakA 0 = 1e5 := by
      unfold TowerData.frakA TowerData.Aflat; rw [hAg0, hnorm]
    rw [hF0]
    have h1 : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2 : 0.45 / Real.sqrt 2 ≤ 0.45 := div_le_self (by norm_num) Real.one_lt_sqrt_two.le
    calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.45 * 1 :=
          mul_le_mul h2 h1 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hP6d : ReducedSystem.SolvesDressedRs ((run cstar).psi0 1) ReducedSystem.Dressing.trivial
      (fun s ↦ (run cstar).tauTilt 0 ((run cstar).ofSlow 0 s) / (run cstar).psi0 1)
        ((run cstar).zOf 0) 0
      ((run cstar).slow 0 ((run cstar).t 1)) := by
    obtain ⟨hcont, hder⟩ := (hF4 cstar).1
    refine ⟨hcont, fun s hs ↦ ?_⟩
    have hslow : (run cstar).slow 0 ((run cstar).t 1) =
        (run cstar).varpiS 0 * ((run cstar).t 1 - (run cstar).manStart 1) := by
      rfl
    have hu : (run cstar).ofSlow 0 s ∈ Icc 0 ((run cstar).t 1) := by
      unfold TowerData.ofSlow
      have hs1 : 0 ≤ s / (run cstar).varpiS 0 := div_nonneg hs.1.le hϖ.le
      have hs2 : s / (run cstar).varpiS 0 ≤ (run cstar).t 1 - (run cstar).manStart 1 := by
        rw [div_le_iff₀ hϖ]; rw [hslow] at hs; linarith [hs.2]
      constructor <;> linarith
    have hbnd := ((hF2 cstar ((run cstar).t 1) ⟨h0t1, le_rfl⟩).1 _ hu).2.1
    have htilt : (run cstar).tauTilt 0 ((run cstar).ofSlow 0 s) =
        (run cstar).ψ ((run cstar).ofSlow 0 s) := by
      apply chain_closed_aux_base_tilt
      obtain ⟨hl, hr⟩ := abs_le.1 hbnd
      constructor <;> linarith [Real.pi_gt_three]
    simp only [htilt]
    exact hder s hs
  have hgauge : 2 * CR' ≤ ((run cstar).P 1).gauge (Cg (1 / 80)) := by
    have hN1 : (run cstar).N 1 = ((run cstar).P 1).N := by simp [TowerData.N]
    unfold LayerParams.gauge
    rw [← hN1]
    have hlog1 : 1 ≤ Real.log ((run cstar).N 1) := by linarith
    calc 2 * CR' ≤ 4e7 := by linarith
      _ ≤ Real.log ((run cstar).N 1) := h4e7
      _ = Real.log ((run cstar).N 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log ((run cstar).N 1) ^ Cg (1 / 80) := Real.rpow_le_rpow_of_exponent_le hlog1 hCg1
  have hAb : (run cstar).Abandoned 0 ((run cstar).t 1) ((run cstar).t 1) := by
    refine ⟨fun u hu ↦ ?_⟩
    have hu1 : u = (run cstar).t 1 := le_antisymm hu.2 hu.1
    rw [hu1]
    obtain ⟨hv, hrpos⟩ := hS9
    set r := (run cstar).xiN 1 ((run cstar).t 1) 1 with hr
    have h0 : (run cstar).xiN 1 ((run cstar).t 1) 0 = 0 := by rw [hv]; simp [e]
    have hz1 : (run cstar).zc 1 ((run cstar).t 1) = (r : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [TowerData.zc, h0, ← hr]
    have htd : (run cstar).tauTilt 0 ((run cstar).t 1) = (run cstar).delta 0 ((run cstar).t 1) := by
      unfold TowerData.tauTilt TowerData.delta
      rw [hz1, map_mul, Complex.conj_ofReal,
        show (run cstar).zc 0 ((run cstar).t 1) * ((r : ℂ) * (starRingEnd ℂ) Complex.I) =
          ((run cstar).zc 0 ((run cstar).t 1) * (starRingEnd ℂ) Complex.I) * (r : ℂ) by ring,
        Complex.arg_mul_real hrpos]
    rw [htd]
    obtain ⟨hd1, hd2⟩ := hS3
    change 0 ≤ _ ∧ _ ≤ 0.312 * (run cstar).psi0 1
    constructor <;> linarith only [hd1, hd2]
  obtain ⟨hchild, hpde, habs, hjets, h139', hfree, hsmall⟩ :=
    hbuilt Cg Cε hC₁' hCε Nrow ⟨hrows.1, hrows.2⟩ htaylor L hL (run cstar)
    cstar hbaseT hB hβ hsr hS1 hS7 hS4 hS5 hlam CR' hCR'0 hgauge hH1 hH2 hIL tv htv hRhat hmono
      hgrowth hvel hL0 hAb hNthr4 hNrowN
    hNabs hNexp hNA hNL
  have hDfn : TowerData.landingFn flatScheme 0 (fun _ ↦ run cstar) cstar.D = 0 := by cas
  obtain ⟨hstate, hself, hrho, hesc⟩ :=
    base_state κ hκ hκ' Pr Cg NStar L hL (run cstar) cstar hbaseT hB hβ hsr
    ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩ hDfn (hF3 cstar) hpde hvel hL0 hexc hS9 hNA hNbig
  exact ⟨run cstar, hB, hstate, hchild, hself, habs, hjets, by rw [hβ]; exact hN, h139', hrho,
      hfree, hsmall, hS6, hesc,
    hP6a, hP6b, hP6c, hP6d⟩

end Tower
end BoussinesqBlowup
