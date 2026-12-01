/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.SlowBounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStep.LogAmplitude

/-!
# The fan step and the fan induction

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_step_aux_tilt_diff`: Weighted bounds on the difference of the cross shears read in the frames
  of two layers.
* `fan_step_aux_extend`: Bounds for all orders up to `a` and one for `a + 1` give one constant for
  all orders up to `a + 1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- Weighted bounds on the difference of the cross shears read in the frames of two layers. -/
theorem fan_step_aux_tilt_diff (T : TowerData κ Pr) (k l l' : ℕ) (Ω : ℝ → ℝ) {a' b' : ℝ}
    (hab : a' < b') (a : ℕ)
    {K Pl P' SΩ e₀ N : ℝ} {W : ℕ → ℝ} (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0) (hPl : 0 ≤ Pl)
    (hPlP : Pl ≤ P')
    (hPN : P' ≤ N) (hS : 0 ≤ SΩ)
    (hnek : ∀ y ∈ Icc a' b', T.xiN k y ≠ 0) (hnel : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0)
    (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτkC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b'))
    (hτlC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b')) (hΩ'C : ContDiffOn ℝ ∞ (Ω) (Icc a' b'))
    (hE'C : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (Icc a' b'))
    (hτk : Kit.Weight.Bdd Pl W a (T.tauTilt k) (Icc a' b'))
    (hτl : Kit.Weight.Bdd Pl W a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd P' W a (T.tauTilt l') (Icc a' b'))
    (hΩ' : Kit.Weight.Bdd SΩ W a (Ω) (Icc a' b'))
    (hE' : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W a
      (fun s ↦ inner ℝ (e i) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e j)))
        (Icc a' b')) :
    Kit.Weight.Bdd (8 * 4 ^ a * K ^ 2 * ((4 * N + 1) * (2 ^ a * K * ((4 * N) ^ 2 + 1) + 1) ^ a) ^
      2 * (4 * N + 1) *
        Pl * (SΩ * P' + e₀)) W a
      (fun s ↦ inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
        inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
          (Icc a' b') := by
  have hK := hW.K_pos
  have hP' : 0 ≤ P' := hPl.trans hPlP
  have hN0 : 0 ≤ N := hP'.trans hPN
  have hUJ := uniqueDiffOn_Icc hab
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    norm_cast; exact le_top
  obtain ⟨cS, hcS⟩ : ∃ cS : ℝ, cS = (4 * N + 1) * (2 ^ a * K * ((4 * N) ^ 2 + 1) + 1) ^ a :=
    ⟨_, rfl⟩
  have hcore1 : (1 : ℝ) ≤ (2 ^ a * K * ((4 * N) ^ 2 + 1) + 1) ^ a :=
    one_le_pow₀
      (by nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hK.le)
           (by positivity : (0 : ℝ) ≤ (4 * N) ^ 2 + 1)])
  have hcS1 : 1 ≤ cS := by rw [hcS]; nlinarith
  have hcS0 : 0 ≤ cS := by linarith
  have hcmono : ∀ F, 0 ≤ F → F ≤ 4 * N → (F + 1) * (2 ^ a * K * (F ^ 2 + 1) + 1) ^ a ≤ cS :=
    fun F hF hF4 ↦ by
    rw [hcS]; exact fan_kit_aux_cmono a hK.le hF hF4
  have hDmC : ContDiffOn ℝ ∞ (fun y ↦ T.tauTilt k y - T.tauTilt l y) (Icc a' b') := hτkC.sub hτlC
  have hDpC : ContDiffOn ℝ ∞ (fun y ↦ T.tauTilt k y + T.tauTilt l y) (Icc a' b') := hτkC.add hτlC
  have hDm : Kit.Weight.Bdd (2 * Pl) W a (fun y ↦ T.tauTilt k y - T.tauTilt l y) (Icc a' b') := by
    intro m hm y hy
    rw [fan_kit_aux_dsub hy hUJ ((hτkC.contDiffWithinAt hy).of_le (le_top' m))
        ((hτlC.contDiffWithinAt hy).of_le (le_top' m))]
    calc _ ≤ |iteratedDerivWithin m (T.tauTilt k) (Icc a' b') y| +
          |iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y| := abs_sub _ _
      _ ≤ Pl * W m + Pl * W m := add_le_add (hτk m hm y hy) (hτl m hm y hy)
      _ = 2 * Pl * W m := by ring
  have hDp : Kit.Weight.Bdd (2 * Pl) W a (fun y ↦ T.tauTilt k y + T.tauTilt l y) (Icc a' b') := by
    intro m hm y hy
    rw [iteratedDerivWithin_fun_add hy hUJ ((hτkC.contDiffWithinAt hy).of_le (le_top' m))
        ((hτlC.contDiffWithinAt hy).of_le (le_top' m))]
    calc _ ≤ |iteratedDerivWithin m (T.tauTilt k) (Icc a' b') y| +
          |iteratedDerivWithin m (T.tauTilt l) (Icc a' b') y| := abs_add_le _ _
      _ ≤ Pl * W m + Pl * W m := add_le_add (hτk m hm y hy) (hτl m hm y hy)
      _ = 2 * Pl * W m := by ring
  have h2Pl : 2 * Pl ≤ 4 * N := by linarith
  obtain ⟨hsDm, -⟩ := fan_kit_aux_sincos hab hW hW0 hDmC (by linarith : (0 : ℝ) ≤ 2 * Pl) a hDm
  obtain ⟨hsDp, hcDp⟩ := fan_kit_aux_sincos hab hW hW0 hDpC (by linarith : (0 : ℝ) ≤ 2 * Pl) a hDp
  have hc1 := hcmono (2 * Pl) (by linarith) h2Pl
  have hsD : Kit.Weight.Bdd (2 * Pl * cS) W a (fun y ↦
      Real.sin (T.tauTilt k y - T.tauTilt l y)) (Icc a' b') :=
    fun m hm y hy ↦ (hsDm m hm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc1 (by linarith)) (hW.pos m).le)
  have h5N : 2 * Pl * ((2 * Pl + 1) * (2 ^ a * K * ((2 * Pl) ^ 2 + 1) + 1) ^ a) ≤ (4 * N + 1) * cS ∧
      (2 * Pl + 1) * (2 ^ a * K * ((2 * Pl) ^ 2 + 1) + 1) ^ a ≤ (4 * N + 1) * cS := by
    constructor
    · calc _ ≤ 4 * N * cS := mul_le_mul h2Pl hc1 (by positivity) (by positivity)
        _ ≤ (4 * N + 1) * cS := by nlinarith
    · exact hc1.trans (by nlinarith [mul_nonneg hN0 hcS0])
  have hcP : Kit.Weight.Bdd ((4 * N + 1) * cS) W a (fun y ↦
      Real.cos (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    fun m hm y hy ↦ (hcDp m hm y hy).trans (mul_le_mul_of_nonneg_right h5N.2 (hW.pos m).le)
  have hsP : Kit.Weight.Bdd ((4 * N + 1) * cS) W a (fun y ↦
      Real.sin (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    fun m hm y hy ↦ (hsDp m hm y hy).trans (mul_le_mul_of_nonneg_right h5N.1 (hW.pos m).le)
  have hsDC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt k y - T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hDmC
  have hcPC : ContDiffOn ℝ ∞ (fun y ↦ Real.cos (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hDpC
  have hsPC : ContDiffOn ℝ ∞ (fun y ↦ Real.sin (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hDpC
  have hEC : ∀ i j : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (e i) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e j)))
        (Icc a' b') := by
    intro i j
    have h :=
      (((innerSL ℝ (e i : R2)).comp
          (ContinuousLinearMap.apply ℝ R2 (e j))).contDiff.comp_contDiffOn hE'C)
    exact h.congr fun s _ ↦ by simp
  obtain ⟨E00, hE00⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 0) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 0)) := ⟨_, rfl⟩
  obtain ⟨E01, hE01⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 0) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 1)) := ⟨_, rfl⟩
  obtain ⟨E10, hE10⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 1) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 0)) := ⟨_, rfl⟩
  obtain ⟨E11, hE11⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      inner ℝ (e 1) ((Reg.siteD T l' s - Ω s • Layer.shearCLM (T.xi l' s)) (e 1)) := ⟨_, rfl⟩
  have hE00C : ContDiffOn ℝ ∞ E00 (Icc a' b') := by rw [hE00]; exact hEC 0 0
  have hE01C : ContDiffOn ℝ ∞ E01 (Icc a' b') := by rw [hE01]; exact hEC 0 1
  have hE10C : ContDiffOn ℝ ∞ E10 (Icc a' b') := by rw [hE10]; exact hEC 1 0
  have hE11C : ContDiffOn ℝ ∞ E11 (Icc a' b') := by rw [hE11]; exact hEC 1 1
  have hE00B : Kit.Weight.Bdd e₀ W a E00 (Icc a' b') := by rw [hE00]; exact hE' 0 0
  have hE01B : Kit.Weight.Bdd e₀ W a E01 (Icc a' b') := by rw [hE01]; exact hE' 0 1
  have hE10B : Kit.Weight.Bdd e₀ W a E10 (Icc a' b') := by rw [hE10]; exact hE' 1 0
  have hE11B : Kit.Weight.Bdd e₀ W a E11 (Icc a' b') := by rw [hE11]; exact hE' 1 1
  have hdC : ContDiffOn ℝ ∞ (fun s ↦ (E00 s - E11 s) / 2) (Icc a' b') :=
    (hE00C.sub hE11C).div_const _
  have hsC : ContDiffOn ℝ ∞ (fun s ↦ (E01 s + E10 s) / 2) (Icc a' b') :=
    (hE01C.add hE10C).div_const _
  have hdB : Kit.Weight.Bdd e₀ W a (fun s ↦ (E00 s - E11 s) / 2) (Icc a' b') := by
    intro m hm y hy
    have hdiv : (fun s ↦ (E00 s - E11 s) / 2) = fun s ↦
        (1/2 : ℝ) * (E00 s - E11 s) := by funext s; ring
    rw [hdiv, iteratedDerivWithin_const_mul hy hUJ _
        (((hE00C.sub hE11C).contDiffWithinAt hy).of_le (le_top' m)),
      fan_kit_aux_dsub hy hUJ ((hE00C.contDiffWithinAt hy).of_le (le_top' m))
        ((hE11C.contDiffWithinAt hy).of_le (le_top' m)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    calc _ ≤ (1/2 : ℝ) * (e₀ * W m + e₀ * W m) :=
          mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hE00B m hm y hy) (hE11B m hm y hy))) (by norm_num)
      _ = e₀ * W m := by ring
  have hsB : Kit.Weight.Bdd e₀ W a (fun s ↦ (E01 s + E10 s) / 2) (Icc a' b') := by
    intro m hm y hy
    have hdiv : (fun s ↦ (E01 s + E10 s) / 2) = fun s ↦
        (1/2 : ℝ) * (E01 s + E10 s) := by funext s; ring
    rw [hdiv, iteratedDerivWithin_const_mul hy hUJ _
        (((hE01C.add hE10C).contDiffWithinAt hy).of_le (le_top' m)),
      iteratedDerivWithin_fun_add hy hUJ ((hE01C.contDiffWithinAt hy).of_le (le_top' m))
        ((hE10C.contDiffWithinAt hy).of_le (le_top' m)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    calc _ ≤ (1/2 : ℝ) * (e₀ * W m + e₀ * W m) :=
          mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add (hE01B m hm y hy) (hE10B m hm y hy))) (by norm_num)
      _ = e₀ * W m := by ring
  have hQC : ContDiffOn ℝ ∞ (fun y ↦
      2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') :=
    (contDiffOn_const.mul hτ'C).sub hDpC
  have hQ : Kit.Weight.Bdd (4 * P') W a (fun y ↦
      2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y)) (Icc a' b') := by
    intro m hm y hy
    rw [fan_kit_aux_dsub hy hUJ
        (((contDiffOn_const.mul hτ'C).contDiffWithinAt hy).of_le (le_top' m))
      ((hDpC.contDiffWithinAt hy).of_le (le_top' m)),
      iteratedDerivWithin_const_mul hy hUJ _ ((hτ'C.contDiffWithinAt hy).of_le (le_top' m))]
    calc _ ≤ |2 * iteratedDerivWithin m (T.tauTilt l') (Icc a' b') y| +
          |iteratedDerivWithin m (fun y ↦ T.tauTilt k y + T.tauTilt l y) (Icc a' b') y| :=
            abs_sub _ _
      _ ≤ 2 * (P' * W m) + 2 * Pl * W m := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hτ' m hm y hy) (by norm_num)) (hDp m hm y hy)
      _ ≤ 4 * P' * W m := by nlinarith [mul_le_mul_of_nonneg_right hPlP (hW.pos m).le]
  have h4P : 4 * P' ≤ 4 * N := by linarith
  obtain ⟨hsQ0, -⟩ := fan_kit_aux_sincos hab hW hW0 hQC (by linarith : (0 : ℝ) ≤ 4 * P') a hQ
  have hsQ : Kit.Weight.Bdd (4 * P' * cS) W a
      (fun y ↦ Real.sin (2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y))) (Icc a' b') :=
    fun m hm y hy ↦ (hsQ0 m hm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcmono _ (by linarith) h4P) (by linarith)) (hW.pos m).le)
  have hsQC : ContDiffOn ℝ ∞ (fun y ↦
      Real.sin (2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y))) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hQC
  have hP1 := Kit.Weight.Bdd.mul hab hW (hdC.of_le (le_top' a)) (hcPC.of_le (le_top' a)) hdB hcP
  have hP2 := Kit.Weight.Bdd.mul hab hW (hsC.of_le (le_top' a)) (hsPC.of_le (le_top' a)) hsB hsP
  have hP3 := Kit.Weight.Bdd.mul hab hW (hΩ'C.of_le (le_top' a)) (hsQC.of_le (le_top' a)) hΩ' hsQ
  have h12C := (hdC.mul hcPC).add (hsC.mul hsPC)
  have hP12 := Kit.Weight.Bdd.add hab ((hdC.mul hcPC).of_le (le_top' a))
      ((hsC.mul hsPC).of_le (le_top' a)) hP1 hP2
  have hP12' := Kit.Weight.Bdd.const_mul hab 2 (h12C.of_le (le_top' a)) hP12
  have hbrC := ((contDiffOn_const (c := (2 : ℝ))).mul h12C).add (hΩ'C.mul hsQC)
  have hbr :=
    Kit.Weight.Bdd.add hab (((contDiffOn_const (c := (2 : ℝ))).mul h12C).of_le (le_top' a))
      ((hΩ'C.mul hsQC).of_le (le_top' a)) hP12' hP3
  have hbrsize : |(2 : ℝ)| * (2 ^ a * K * e₀ * ((4 * N + 1) * cS) +
      2 ^ a * K * e₀ * ((4 * N + 1) * cS)) +
      2 ^ a * K * SΩ * (4 * P' * cS) ≤ 4 * 2 ^ a * K * cS * (4 * N + 1) * (SΩ * P' + e₀) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx : 0 ≤ 2 ^ a * K * cS * SΩ * P' := by positivity
    nlinarith [hx]
  have hbr' : Kit.Weight.Bdd (4 * 2 ^ a * K * cS * (4 * N + 1) * (SΩ * P' + e₀)) W a
      _ (Icc a' b') :=
    fun m hm y hy ↦ (hbr m hm y hy).trans (mul_le_mul_of_nonneg_right hbrsize (hW.pos m).le)
  have hprod := Kit.Weight.Bdd.mul hab hW (hsDC.of_le (le_top' a)) (hbrC.of_le (le_top' a)) hsD hbr'
  have h2a : (2 : ℝ) ^ a * 2 ^ a = 4 ^ a := by rw [← mul_pow]; norm_num
  have hprodsize : 2 ^ a * K * (2 * Pl * cS) * (4 * 2 ^ a * K * cS * (4 * N + 1) * (SΩ * P' + e₀)) =
      8 * 4 ^ a * K ^ 2 * cS ^ 2 * (4 * N + 1) * Pl * (SΩ * P' + e₀) := by rw [← h2a]; ring
  intro m hm y hy
  have heq : Set.EqOn (fun s ↦
      inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) -
        inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN l s)))))
      (fun y ↦ Real.sin (T.tauTilt k y - T.tauTilt l y) *
        (2 * ((fun s ↦ (E00 s - E11 s) / 2) y * Real.cos (T.tauTilt k y + T.tauTilt l y) +
            (fun s ↦ (E01 s + E10 s) / 2) y * Real.sin (T.tauTilt k y + T.tauTilt l y)) +
          Ω y * Real.sin (2 * T.tauTilt l' y - (T.tauTilt k y + T.tauTilt l y)))) (Icc a' b') := by
    intro z hz
    have hk0 := hnek z hz
    have hl0 := hnel z hz
    have hl'0 := hne' z hz
    have hsplit : ∀ v w : R2, inner ℝ v ((Reg.siteD T l' z) w) =
        inner ℝ v ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) w) +
          Ω z * inner ℝ v (Layer.shearCLM (T.xi l' z) w) := by
      intro v w
      rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right]; ring
    obtain ⟨-, hk2, -, hk4, -⟩ :=
      fan_frame T k l' z hk0 hl'0 (Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z))
    obtain ⟨-, hl2, -, hl4, -⟩ :=
      fan_frame T l l' z hl0 hl'0 (Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z))
    simp only
    rw [hsplit, hsplit, hk2, hl2, hk4, hl4, hE00, hE01, hE10, hE11]
    have key := fan_kit_aux_trig_cancel
      ((inner ℝ (e 0) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 1)) -
        inner ℝ (e 1) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 0))) / 2)
      ((inner ℝ (e 0) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 0)) -
        inner ℝ (e 1) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 1))) / 2)
      ((inner ℝ (e 0) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 1)) +
        inner ℝ (e 1) ((Reg.siteD T l' z - Ω z • Layer.shearCLM (T.xi l' z)) (e 0))) / 2)
      (Ω z) (T.tauTilt k z) (T.tauTilt l z) (T.tauTilt l' z)
    linarith [key]
  rw [iteratedDerivWithin_congr heq hy]
  have h := hprod m hm y hy
  rw [hprodsize] at h
  exact h.trans (le_of_eq (by subst hcS; ring))

/-- Bounds for all orders up to `a` and one for `a + 1` give one constant for all orders up to
`a + 1`. -/
theorem fan_step_aux_extend {a : ℕ} (P : ℕ → ℝ → Prop) (hmono : ∀ i C C', C ≤ C' → P i C → P i C')
    (hold : ∃ C, ∀ i ≤ a, P i C) (hnew : ∃ C, P (a + 1) C) : ∃ C, ∀ i ≤ a + 1, P i C := by
  obtain ⟨C, hC⟩ := hold
  obtain ⟨C', hC'⟩ := hnew
  refine ⟨max C C', fun i hi ↦ ?_⟩
  rcases Nat.lt_or_ge i (a + 1) with h | h
  · exact hmono i C _ (le_max_left _ _) (hC i (by omega))
  · have : i = a + 1 := by omega
    subst this; exact hmono _ C' _ (le_max_right _ _) hC'

end SolutionConstruction
end BoussinesqBlowup
