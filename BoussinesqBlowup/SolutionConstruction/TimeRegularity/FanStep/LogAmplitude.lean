/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors
import CAS.CEGA
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati

/-!
# The fan step for the strain and the log gradient sizes

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_step_logA_aux_bddSub`: Weighted bounds pass to differences.
* `fan_step_logA_aux_aflat_sum`: The older flat values sum to at most twice the last one.
* `fan_step_logA_aux_perp_inner`: Pairings with the unit perpendicular of layer `l` in terms of the
  tilts.
* `fan_step_logA_aux_feed_eq`: The feed term of the log gradient rate written with the background
  gradient across the wave.
* `fan_step_logA_aux_Arow`: Weighted bounds on a function and its reciprocal from bounds on its log
  derivatives and a window.
* `fan_step_logA_aux_theta_xi0`: `Theta 0 · xi 0 = -Agrad 0 ξ̂_0`.
* `fan_step_logA_aux_feedTerm`: Weighted bounds on the feed term from an older layer's site
  temperature gradient.
* `fan_step_logA_aux_Gi`: Weighted bounds on the coordinates of the site temperature gradient
  errors.
* `fan_step_logA_aux_strainTerm`: Weighted bounds on the strain term `⟨ξ̂, D ξ̂⟩` of the log
  gradient rate.
* `fan_step_logA_aux_feedSize`: The size arithmetic of the feed term.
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

/-- Weighted bounds pass to differences. -/
theorem fan_step_logA_aux_bddSub {F G : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (hF : Kit.Weight.Bdd F W n f (Icc a b)) (hG : Kit.Weight.Bdd G W n g (Icc a b)) :
    Kit.Weight.Bdd (F + G) W n (fun x ↦ f x - g x) (Icc a b) := by
  intro m hm x hx
  rw [fan_kit_aux_dsub hx (uniqueDiffOn_Icc hab) ((hf.of_le (by exact_mod_cast le_top)) x hx)
    ((hg.of_le (by exact_mod_cast le_top)) x hx), add_mul]
  exact (abs_sub _ _).trans (add_le_add (hF m hm x hx) (hG m hm x hx))

/-- The older flat values sum to at most twice the last one. -/
theorem fan_step_logA_aux_aflat_sum (T : TowerData κ Pr) (hA0 : 0 ≤ T.Aflat 0)
    (hrec : ∀ m, 1 ≤ m → T.Aflat m = T.rho m * T.Aflat (m - 1))
    (hrho : ∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.rho m) :
    ∀ l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.Aflat l' ≤ 2 * T.Aflat (l - 1) := by
  have hApos : ∀ m, 0 ≤ T.Aflat m := by
    intro m
    induction m with
    | zero => exact hA0
    | succ m ih =>
        rw [hrec (m + 1) (by omega),
          show m + 1 - 1 = m by omega]; exact mul_nonneg (by linarith [hrho (m + 1) (by omega)]) ih
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; simp; linarith [hApos 0]
    · rw [Finset.sum_range_succ, show l + 1 - 1 = l by omega]
      have h1 := ih hpos
      have h2 : T.Aflat (l - 1) ≤ T.Aflat l / 1e10 := by
        rw [hrec l hpos, le_div_iff₀ (by norm_num)]
        nlinarith [hrho l hpos, hApos (l - 1)]
      have := hApos l
      linarith

/-- Pairings with the unit perpendicular of layer `l` in terms of the tilts. -/
theorem fan_step_logA_aux_perp_inner (T : TowerData κ Pr) (l l' : ℕ) (u : ℝ) (h0 : T.xiN l u ≠ 0)
    (h0' : T.xiN l' u ≠ 0) :
    (∀ v : R2, inner ℝ (perp (unitVec (T.xiN l u))) v =
      -(Real.cos (T.tauTilt l u)) * inner ℝ (e 0) v + -(Real.sin (T.tauTilt l u)) *
        inner ℝ (e 1) v) ∧
    inner ℝ (perp (unitVec (T.xiN l u))) (unitVec (T.xiN l' u)) =
      Real.sin (T.tauTilt l' u - T.tauTilt l u) := by
  have hu := (fan_frame T l l u h0 h0 0).1
  have hu' := (fan_frame T l' l' u h0' h0' 0).1
  have hp : perp (unitVec (T.xiN l u)) = (-(Real.cos (T.tauTilt l u))) • e 0 +
      (-(Real.sin (T.tauTilt l u))) • e 1 := by
    rw [hu]; ext j; fin_cases j <;> simp [perp, e]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [hp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  · rw [hp, hu', inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_right,
        inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp [e, EuclideanSpace.inner_single_left, Real.sin_sub]
    ring

/-- The feed term of the log gradient rate written with the background gradient across the wave. -/
theorem fan_step_logA_aux_feed_eq (T : TowerData κ Pr) (l : ℕ) (u : ℝ) (hA4 : T.Aflat4 l ≠ 0)
    (hne : T.xiN l u ≠ 0) (hΘ : T.Theta l u < 0) :
    T.aGen l u * T.Aflat4 l * T.Omega l u / (T.N l * T.Theta l u) =
      T.Omega l u / T.Agrad l u * inner ℝ (perp (unitVec (T.xiN l u))) (T.Glt l u) := by
  have hN : 0 < T.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T l
  have hA : T.Agrad l u = -(T.Theta l u) * (T.N l * ‖T.xiN l u‖) := by
    unfold TowerData.Agrad TowerData.xi
    rw [abs_of_neg hΘ, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  have hp : perp (unitVec (T.xiN l u)) = (1 / ‖T.xiN l u‖) • perp (T.xiN l u) := by
    ext j; fin_cases j <;> simp [perp, unitVec, e]
  rw [hp, real_inner_smul_left, hA]
  have hΘ' : T.Theta l u ≠ 0 := hΘ.ne
  unfold TowerData.aGen
  field_simp

/-- Weighted bounds on a function and its reciprocal from bounds on its log derivatives and a
window. -/
theorem fan_step_logA_aux_Arow {K H lo hi : ℝ} {W : ℕ → ℝ} {A : ℝ → ℝ} {a' b' : ℝ} (hab : a' < b')
    (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    (hAC : ContDiffOn ℝ ∞ A (Icc a' b')) (hlo : 0 < lo)
    (hwin : ∀ x ∈ Icc a' b', lo ≤ A x ∧ A x ≤ hi) (hH : 0 ≤ H) (n : ℕ)
    (hrows : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b')) (Icc a' b') y| ≤
          H * W (m + 1)) :
    Kit.Weight.Bdd (hi * (2 ^ n * K * H + 1) ^ n) W n A (Icc a' b') ∧
    Kit.Weight.Bdd (lo⁻¹ * (2 ^ n * K * H + 1) ^ n) W n (fun x ↦ (A x)⁻¹) (Icc a' b') := by
  have hU := uniqueDiffOn_Icc hab
  have hpos : ∀ x ∈ Icc a' b', 0 < A x := fun x hx ↦ hlo.trans_le (hwin x hx).1
  have hlogC : ContDiffOn ℝ ∞ (fun x ↦ Real.log (A x)) (Icc a' b') :=
    hAC.log fun x hx ↦ (hpos x hx).ne'
  have hhC : ContDiffOn ℝ ∞ (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b')) (Icc a' b') :=
    hlogC.derivWithin hU (by simp)
  have hder : ∀ x ∈ Icc a' b', HasDerivWithinAt (fun x ↦ Real.log (A x))
      (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x) (Icc a' b') x :=
    fun x hx ↦ ((hlogC x hx).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hA : ∀ x ∈ Icc a' b', HasDerivWithinAt A
      (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x * A x) (Icc a' b') x := by
    intro x hx
    have h := (hder x hx).exp
    have heq : ∀ y ∈ Icc a' b', Real.exp (Real.log (A y)) = A y :=
      fun y hy ↦ Real.exp_log (hpos y hy)
    have h' := h.congr (fun y hy ↦ (heq y hy).symm) (heq x hx).symm
    rw [heq x hx] at h'
    simpa [mul_comm] using h'
  have hAinv : ∀ x ∈ Icc a' b', HasDerivWithinAt (fun x ↦ (A x)⁻¹)
      ((-derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x) * (A x)⁻¹) (Icc a' b') x := by
    intro x hx
    have h := (hA x hx).inv (hpos x hx).ne'
    have hAx : A x ≠ 0 := (hpos x hx).ne'
    have heq : -(derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x * A x) / A x ^ 2 =
        (-derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x) * (A x)⁻¹ := by grind
    rw [heq] at h; exact h
  have hinvC : ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) (Icc a' b') := hAC.inv fun x hx ↦ (hpos x hx).ne'
  have h0A : ∀ x ∈ Icc a' b', |A x| ≤ hi * W 0 := by
    intro x hx
    rw [abs_of_pos (hpos x hx)]
    have hhi : 0 ≤ hi := (hpos x hx).le.trans (hwin x hx).2
    nlinarith [(hwin x hx).2]
  have h0inv : ∀ x ∈ Icc a' b', |(A x)⁻¹| ≤ lo⁻¹ * W 0 := by
    intro x hx
    rw [abs_of_pos (inv_pos.2 (hpos x hx))]
    have h1 : (A x)⁻¹ ≤ lo⁻¹ := by rw [inv_le_inv₀ (hpos x hx) hlo]; exact (hwin x hx).1
    have h2 : 0 ≤ lo⁻¹ := (inv_pos.2 hlo).le
    nlinarith
  have hrows' : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun x ↦ -derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x)
          (Icc a' b') y| ≤ H * W (m + 1) := by
    intro m hm y hy
    rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hrows m hm y hy
  exact ⟨fan_kit_aux_ode hab hW hAC hhC hA hH h0A n hrows,
    fan_kit_aux_ode hab hW hinvC hhC.neg hAinv hH h0inv n hrows'⟩

/-- `Theta 0 · xi 0 = -Agrad 0 ξ̂_0`. -/
theorem fan_step_logA_aux_theta_xi0 (T : TowerData κ Pr) (y : ℝ) :
    T.Theta 0 y • T.xi 0 y = -(T.Agrad 0 y) • unitVec (T.xiN 0 y) := by
  obtain ⟨hn, hΘ, hA, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y
  have hN : 0 < T.N 0 := TowerEstimates.TowerData.amp_ode_aux_N_pos T 0
  have hN0 : T.N 0 = T.base.N0 := by simp [TowerData.N]
  rw [hΘ, hA, show T.xi 0 y = T.N 0 • T.xiN 0 y from rfl, unitVec, hn, hN0, smul_smul, smul_smul]
  congr 1
  rw [hN0] at hN
  field_simp

/-- Weighted bounds on the feed term from an older layer's site temperature gradient. -/
theorem fan_step_logA_aux_feedTerm (T : TowerData κ Pr) (l l' k a : ℕ) {a' b' M S1 S2 Al G : ℝ}
    (hab : a' < b')
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan l k i)) (hW0 : 1 ≤ T.Ufan l k 0) (hM0 : 0 ≤ M)
    (hne : ∀ s ∈ Icc a' b', T.xiN l s ≠ 0) (hne' : ∀ s ∈ Icc a' b', T.xiN l' s ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hAC : ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b'))
    (hθξ : ∀ s ∈ Icc a' b', T.Theta l' s • T.xi l' s = -(T.Agrad l' s) • unitVec (T.xiN l' s))
    (hψ1 : T.psi0 (l' + 1) ≤ 1) (hψ0 : 0 ≤ T.psi0 (l' + 1))
    (hS2 : S2 = (2 * M + 1) * (2 ^ a * M * ((2 * M) ^ 2 + 1) + 1) ^ a)
    (hτl : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l) (Icc a' b'))
    (hτl' : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a
      (T.tauTilt l') (Icc a' b'))
    (hAl' : Kit.Weight.Bdd Al (fun i ↦ T.Ufan l k i) a (T.Agrad l') (Icc a' b'))
    (hcosl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.cos (T.tauTilt l x)) (Icc a' b'))
    (hsinl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.sin (T.tauTilt l x)) (Icc a' b'))
    (hGi : ∀ i : Fin 2, Kit.Weight.Bdd G (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b')) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') ∧
    Kit.Weight.Bdd (2 ^ a * M * Al * (2 * M * S2) + 2 * (2 ^ a * M * (M * S1) * G))
      (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') := by
  have hGiC : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    fun i ↦ contDiffOn_const.inner ℝ hEC
  have hcoslC : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (T.tauTilt l x)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hsinlC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (T.tauTilt l x)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hτd : Kit.Weight.Bdd (2 * (M * T.psi0 (l' + 1))) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.tauTilt l' s - T.tauTilt l s) (Icc a' b') :=
    (fan_step_logA_aux_bddSub hab hτ'C hτC hτl' hτl).mono le_rfl (le_of_eq (by ring)) hW
  have hτdC : ContDiffOn ℝ ∞ (fun s ↦ T.tauTilt l' s - T.tauTilt l s) (Icc a' b') := hτ'C.sub hτC
  have hF0 : 0 ≤ 2 * (M * T.psi0 (l' + 1)) := by have := mul_nonneg hM0 hψ0; linarith
  have hsind := (fan_kit_aux_sincos hab hW hW0 hτdC hF0 a hτd).1
  have hF2 : 2 * (M * T.psi0 (l' + 1)) ≤ 2 * M := by nlinarith
  have hSd : (2 * (M * T.psi0 (l' + 1)) + 1) *
      (2 ^ a * M * ((2 * (M * T.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ a ≤ S2 := by
    rw [hS2]; exact fan_kit_aux_cmono a hM0 hF0 hF2
  have hSd0 : 0 ≤ (2 * (M * T.psi0 (l' + 1)) + 1) *
      (2 ^ a * M * ((2 * (M * T.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ a := by
    positivity
  have hsin : Kit.Weight.Bdd (2 * M * S2) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.sin (T.tauTilt l' s - T.tauTilt l s)) (Icc a' b') :=
    hsind.mono le_rfl (mul_le_mul hF2 hSd hSd0 (by linarith)) hW
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.tauTilt l' s - T.tauTilt l s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτdC
  have hAsin : Kit.Weight.Bdd (2 ^ a * M * Al * (2 * M * S2)) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hAC.of_le (by exact_mod_cast le_top))
      (hsinC.of_le (by exact_mod_cast le_top)) hAl' hsin
  have hcG : Kit.Weight.Bdd (2 ^ a * M * (M * S1) * G) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.cos (T.tauTilt l s) *
        inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hcoslC.of_le (by exact_mod_cast le_top))
      ((hGiC 0).of_le (by exact_mod_cast le_top)) hcosl (hGi 0)
  have hsG : Kit.Weight.Bdd (2 ^ a * M * (M * S1) * G) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.sin (T.tauTilt l s) *
        inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hsinlC.of_le (by exact_mod_cast le_top))
      ((hGiC 1).of_le (by exact_mod_cast le_top)) hsinl (hGi 1)
  have hcGC : ContDiffOn ℝ ∞ (fun s ↦
      Real.cos (T.tauTilt l s) * inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
      (Icc a' b') := hcoslC.mul (hGiC 0)
  have hsGC : ContDiffOn ℝ ∞ (fun s ↦
      Real.sin (T.tauTilt l s) * inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
      (Icc a' b') := hsinlC.mul (hGiC 1)
  have hAsinC : ContDiffOn ℝ ∞ (fun s ↦ T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s))
      (Icc a' b') := hAC.mul hsinC
  have hsum3 := Kit.Weight.Bdd.add hab ((hAsinC.add hcGC).of_le (by exact_mod_cast le_top))
      (hsGC.of_le (by exact_mod_cast le_top))
    (Kit.Weight.Bdd.add hab (hAsinC.of_le (by exact_mod_cast le_top))
      (hcGC.of_le (by exact_mod_cast le_top)) hAsin hcG) hsG
  have hid : ∀ s ∈ Icc a' b', inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s) =
      -((T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s) +
        Real.cos (T.tauTilt l s) * inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) +
        Real.sin (T.tauTilt l s) *
          inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) := by
    intro s hs
    obtain ⟨hpi, hsn⟩ := fan_step_logA_aux_perp_inner T l l' s (hne s hs) (hne' s hs)
    have h2 : inner ℝ (perp (unitVec (T.xiN l s))) (T.Theta l' s • T.xi l' s) =
        -(T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s)) := by
      rw [hθξ s hs, inner_smul_right, hsn]; ring
    have hE : Reg.siteG T l' s = (Reg.siteG T l' s - T.Theta l' s • T.xi l' s) +
        T.Theta l' s • T.xi l' s := by abel
    conv_lhs => rw [hE]
    rw [inner_add_right, hpi (Reg.siteG T l' s - T.Theta l' s • T.xi l' s), h2]
    ring
  refine ⟨((hAsinC.add hcGC).add hsGC).neg.congr fun s hs ↦ by rw [hid s hs], ?_⟩
  exact fan_err_exceptional_aux_G_congr hid
      ((fan_step_slow_aux_bdd_neg hsum3).mono le_rfl (le_of_eq (by ring)) hW)

/-- Weighted bounds on the coordinates of the site temperature gradient errors. -/
theorem fan_step_logA_aux_Gi (T : TowerData κ Pr) (l l' k a : ℕ) {a' b' a₂ b₀ C5 CM Af : ℝ}
    (h₀ : 0 ≤ a₂) (ha : a₂ < a') (hab : a' < b') (hb : b' < b₀) (hAf : 0 ≤ Af)
    (hWpos : ∀ i, 0 < T.Ufan l k i) (hW'pos : ∀ i, 0 < T.Ufan l' k i)
    (hEC₂ : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a₂ b₀))
    (hrow : ∀ i' ≤ a, ∀ z ∈ Icc a' b',
      ‖iteratedDerivWithin i' (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) z‖ ≤
        C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z * T.Ufan l' k i')
    (hA : ∀ z ∈ Icc a' b', 0 ≤ T.Agrad l' z ∧ T.Agrad l' z ≤ 8 * Af)
    (hUm : ∀ i, T.Ufan l' k i ≤ CM * T.Ufan l k i) (hψ2 : T.psi0 (l' + 1) ^ 2 ≤ 1) :
    ∀ i : Fin 2, Kit.Weight.Bdd (8 * |C5| * |CM| * Af) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') := by
  intro i m hm y hy
  have hEC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b') :=
    hEC₂.mono (Icc_subset_Icc ha.le hb.le)
  have hrow' : ∀ i' ≤ a, ∀ z ∈ Icc a' b',
      ‖iteratedDerivWithin i' (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) z‖ ≤
        8 * |C5| * |CM| * Af * T.Ufan l k i' := by
    intro i' hi' z hz
    refine (hrow i' hi' z hz).trans ?_
    obtain ⟨hA0, hA8⟩ := hA z hz
    have hUm' : T.Ufan l' k i' ≤ |CM| * T.Ufan l k i' :=
      (hUm i').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hWpos i').le)
    have h1 : C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z ≤ |C5| * 1 * (8 * Af) :=
      calc C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z ≤ |C5| * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self C5) (sq_nonneg _)) hA0
        _ ≤ |C5| * 1 * (8 * Af) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hψ2 (abs_nonneg _)) hA8 hA0
              (mul_nonneg (abs_nonneg _) zero_le_one)
    calc C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z * T.Ufan l' k i'
        ≤ |C5| * 1 * (8 * Af) * (|CM| * T.Ufan l k i') :=
          mul_le_mul h1 hUm' (hW'pos i').le
            (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) (by linarith))
      _ = 8 * |C5| * |CM| * Af * T.Ufan l k i' := by ring
  have hE := fan_kit_aux_readE hEC₂ h₀ ha hab hb hrow' m hm y hy
  exact (fan_read1_aux_ventry (uniqueDiffOn_Icc hab) hy
      ((hEC y hy).of_le (by exact_mod_cast le_top)) i).trans hE

/-- Weighted bounds on the strain term `⟨ξ̂, D ξ̂⟩` of the log gradient rate. -/
theorem fan_step_logA_aux_strainTerm (T : TowerData κ Pr) (Om : ℝ → ℝ) (Dop : ℝ → (R2 →L[ℝ] R2))
    (l l' k a : ℕ) {a' b' M cE Cσ : ℝ} (hab : a' < b')
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan l k i)) (hW0 : 1 ≤ T.Ufan l k 0) (hM0 : 0 ≤ M)
    (hψ0 : 0 < T.psi0 (l' + 1)) (hψ1 : T.psi0 (l' + 1) ≤ 1) (hσp : 0 < T.sigmaFlat l')
    (hϖ : 0 < T.varpiS l')
    (hCσ : T.sigmaFlat l' * T.psi0 (l' + 1) ≤ |Cσ| * T.varpiS l')
    (hcE : cE = 16 * 4 ^ a * M ^ 2 *
      ((2 * M + 1) ^ 4 * ((2 ^ a * M * (4 * M ^ 2 + 1) + 1) ^ a) ^ 2))
    (hne : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0) (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hΩC : ContDiffOn ℝ ∞ Om (Icc a' b')) (hDC : ContDiffOn ℝ ∞ Dop (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦ Dop s - Om s • Layer.shearCLM (T.xi l' s)) (Icc a' b'))
    (hτ : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l') (Icc a' b'))
    (hΩ : Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan l k i) a Om (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) ((Dop s - Om s • Layer.shearCLM (T.xi l' s)) (e j))) (Icc a' b')) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Dop s) (unitVec (T.xiN l s))))
      (Icc a' b') ∧
    Kit.Weight.Bdd (cE * (M * M * |Cσ| + M) * T.varpiS l') (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Dop s) (unitVec (T.xiN l s)))) (Icc a' b') := by
  have hP0 : 0 ≤ M * T.psi0 (l' + 1) := mul_nonneg hM0 hψ0.le
  have h :=
    (fan_entry_rows T Om Dop l l' hab a hW hW0 hP0 (mul_nonneg hM0 hσp.le)
        (mul_nonneg hP0 hϖ.le) hne hne'
    hτC hτ'C hΩC hEC hτ hτ' hΩ hE).2.1
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN l s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.tauTilt l s)) • e 0 + Real.cos (T.tauTilt l s) • e 1 : R2)) (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const))
    exact h.congr fun s hs ↦ (fan_frame T l l s (hne s hs) (hne s hs) 0).1
  refine ⟨huC.inner ℝ (hDC.clm_apply huC), h.mono le_rfl ?_ hW⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hPM : M * T.psi0 (l' + 1) ≤ M := by nlinarith
  have hc_le : 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
      ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
    rw [hcE]
    gcongr
  have hsize : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l' ≤
      (M * M * |Cσ| + M) * T.varpiS l' := by nlinarith
  calc 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) *
        (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l')
      ≤ cE * ((M * M * |Cσ| + M) * T.varpiS l') :=
        mul_le_mul hc_le hsize (add_nonneg (mul_nonneg (mul_nonneg hM0 hσp.le) hP0)
          (mul_nonneg hP0 hϖ.le)) hcE0
    _ = cE * (M * M * |Cσ| + M) * T.varpiS l' := by ring

/-- The size arithmetic of the feed term. -/
theorem fan_step_logA_aux_feedSize {M R Cfeed cρ Cσ σ ψ ϖ Am Al ρ : ℝ} (a : ℕ)
    (hM0 : 0 ≤ M) (hR0 : 0 ≤ R)
    (hCf0 : 0 ≤ Cfeed) (hcρ : 0 < cρ) (hAl : 0 < Al) (hAm : 0 < Am) (hrec : Al = ρ * Am)
    (hρψ : cρ ≤ ρ * ψ ^ 2)
    (hσ : 0 < σ) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) (hϖ : 0 < ϖ) (hCσ : σ * ψ ≤ |Cσ| * ϖ) :
    2 ^ a * M * (2 ^ a * M * (M * σ) * ((Al / 2)⁻¹ * R)) * (Cfeed * (2 * Am)) ≤
      4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) * cρ⁻¹ * |Cσ| * ϖ := by
  have hratio : Am / Al ≤ cρ⁻¹ * ψ ^ 2 := by
    have h1 : 1 ≤ cρ⁻¹ * (ρ * ψ ^ 2) := by
      calc (1 : ℝ) = cρ⁻¹ * cρ := (inv_mul_cancel₀ hcρ.ne').symm
        _ ≤ cρ⁻¹ * (ρ * ψ ^ 2) := mul_le_mul_of_nonneg_left hρψ (inv_pos.2 hcρ).le
    rw [div_le_iff₀ hAl, hrec]
    calc Am = 1 * Am := (one_mul _).symm
      _ ≤ cρ⁻¹ * (ρ * ψ ^ 2) * Am := mul_le_mul_of_nonneg_right h1 hAm.le
      _ = cρ⁻¹ * ψ ^ 2 * (ρ * Am) := by ring
  have hrew : 2 ^ a * M * (2 ^ a * M * (M * σ) * ((Al / 2)⁻¹ * R)) * (Cfeed * (2 * Am)) =
      (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * (σ * (Am / Al)) := by
    have hAl' : Al ≠ 0 := hAl.ne'
    rw [show (4 : ℝ) ^ a = 2 ^ a * 2 ^ a by rw [← mul_pow]; norm_num]
    field_simp
  rw [hrew]
  have hσψ : σ * ψ ^ 2 ≤ |Cσ| * ϖ := by
    calc σ * ψ ^ 2 = (σ * ψ) * ψ := by ring
      _ ≤ (|Cσ| * ϖ) * 1 := mul_le_mul hCσ hψ1 hψ0.le (mul_nonneg (abs_nonneg _) hϖ.le)
      _ = |Cσ| * ϖ := mul_one _
  have hbase : 0 ≤ 4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) := by positivity
  calc (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * (σ * (Am / Al))
      ≤ (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * (σ * (cρ⁻¹ * ψ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hσ.le) hbase
    _ = (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * cρ⁻¹ * (σ * ψ ^ 2) := by ring
    _ ≤ (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * cρ⁻¹ * (|Cσ| * ϖ) :=
        mul_le_mul_of_nonneg_left hσψ (mul_nonneg hbase (inv_pos.2 hcρ).le)
    _ = 4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) * cρ⁻¹ * |Cσ| * ϖ := by ring

end SolutionConstruction
end BoussinesqBlowup
