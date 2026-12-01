/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.BaseStep

/-!
# The generator rows from the fan bounds

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `genRows_of_fan_aux_bGen`: Weighted bounds on the derivatives of `T.bGen` on a fan window, from
  the fan schedule, the staircase facts, and the tilt and smoothness bounds of the fan.
* `genRows_of_fan_aux_coord`: The derivatives of a coordinate are at most those of the vector.
* `genRows_of_fan_aux_bgG_eq`: The frozen background temperature gradient is `Glt` before the
  freezing time.
* `genRows_of_fan_aux_aGen_eq`: `aGen l` as a sum of the older site gradients read across the wave.
* `genRows_of_fan_aux_term_eq`: One term of that sum split into its plane wave part and its error.
* `genRows_of_fan_aux_read`: Iterated derivatives within an interior subinterval agree with those
  within `[0, ∞)`.
* `genRows_of_fan_aux_trig`: Weighted bounds on the sines and cosines of the tilts on a fan window,
  from the fan schedule, the staircase facts, and the tilt and smoothness bounds of the fan.
* `GenRowsFacts`: The facts about a planar tower that the amplitude and gradient-error rows of its
  generator use at order `n`.
* `genRows_of_fan_aux_amps`: Weighted bounds on the amplitudes and inverse wave vector lengths of
  the layers from the generator row facts.
* `genRows_of_fan_aux_errs`: Weighted bounds on the coordinates of the site temperature gradient
  errors.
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

/-- Weighted bounds on `sin τ` and `cos τ` from weighted bounds on `τ`. -/
private theorem genRows_of_fan_aux_sincos (n : ℕ) (K C : ℝ) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (V : ℕ → ℝ) (a b : ℝ) (τ : ℝ → ℝ) (C' : ℝ), 0 ≤ C' → C' ≤ C → a < b →
      Kit.Weight.SubMult K V → 1 ≤ V 0 →
      ContDiffOn ℝ ∞ τ (Icc a b) → Kit.Weight.Bdd C' V n τ (Icc a b) →
      Kit.Weight.Bdd (P * C') V n (fun x ↦ Real.sin (τ x)) (Icc a b) ∧
      Kit.Weight.Bdd P V n (fun x ↦ Real.cos (τ x)) (Icc a b) := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun V a b τ C' _ _ _ _ hV0 _ hτ ↦ ⟨?_, ?_⟩⟩
    · intro m hm x hx
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      have h := hτ 0 le_rfl x hx
      simp only [iteratedDerivWithin_zero] at h ⊢
      rw [one_mul]
      exact (Real.abs_sin_le_abs).trans h
    · intro m hm x _
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      simp only [iteratedDerivWithin_zero, one_mul]
      exact (Real.abs_cos_le_one _).trans hV0
  | succ n ih =>
    obtain ⟨P, hP1, hP⟩ := ih
    refine ⟨2 ^ n * K * P * (C ^ 2 + 1), ?_, fun V a b τ C' hC'0 hC'C hab hV hV0 hτs hτ ↦ ?_⟩
    · have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ C ^ 2 + 1 := by nlinarith
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ 2 ^ n * K * P * (C ^ 2 + 1) := by gcongr
    have hU := uniqueDiffOn_Icc hab
    have hτn : Kit.Weight.Bdd C' V n τ (Icc a b) := fun m hm x hx ↦ hτ m (by omega) x hx
    obtain ⟨hS, hCo⟩ := hP V a b τ C' hC'0 hC'C hab hV hV0 hτs hτn
    have hC'2 : C' * C' ≤ C ^ 2 := by rw [pow_two]; exact mul_le_mul hC'C hC'C hC'0 hC
    set τ' : ℝ → ℝ := derivWithin τ (Icc a b)
    have hτ's : ContDiffOn ℝ ∞ τ' (Icc a b) := hτs.derivWithin hU (by exact_mod_cast le_top)
    have hτ'B : Kit.Weight.Bdd C' (fun m ↦ V (m + 1)) n τ' (Icc a b) := by
      intro m hm x hx
      have h := hτ (m + 1) (by omega) x hx
      rw [iteratedDerivWithin_succ'] at h
      exact h
    have hτd : ∀ x ∈ Icc a b, HasDerivWithinAt τ (τ' x) (Icc a b) x := fun x hx ↦
      ((hτs.differentiableOn (by simp)) x hx).hasDerivWithinAt
    have hsinS : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (τ x)) (Icc a b) :=
      Real.contDiff_sin.comp_contDiffOn hτs
    have hcosS : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (τ x)) (Icc a b) :=
      Real.contDiff_cos.comp_contDiffOn hτs
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hKP : 1 ≤ 2 ^ n * K * P := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 2 ^ n * K * P := by gcongr
    have hV00 : 0 < V 0 := hV.pos 0
    constructor
    · have hp : Kit.Weight.Bdd (2 ^ n * K * P * C') (fun m ↦ V (m + 1)) n (fun x ↦
          Real.cos (τ x) * τ' x) (Icc a b) :=
        Kit.Weight.Bdd.mul_shift hab hV (hcosS.of_le hn) (hτ's.of_le hn) hCo hτ'B
      have hp' : Kit.Weight.Bdd (2 ^ n * K * P * (C ^ 2 + 1) * C') (fun m ↦ V (m + 1)) n
          (fun x ↦ Real.cos (τ x) * τ' x) (Icc a b) := by
        have hle : 2 ^ n * K * P * C' ≤ 2 ^ n * K * P * (C ^ 2 + 1) * C' := by
          have : 2 ^ n * K * P * C' * 1 ≤ 2 ^ n * K * P * C' * (C ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          linarith
        exact fun m hm x hx ↦ (hp m hm x hx).trans
            (mul_le_mul_of_nonneg_right hle (hV.pos (m + 1)).le)
      refine Kit.Weight.Bdd.of_deriv hab (fun x hx ↦ ?_) hp' (fun x hx ↦ ?_)
      · exact ((Real.hasDerivAt_sin (τ x)).comp_hasDerivWithinAt x (hτd x hx))
      · have h := hτ 0 (Nat.zero_le _) x hx
        simp only [iteratedDerivWithin_zero] at h
        calc |Real.sin (τ x)| ≤ |τ x| := Real.abs_sin_le_abs
          _ ≤ C' * V 0 := h
          _ = 1 * C' * V 0 := by ring
          _ ≤ 2 ^ n * K * P * (C ^ 2 + 1) * C' * V 0 := by
              apply mul_le_mul_of_nonneg_right _ hV00.le
              apply mul_le_mul_of_nonneg_right _ hC'0
              calc (1 : ℝ) ≤ 2 ^ n * K * P := hKP
                _ = 2 ^ n * K * P * 1 := by ring
                _ ≤ 2 ^ n * K * P * (C ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    · have hp : Kit.Weight.Bdd (2 ^ n * K * (P * C') * C') (fun m ↦ V (m + 1)) n (fun x ↦
          Real.sin (τ x) * τ' x) (Icc a b) :=
        Kit.Weight.Bdd.mul_shift hab hV (hsinS.of_le hn) (hτ's.of_le hn) hS hτ'B
      have hp2 := Kit.Weight.Bdd.const_mul hab (-1) ((hsinS.mul hτ's).of_le hn) hp
      have hp' : Kit.Weight.Bdd (2 ^ n * K * P * (C ^ 2 + 1)) (fun m ↦ V (m + 1)) n
          (fun x ↦ -Real.sin (τ x) * τ' x) (Icc a b) := by
        intro m hm x hx
        have h := hp2 m hm x hx
        simp only [abs_neg, abs_one, one_mul, neg_mul] at h ⊢
        refine h.trans ?_
        have hVm : 0 < V (m + 1) := hV.pos (m + 1)
        apply mul_le_mul_of_nonneg_right _ hVm.le
        have h0 : 0 ≤ 2 ^ n * K * P := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hC'2 h0]
      refine Kit.Weight.Bdd.of_deriv hab (fun x hx ↦ ?_) hp' (fun x _ ↦ ?_)
      · exact ((Real.hasDerivAt_cos (τ x)).comp_hasDerivWithinAt x (hτd x hx))
      · calc |Real.cos (τ x)| ≤ 1 := Real.abs_cos_le_one _
          _ ≤ 1 * V 0 := by linarith
          _ ≤ 2 ^ n * K * P * (C ^ 2 + 1) * V 0 := by cas

/-- `bGen l = -sin (tauTilt l)`. -/
private theorem genRows_of_fan_aux_bGen_eq (T : TowerData κ Pr) (l : ℕ) (t' : ℝ) :
    T.bGen l t' = -Real.sin (T.tauTilt l t') := by
  simp only [TowerData.bGen, TowerData.tauTilt, TowerData.zc, fan_ident_aux_sin, unitVec,
      PiLp.smul_apply, smul_eq_mul]
  ring

/-- Weighted bounds on the derivatives of `T.bGen` on a fan window, from the fan schedule, the
staircase facts,
  and the tilt and smoothness bounds of the fan. -/
theorem genRows_of_fan_aux_bGen (T : TowerData κ Pr) (n : ℕ) (hFS0 : FanSched T)
    (hSF : StaircaseFacts T)
    (htilt0 : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1)))) :
    ∃ Cb : ℝ, ∀ a ≤ n, ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
        |iteratedDerivWithin a (T.bGen l) (Ici 0) t'| ≤ Cb * ∑ m ∈ Finset.Icc l k,
            T.psi0 (m + 1) * T.varpiS m ^ a := by
  obtain ⟨Ct, htilt⟩ := htilt0
  obtain ⟨CU, hCU⟩ := hFS0.U_submult
  set K : ℝ := max CU 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hψmono : ∀ l, T.psi0 (l + 1) ≤ T.psi0 1 := by
    intro l
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (hFS0.psi_mono l).trans ih
  set C : ℝ := max Ct 0 * T.psi0 1
  have hC0 : 0 ≤ C := mul_nonneg (le_max_right _ _) (hFS0.pos 0).1.le
  obtain ⟨P, _, hP⟩ := genRows_of_fan_aux_sincos n K C hK1 hC0
  refine ⟨P * max Ct 0, ?_⟩
  intro a ha k hk l _ hlk t' ht' _
  set b : ℝ := (t' + T.t (k + 1)) / 2 with hb
  have hb1 : t' < b := by rw [hb]; linarith [ht'.2]
  have hb2 : b < T.t (k + 1) := by rw [hb]; linarith [ht'.2]
  have hbT : b < T.Tstar := hb2.trans (hSF.t_lt _)
  have hab : T.t k < b := lt_of_le_of_lt ht'.1 hb1
  have ht0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  obtain ⟨a₀, ha₀, hsm, -⟩ := hsmooth k hk
  obtain ⟨hτs, -, -, -⟩ := hsm l hlk
  have hτI : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc (T.t k) b) := hτs.mono (Icc_subset_Icc ha₀.le hb2.le)
  have hconv : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc a₀ (T.t (k + 1))) → ∀ i : ℕ, ∀ x ∈ Icc (T.t k) b,
      iteratedDerivWithin i f (Icc (T.t k) b) x = iteratedDerivWithin i f (Ici 0) x := by
    intro f hf i x hx
    have hcd : ContDiffAt ℝ (i : ℕ) f x :=
      (hf.contDiffAt (Icc_mem_nhds (ha₀.trans_le hx.1) (hx.2.trans_lt hb2))).of_le
        (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd hx,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd (show x ∈
        Ici (0 : ℝ) from ht0.le.trans hx.1)]
  set V : ℕ → ℝ := fun i ↦ T.Ufan l k i
  have hVpos : ∀ i, 0 < V i := fun i ↦ hFS0.U_pos l k i hlk
  have hVsub : Kit.Weight.SubMult K V :=
    ⟨hVpos, fun i j ↦ (hCU l k i j hlk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hVpos (i + j)).le)⟩
  have hV0 : 1 ≤ V 0 := by
    change 1 ≤ T.Ufan l k 0
    unfold TowerData.Ufan
    rw [le_div_iff₀ (hFS0.pos l).1, one_mul]
    have h := Finset.single_le_sum (f := fun m ↦ T.psi0 (m + 1) * T.varpiS m ^ 0)
      (fun m _ ↦ by rw [pow_zero, mul_one]; exact (hFS0.pos m).1.le)
        (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
    rw [pow_zero, mul_one] at h
    exact h
  have hsum : ∀ i, ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i =
      T.psi0 (l + 1) * V i := by
    intro i
    change _ = T.psi0 (l + 1) *
        ((∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i) / T.psi0 (l + 1))
    rw [mul_div_cancel₀ _ (hFS0.pos l).1.ne']
  have hψl : 0 < T.psi0 (l + 1) := (hFS0.pos l).1
  have hτB : Kit.Weight.Bdd (max Ct 0 * T.psi0 (l + 1)) V n (T.tauTilt l) (Icc (T.t k) b) := by
    intro i hi x hx
    rw [hconv _ hτs i x hx]
    have h := htilt i hi k hk l hlk x ⟨hx.1, hx.2.trans_lt hb2⟩ (hx.2.trans_lt hbT)
    rw [hsum i] at h
    calc |iteratedDerivWithin i (T.tauTilt l) (Ici 0) x| ≤ Ct * (T.psi0 (l + 1) * V i) := h
      _ ≤ max Ct 0 * (T.psi0 (l + 1) * V i) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hψl.le (hVpos i).le)
      _ = max Ct 0 * T.psi0 (l + 1) * V i := by ring
  have hC'le : max Ct 0 * T.psi0 (l + 1) ≤ C :=
    mul_le_mul_of_nonneg_left (hψmono l) (le_max_right _ _)
  obtain ⟨hsinB, -⟩ := hP V (T.t k) b (T.tauTilt l) _ (mul_nonneg (le_max_right _ _) hψl.le) hC'le
      hab hVsub hV0 hτI hτB
  have ht'I : t' ∈ Icc (T.t k) b := ⟨ht'.1, hb1.le⟩
  have hfun : T.bGen l = fun x ↦ -1 * Real.sin (T.tauTilt l x) := by
    funext x; rw [genRows_of_fan_aux_bGen_eq]; ring
  have hsinS : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (T.tauTilt l x)) (Icc a₀ (T.t (k + 1))) :=
    Real.contDiff_sin.comp_contDiffOn hτs
  have hbS : ContDiffOn ℝ ∞ (T.bGen l) (Icc a₀ (T.t (k + 1))) := by
    rw [hfun]; exact contDiffOn_const.mul hsinS
  rw [← hconv _ hbS a t' ht'I, hfun,
    iteratedDerivWithin_const_mul ht'I (uniqueDiffOn_Icc hab) (-1)
      (((hsinS.mono (Icc_subset_Icc ha₀.le hb2.le)).of_le (by exact_mod_cast le_top)) t' ht'I),
    abs_mul, abs_neg, abs_one, one_mul]
  have h := hsinB a ha t' ht'I
  rw [hsum a]
  calc |iteratedDerivWithin a (fun x ↦ Real.sin (T.tauTilt l x)) (Icc (T.t k) b) t'|
      ≤ P * (max Ct 0 * T.psi0 (l + 1)) * V a := h
    _ = P * max Ct 0 * (T.psi0 (l + 1) * V a) := by ring

/-- The coordinates of a vector in terms of its tilt. -/
private theorem genRows_of_fan_aux_sincos_coord (v : R2) (hv : v ≠ 0) :
    ‖v‖ * Real.sin (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) = -(v 0) ∧
    ‖v‖ * Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) = v 1 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  constructor
  · rw [fan_ident_aux_sin v]; field_simp
  · rw [← Tower.lever_tilt_eq_excursion_aux_cos v hv]

/-- `⟨v^⊥, w⟩ = ‖v‖ ‖w‖ sin (τ_w - τ_v)`. -/
private theorem genRows_of_fan_aux_perp_inner (v w : R2) (hv : v ≠ 0) (hw : w ≠ 0) :
    inner ℝ (perp v) w = ‖v‖ * ‖w‖ *
      Real.sin (Complex.arg ((⟨w 0, w 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) -
        Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) := by
  set τv := Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) with hτv
  set τw := Complex.arg ((⟨w 0, w 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) with hτw
  obtain ⟨hsv, hcv⟩ := genRows_of_fan_aux_sincos_coord v hv
  obtain ⟨hsw, hcw⟩ := genRows_of_fan_aux_sincos_coord w hw
  rw [← hτv] at hsv hcv
  rw [← hτw] at hsw hcw
  rw [Real.sin_sub]
  have e1 : inner ℝ (perp v) w = -(v 1) * w 0 + v 0 * w 1 := by
    unfold perp
    simp [e, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  rw [e1]
  linear_combination (‖w‖ * Real.cos τw) * hsv + (w 0) * hcv - (‖v‖ * Real.cos τv) *
      hsw - (v 0) * hcw

/-- `⟨v^⊥, E⟩` in terms of the tilt of `v`. -/
private theorem genRows_of_fan_aux_perp_inner' (v E : R2) (hv : v ≠ 0) :
    inner ℝ (perp v) E = -‖v‖ *
      (Real.cos (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) * E 0 +
      Real.sin (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) * E 1) := by
  set τv := Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I) with hτv
  obtain ⟨hsv, hcv⟩ := genRows_of_fan_aux_sincos_coord v hv
  rw [← hτv] at hsv hcv
  have e1 : inner ℝ (perp v) E = -(v 1) * E 0 + v 0 * E 1 := by
    unfold perp
    simp [e, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  rw [e1]
  linear_combination (E 1) * hsv + (E 0) * hcv

/-- The derivatives of a coordinate are at most those of the vector. -/
theorem genRows_of_fan_aux_coord {E : ℝ → R2} {a b : ℝ} (hab : a < b)
    (hE : ContDiffOn ℝ ∞ E (Icc a b)) (j : Fin 2)
    (i : ℕ) (x : ℝ) (hx : x ∈ Icc a b) :
    |iteratedDerivWithin i (fun s ↦ E s j) (Icc a b) x| ≤
        ‖iteratedDerivWithin i E (Icc a b) x‖ := by
  have hU := uniqueDiffOn_Icc hab
  have hL : (fun s ↦ E s j) = (EuclideanSpace.proj j : R2 →L[ℝ] ℝ) ∘ E := by rfl
  rw [hL, ← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have hn : ((i : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  calc ‖iteratedFDerivWithin ℝ i ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ) ∘ E) (Icc a b) x‖
      ≤ ‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ)‖ * ‖iteratedFDerivWithin ℝ i E (Icc a b) x‖ :=
        ContinuousLinearMap.norm_iteratedFDerivWithin_comp_left _ (hE x hx) hU hx hn
    _ ≤ 1 * ‖iteratedFDerivWithin ℝ i E (Icc a b) x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        simpa [EuclideanSpace.proj] using PiLp.norm_apply_le v j
    _ = ‖iteratedFDerivWithin ℝ i E (Icc a b) x‖ := one_mul _

/-- The frozen background temperature gradient is `Glt` before the freezing time. -/
theorem genRows_of_fan_aux_bgG_eq (T : TowerData κ Pr) (m : ℕ) (τ' u : ℝ) (hu : u ≤ τ') :
    (T.bg m τ').G u = T.Glt m u := by
  simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left hu]

/-- `aGen l` as a sum of the older site gradients read across the wave. -/
theorem genRows_of_fan_aux_aGen_eq (T : TowerData κ Pr) (l : ℕ) (u : ℝ)
    (hsplit : T.Glt l u = ∑ l' ∈ Finset.range l, Reg.siteG T l' u) :
    T.aGen l u = -(1 / T.Aflat4 l) * ((1 / ‖T.xiN l u‖) *
      ∑ l' ∈ Finset.range l, inner ℝ (perp (T.xiN l u)) (Reg.siteG T l' u) / ‖T.xiN l u‖) := by
  -- At a zero of `xiN` both sides vanish: the denominators are `0`.
  by_cases hne : T.xiN l u = 0
  · unfold TowerData.aGen
    simp [hne]
  have hn : ‖T.xiN l u‖ ≠ 0 := norm_ne_zero_iff.2 hne
  unfold TowerData.aGen
  rw [hsplit, inner_sum, ← Finset.sum_div, pow_two]
  field_simp

/-- One term of that sum split into its plane wave part and its error. -/
theorem genRows_of_fan_aux_term_eq (T : TowerData κ Pr) (l l' : ℕ) (u : ℝ) (hne : T.xiN l u ≠ 0)
    (hne' : T.xiN l' u ≠ 0)
    (hN : 0 < T.N l') :
    inner ℝ (perp (T.xiN l u)) (Reg.siteG T l' u) / ‖T.xiN l u‖ =
      T.Theta l' u * ‖T.xi l' u‖ * Real.sin (T.tauTilt l' u - T.tauTilt l u) -
        (Real.cos (T.tauTilt l u) * (Reg.siteG T l' u - T.Theta l' u • T.xi l' u) 0 +
          Real.sin (T.tauTilt l u) * (Reg.siteG T l' u - T.Theta l' u • T.xi l' u) 1) := by
  have hn : ‖T.xiN l u‖ ≠ 0 := norm_ne_zero_iff.2 hne
  set E : R2 := Reg.siteG T l' u - T.Theta l' u • T.xi l' u with hE
  have hG : Reg.siteG T l' u = T.Theta l' u • T.xi l' u + E := by rw [hE]; abel
  have hxi : T.xi l' u = T.N l' • T.xiN l' u := rfl
  have h1 : inner ℝ (perp (T.xiN l u)) (T.xiN l' u) =
      ‖T.xiN l u‖ * ‖T.xiN l' u‖ * Real.sin (T.tauTilt l' u - T.tauTilt l u) :=
    genRows_of_fan_aux_perp_inner _ _ hne hne'
  have h2 : inner ℝ (perp (T.xiN l u)) E =
      -‖T.xiN l u‖ * (Real.cos (T.tauTilt l u) * E 0 + Real.sin (T.tauTilt l u) * E 1) :=
    genRows_of_fan_aux_perp_inner' _ E hne
  have hnx : ‖T.xi l' u‖ = T.N l' * ‖T.xiN l' u‖ := by
    rw [hxi, norm_smul, Real.norm_of_nonneg hN.le]
  rw [hnx, hG, inner_add_right, inner_smul_right, hxi, inner_smul_right, h1, h2]
  field_simp
  ring

/-- Weighted bounds on a nonvanishing function from bounds on its log derivatives. -/
private theorem genRows_of_fan_aux_logrows {K H M : ℝ} {W : ℕ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hW : Kit.Weight.SubMult K W)
    (hW0 : 1 ≤ W 0) (hH : 0 ≤ H) (q : ℝ → ℝ) (hq : ContDiffOn ℝ ∞ q (Icc α β))
    (hne : ∀ u ∈ Icc α β, q u ≠ 0)
    (hM : ∀ u ∈ Icc α β, |q u| ≤ M) (n : ℕ)
    (hrows : ∀ i, 1 ≤ i → i ≤ n → ∀ u ∈ Icc α β,
      |iteratedDerivWithin i (fun u ↦ Real.log (q u)) (Icc α β) u| ≤ H * W i) :
    Kit.Weight.Bdd (M * (2 ^ n * K * H + 1) ^ n) W n q (Icc α β) := by
  have hK := hW.K_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM α ⟨le_rfl, hαβ.le⟩)
  have h0 : ∀ u ∈ Icc α β, |q u| ≤ M * W 0 :=
    fun u hu ↦ (hM u hu).trans (le_mul_of_one_le_right hM0 hW0)
  rcases n with _ | n
  · intro m hm u hu
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
    exact h0 u hu
  have hU := uniqueDiffOn_Icc hαβ
  have hlq : ContDiffOn ℝ ∞ (fun u ↦ Real.log (q u)) (Icc α β) := hq.log hne
  have hhC : ContDiffOn ℝ ∞ (derivWithin (fun u ↦ Real.log (q u)) (Icc α β)) (Icc α β) :=
    hlq.derivWithin hU (by exact_mod_cast le_top)
  have hh : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n (derivWithin (fun u ↦ Real.log (q u)) (Icc α β))
      (Icc α β) := by
    intro m hm u hu
    have := hrows (m + 1) (by omega) (by omega) u hu
    rwa [iteratedDerivWithin_succ'] at this
  have hqd : ∀ u ∈ Icc α β,
      HasDerivWithinAt q (derivWithin (fun u ↦ Real.log (q u)) (Icc α β) u * q u) (Icc α β) u := by
    intro u hu
    have hd : HasDerivWithinAt q (derivWithin q (Icc α β) u) (Icc α β) u :=
      ((hq.differentiableOn (by simp)) u hu).hasDerivWithinAt
    have hl : HasDerivWithinAt (fun u ↦ Real.log (q u))
        ((q u)⁻¹ * derivWithin q (Icc α β) u) (Icc α β) u :=
      (Real.hasDerivAt_log (hne u hu)).comp_hasDerivWithinAt u hd
    rw [hl.derivWithin (hU u hu)]
    convert hd using 1
    field_simp [hne u hu]
  have h := fan_kit_aux_ode1 hαβ hW hq hhC hqd hH h0 n hh
  refine h.mono le_rfl ?_ hW
  apply mul_le_mul_of_nonneg_left _ hM0
  apply pow_le_pow_left₀ (by positivity)
  have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hK.le) hH]

/-- Iterated derivatives within an interior subinterval agree with those within `[0, ∞)`. -/
theorem genRows_of_fan_aux_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {a₀ b₀ α β : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (h0 : 0 ≤ a₀) (ha : a₀ < α) (hαβ : α < β) (hb : β < b₀)
    (i : ℕ) (x : ℝ) (hx : x ∈ Icc α β) :
    iteratedDerivWithin i f (Icc α β) x = iteratedDerivWithin i f (Ici 0) x := by
  have hcd : ContDiffAt ℝ (i : ℕ) f x :=
    (hf.contDiffAt (Icc_mem_nhds (ha.trans_le hx.1) (hx.2.trans_lt hb))).of_le
      (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hαβ) hcd hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd (show x ∈
      Ici (0 : ℝ) from h0.trans (ha.le.trans hx.1))]

/-- Weighted bounds on the sines and cosines of the tilts on a fan window, from the fan schedule,
the staircase
  facts, and the tilt and smoothness bounds of the fan. -/
theorem genRows_of_fan_aux_trig (T : TowerData κ Pr) (n : ℕ) (hFS0 : FanSched T)
    (hSF : StaircaseFacts T)
    (htilt0 : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : ℕ) (b : ℝ), 1 ≤ k → 1 ≤ l → l ≤ k → T.t k < b → b < T.t (k + 1) →
      (∀ l', l' < l → ContDiffOn ℝ ∞ (fun u ↦ Real.sin (T.tauTilt l' u - T.tauTilt l u))
          (Icc (T.t k) b) ∧
        Kit.Weight.Bdd (C * T.psi0 (l' + 1)) (fun i ↦ T.Ufan (l - 1) k i) n
          (fun u ↦ Real.sin (T.tauTilt l' u - T.tauTilt l u)) (Icc (T.t k) b)) ∧
      ContDiffOn ℝ ∞ (fun u ↦ Real.cos (T.tauTilt l u)) (Icc (T.t k) b) ∧
      Kit.Weight.Bdd C (fun i ↦ T.Ufan (l - 1) k i) n (fun u ↦ Real.cos (T.tauTilt l u))
          (Icc (T.t k) b) ∧
      ContDiffOn ℝ ∞ (fun u ↦ Real.sin (T.tauTilt l u)) (Icc (T.t k) b) ∧
      Kit.Weight.Bdd C (fun i ↦ T.Ufan (l - 1) k i) n (fun u ↦ Real.sin (T.tauTilt l u))
          (Icc (T.t k) b) := by
  obtain ⟨Ct, htilt⟩ := htilt0
  obtain ⟨CU0, hCU0⟩ := hFS0.U_submult
  obtain ⟨Cm, hCm⟩ := hFS0.U_mono
  set K : ℝ := max CU0 1
  have hK1 : 1 ≤ K := le_max_right _ _
  set Cm' : ℝ := max Cm 0
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  have hmono' : ∀ l l' k a, l ≤ l' → l' ≤ k → T.Ufan l k a ≤ Cm' * T.Ufan l' k a :=
    fun l l' k a h1 h2 ↦
    (hCm l l' k a h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hFS0.U_pos l' k a h2).le)
  have hψmono : ∀ l, T.psi0 (l + 1) ≤ T.psi0 1 := by
    intro l
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (hFS0.psi_mono l).trans ih
  have hψanti : ∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1) := by
    intro l l' h
    induction l', h using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hFS0.psi_mono m).trans ih
  set Ct' : ℝ := max Ct 0
  have hCt'0 : 0 ≤ Ct' := le_max_right _ _
  set Cτ : ℝ := Ct' * (Cm' + 1) * T.psi0 1 with hCτ
  have hψ10 := (hFS0.pos 0).1.le
  have hCτ0 : 0 ≤ Cτ := mul_nonneg (mul_nonneg hCt'0 (by linarith)) hψ10
  obtain ⟨P, hP1, hP⟩ := genRows_of_fan_aux_sincos n K Cτ hK1 hCτ0
  have hP0 : 0 ≤ P := by linarith
  refine ⟨max (P * (Ct' * (Cm' + 1))) (P * (Cτ + 1)),
      le_max_of_le_right (mul_nonneg hP0 (by linarith)),
    fun k l b hk hl1 hlk hab hb2 ↦ ?_⟩
  have hmonoT := hSF.t_strictMono.monotone
  have hbT : b < T.Tstar := hb2.trans (hSF.t_lt _)
  have htkk : T.t (k - 1) < T.t k := hSF.t_strictMono (by omega)
  have htk0 : 0 ≤ T.t (k - 1) := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
  have hIco : ∀ u ∈ Icc (T.t k) b, u ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun u hu ↦ ⟨hu.1, hu.2.trans_lt hb2⟩
  have huT : ∀ u ∈ Icc (T.t k) b, u < T.Tstar := fun u hu ↦ hu.2.trans_lt hbT
  have hlk' : l - 1 ≤ k := by omega
  have hWpos : ∀ i, 0 < T.Ufan (l - 1) k i := fun i ↦ hFS0.U_pos (l - 1) k i hlk'
  have hψl : 0 < T.psi0 l := by have := (hFS0.pos (l - 1)).1; rwa [Nat.sub_add_cancel hl1] at this
  have hterm_nonneg : ∀ i m, 0 ≤ T.psi0 (m + 1) * T.varpiS m ^ i :=
    fun i m ↦ (mul_pos (hFS0.pos m).1 (pow_pos (hFS0.pos m).2 i)).le
  have hsumW : ∀ i, ∑ m ∈ Finset.Icc (l - 1) k, T.psi0 (m + 1) * T.varpiS m ^ i =
      T.psi0 l * T.Ufan (l - 1) k i := by
    intro i
    change _ =
        T.psi0 l * ((∑ m ∈ Finset.Icc (l - 1) k,
          T.psi0 (m + 1) * T.varpiS m ^ i) / T.psi0 (l - 1 + 1))
    rw [Nat.sub_add_cancel hl1, mul_div_cancel₀ _ hψl.ne']
  have hW0 : 1 ≤ T.Ufan (l - 1) k 0 := by
    have h := Finset.single_le_sum (f := fun m ↦ T.psi0 (m + 1) * T.varpiS m ^ 0)
      (fun m _ ↦ by rw [pow_zero, mul_one]; exact (hFS0.pos m).1.le)
        (Finset.mem_Icc.2 ⟨le_refl (l - 1), hlk'⟩)
    rw [hsumW 0, pow_zero, mul_one, Nat.sub_add_cancel hl1] at h
    nlinarith
  have hWsub : Kit.Weight.SubMult K (fun i ↦ T.Ufan (l - 1) k i) :=
    ⟨hWpos, fun i j ↦ (hCU0 (l - 1) k i j hlk').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos (i + j)).le)⟩
  set W : ℕ → ℝ := fun i ↦ T.Ufan (l - 1) k i
  have hcur_old : ∀ l', l' < l → ∀ i, ∑ m ∈ Finset.Icc l' k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      Cm' * T.psi0 (l' + 1) * W i := by
    intro l' hl' i
    have h1 : ∑ m ∈ Finset.Icc l' k, T.psi0 (m + 1) * T.varpiS m ^ i =
        T.psi0 (l' + 1) * T.Ufan l' k i := by
      change _ = T.psi0 (l' + 1) *
          ((∑ m ∈ Finset.Icc l' k, T.psi0 (m + 1) * T.varpiS m ^ i) / T.psi0 (l' + 1))
      rw [mul_div_cancel₀ _ (hFS0.pos l').1.ne']
    rw [h1]
    have h2 := hmono' l' (l - 1) k i (by omega) hlk'
    have h3 := mul_le_mul_of_nonneg_left h2 (hFS0.pos l').1.le
    linarith
  have hcur_self : ∀ i, ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤ T.psi0 l * W i := by
    intro i
    rw [← hsumW i]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.sub_le _ _) le_rfl)
      (fun m _ _ ↦ hterm_nonneg i m)
  have hψl1 : T.psi0 l ≤ T.psi0 1 := by have := hψmono (l - 1); rwa [Nat.sub_add_cancel hl1] at this
  obtain ⟨a₀, ha₀, hsm, -⟩ := hsmooth k hk
  have ha₀0 : 0 ≤ max a₀ (T.t (k - 1)) := le_max_of_le_right htk0
  have ha₁ : max a₀ (T.t (k - 1)) < T.t k := max_lt ha₀ htkk
  have hsub₁ : Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (le_max_left _ _) le_rfl
  have hsubI : Icc (T.t k) b ⊆ Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)) :=
    Icc_subset_Icc ha₁.le hb2.le
  have hτs : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l') (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) :=
    fun l' hl' ↦ (hsm l' hl').1.mono hsub₁
  have hreadτ : ∀ l', l' ≤ k → ∀ i, ∀ x ∈ Icc (T.t k) b,
      iteratedDerivWithin i (T.tauTilt l') (Icc (T.t k) b) x =
        iteratedDerivWithin i (T.tauTilt l') (Ici 0) x :=
    fun l' hl' i x hx ↦ genRows_of_fan_aux_read (hτs l' hl') ha₀0 ha₁ hab hb2 i x hx
  have hτl : Kit.Weight.Bdd (Ct' * T.psi0 l) W n (T.tauTilt l) (Icc (T.t k) b) := by
    intro i hi x hx
    rw [hreadτ l hlk i x hx]
    have h := htilt i hi k hk l hlk x (hIco x hx) (huT x hx)
    calc |iteratedDerivWithin i (T.tauTilt l) (Ici 0) x|
        ≤ Ct * ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i := h
      _ ≤ Ct' * ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun m _ ↦ hterm_nonneg i m)
      _ ≤ Ct' * (T.psi0 l * W i) := mul_le_mul_of_nonneg_left (hcur_self i) hCt'0
      _ = Ct' * T.psi0 l * W i := by ring
  have hτold : ∀ l', l' < l →
      Kit.Weight.Bdd (Ct' * Cm' * T.psi0 (l' + 1)) W n (T.tauTilt l') (Icc (T.t k) b) := by
    intro l' hl' i hi x hx
    rw [hreadτ l' (by omega) i x hx]
    have h := htilt i hi k hk l' (by omega) x (hIco x hx) (huT x hx)
    calc |iteratedDerivWithin i (T.tauTilt l') (Ici 0) x|
        ≤ Ct * ∑ m ∈ Finset.Icc l' k, T.psi0 (m + 1) * T.varpiS m ^ i := h
      _ ≤ Ct' * ∑ m ∈ Finset.Icc l' k, T.psi0 (m + 1) * T.varpiS m ^ i :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun m _ ↦ hterm_nonneg i m)
      _ ≤ Ct' * (Cm' * T.psi0 (l' + 1) * W i) := mul_le_mul_of_nonneg_left (hcur_old l' hl' i) hCt'0
      _ = Ct' * Cm' * T.psi0 (l' + 1) * W i := by ring
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hτlI : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc (T.t k) b) := (hτs l hlk).mono hsubI
  have hCτ1 : Ct' * T.psi0 1 ≤ Cτ := by nlinarith
  have hCτl : Ct' * T.psi0 l ≤ Cτ := (mul_le_mul_of_nonneg_left hψl1 hCt'0).trans hCτ1
  obtain ⟨hsinl, hcosl⟩ := hP W (T.t k) b (T.tauTilt l) (Ct' * T.psi0 l) (mul_nonneg hCt'0 hψl.le)
    hCτl hab hWsub hW0 hτlI hτl
  have hPC : P ≤ P * (Cτ + 1) := by nlinarith
  refine ⟨fun l' hl' ↦
      ⟨Real.contDiff_sin.comp_contDiffOn (((hτs l' (by omega)).mono hsubI).sub hτlI), ?_⟩,
    Real.contDiff_cos.comp_contDiffOn hτlI, hcosl.mono le_rfl (hPC.trans (le_max_right _ _)) hWsub,
    Real.contDiff_sin.comp_contDiffOn hτlI, ?_⟩
  · have hdI : ContDiffOn ℝ ∞ (fun u ↦ T.tauTilt l' u - T.tauTilt l u) (Icc (T.t k) b) :=
      ((hτs l' (by omega)).mono hsubI).sub hτlI
    have hneg := Kit.Weight.Bdd.const_mul hab (-1) (hτlI.of_le hn) hτl
    have hdiff : Kit.Weight.Bdd (Ct' * Cm' * T.psi0 (l' + 1) + Ct' * T.psi0 l) W n
        (fun u ↦ T.tauTilt l' u - T.tauTilt l u) (Icc (T.t k) b) := by
      have h := Kit.Weight.Bdd.add hab (((hτs l' (by omega)).mono hsubI).of_le hn)
        ((contDiffOn_const.mul hτlI).of_le hn) (hτold l' hl') hneg
      simp only [abs_neg, abs_one, one_mul] at h
      intro i hi x hx
      have := h i hi x hx
      have e : (fun x ↦ T.tauTilt l' x + -1 * T.tauTilt l x) = fun u ↦
          T.tauTilt l' u - T.tauTilt l u := by
        funext u; ring
      rw [e] at this
      exact this
    have hC'le : Ct' * Cm' * T.psi0 (l' + 1) + Ct' * T.psi0 l ≤ Cτ := by
      have h3 := mul_le_mul_of_nonneg_left (hψmono l') (mul_nonneg hCt'0 hCm'0)
      have h1 := mul_le_mul_of_nonneg_left hψl1 hCt'0
      rw [hCτ]; linarith
    have hS :=
      (hP W (T.t k) b _ _ (add_nonneg (mul_nonneg (mul_nonneg hCt'0 hCm'0) (hFS0.pos l').1.le)
      (mul_nonneg hCt'0 hψl.le)) hC'le hab hWsub hW0 hdI hdiff).1
    refine hS.mono le_rfl ?_ hWsub
    have hψold : T.psi0 l ≤ T.psi0 (l' + 1) := by grind
    have h1 : Ct' * Cm' * T.psi0 (l' + 1) + Ct' * T.psi0 l ≤ Ct' * (Cm' + 1) * T.psi0 (l' + 1) := by
      have := mul_le_mul_of_nonneg_left hψold hCt'0; linarith
    calc P * (Ct' * Cm' * T.psi0 (l' + 1) + Ct' * T.psi0 l) ≤
          P * (Ct' * (Cm' + 1) * T.psi0 (l' + 1)) :=
          mul_le_mul_of_nonneg_left h1 hP0
      _ = P * (Ct' * (Cm' + 1)) * T.psi0 (l' + 1) := by ring
      _ ≤ max (P * (Ct' * (Cm' + 1))) (P * (Cτ + 1)) * T.psi0 (l' + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hFS0.pos l').1.le
  · refine hsinl.mono le_rfl ?_ hWsub
    have := mul_le_mul_of_nonneg_left hCτl hP0
    exact le_trans (by linarith) (le_max_right _ _)

/-- The facts about a planar tower that the amplitude and gradient-error rows of its generator use
at order `n`. -/
structure GenRowsFacts (NStar : ℝ → ℝ) (T : TowerData κ Pr) (n : ℕ) : Prop where
  /-- The tower satisfies the shared specification. -/
  core : TowerSpecCore NStar T
  /-- The tower has the staircase facts. -/
  stair : StaircaseFacts T
  /-- The older layers satisfy `IntervalL` during every stage. -/
  older : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) t'
  /-- The gradient amplitudes are positive during every stage. -/
  Apos : ∀ k, 1 ≤ k → ∀ u ∈ Icc (T.t k) (T.t (k + 1)), ∀ l, l ≤ k → 0 < T.Agrad l u
  /-- The amplitudes, wave vectors and site gradients of every layer are smooth over its life. -/
  kin : ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k + 1 →
    ContDiffOn ℝ ∞ (T.Theta l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.xiN l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.Glt l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    (∀ u ∈ Icc (T.tIn l') (T.t (k + 1)), T.xiN l' u ≠ 0 ∧ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.xiN l' u‖)
  /-- The site gradient of layer `l` splits into the gradients of the layers below. -/
  split : ∀ l u, (∀ i, i < l → T.t i ≤ u) → u < T.Tstar → T.Glt l u = ∑ i ∈ Finset.range l,
    Reg.siteG T i u
  /-- The time derivatives of `log A_l` are bounded by `C Ufan`. -/
  logA : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i
  /-- The time derivatives of `log |ξ_N|` are bounded by `C Ufan`. -/
  xinorm : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) t'| ≤ C * T.Ufan (l - 1) k i
  /-- The tilts, clocks, amplitudes and wave vector norms are smooth a little before each stage. -/
  smooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
          ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1)))
  /-- The time derivatives of the site gradient errors are bounded by `C ψ₀^2 A Ufan`. -/
  errG : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
          C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i

/-- Weighted bounds on the amplitudes and inverse wave vector lengths of the layers from the
generator row facts. -/
theorem genRows_of_fan_aux_amps {NStar : ℝ → ℝ} (T : TowerData κ Pr) (n : ℕ)
    (hG : GenRowsFacts NStar T n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : ℕ) (b : ℝ), 1 ≤ k → 1 ≤ l → l ≤ k → T.t k < b → b < T.t (k + 1) →
      (∀ l', l' < l → ContDiffOn ℝ ∞ (fun u ↦ T.Theta l' u * ‖T.xi l' u‖) (Icc (T.t k) b) ∧
        Kit.Weight.Bdd (T.Aflat l' * C) (fun i ↦ T.Ufan (l - 1) k i) n (fun u ↦
          T.Theta l' u * ‖T.xi l' u‖) (Icc (T.t k) b)) ∧
      ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN l u‖⁻¹) (Icc (T.t (k - 1)) (T.t (k + 1))) ∧
      Kit.Weight.Bdd C (fun i ↦ T.Ufan (l - 1) k i) n (fun u ↦ ‖T.xiN l u‖⁻¹) (Icc (T.t k) b) ∧
      (∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)), T.xiN l u ≠ 0) := by
  have hFS0 := fan_sched NStar T hG.core
  obtain ⟨Cl, hlogA⟩ := hG.logA
  obtain ⟨Cx, hxin⟩ := hG.xinorm
  obtain ⟨CU0, hCU0⟩ := hFS0.U_submult
  obtain ⟨Cm, hCm⟩ := hFS0.U_mono
  set K : ℝ := max CU0 1
  set Cm' : ℝ := max Cm 0
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  have hmono' : ∀ l l' k a, l ≤ l' → l' ≤ k → T.Ufan l k a ≤ Cm' * T.Ufan l' k a :=
    fun l l' k a h1 h2 ↦
    (hCm l l' k a h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hFS0.U_pos l' k a h2).le)
  set Cl' : ℝ := max Cl 0
  set Cx' : ℝ := max Cx 0
  set cB : ℝ := (2 ^ n * K * (Cl' * Cm') + 1) ^ n with hcB
  set cQ : ℝ := (2 ^ n * K * Cx' + 1) ^ n with hcQ
  have h2K : 0 ≤ 2 ^ n * K := by positivity
  have hcB0 : 0 ≤ cB := by
    rw [hcB]
    exact pow_nonneg (by nlinarith [mul_nonneg h2K (mul_nonneg (le_max_right Cl 0) hCm'0)]) _
  refine ⟨max (8 * cB) (Real.sqrt 2 * cQ), le_max_of_le_left (by linarith),
      fun k l b hk hl1 hlk hab hb2 ↦ ?_⟩
  have hFS := fan_sched NStar T hG.core
  have hSF := hG.stair
  have hmonoT := hSF.t_strictMono.monotone
  have hbT : b < T.Tstar := hb2.trans (hSF.t_lt _)
  have htkk : T.t (k - 1) < T.t k := hSF.t_strictMono (by omega)
  have htk0 : 0 ≤ T.t (k - 1) := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
  have hIk : ∀ u ∈ Icc (T.t k) b, u ∈ T.I k := fun u hu ↦ ⟨hu.1, hu.2.trans hb2.le⟩
  have hIco : ∀ u ∈ Icc (T.t k) b, u ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun u hu ↦ ⟨hu.1, hu.2.trans_lt hb2⟩
  have huT : ∀ u ∈ Icc (T.t k) b, u < T.Tstar := fun u hu ↦ hu.2.trans_lt hbT
  have hlk' : l - 1 ≤ k := by omega
  have hWpos : ∀ i, 0 < T.Ufan (l - 1) k i := fun i ↦ hFS.U_pos (l - 1) k i hlk'
  have hψl : 0 < T.psi0 l := by have := (hFS.pos (l - 1)).1; rwa [Nat.sub_add_cancel hl1] at this
  have hsumW : ∀ i, ∑ m ∈ Finset.Icc (l - 1) k, T.psi0 (m + 1) * T.varpiS m ^ i =
      T.psi0 l * T.Ufan (l - 1) k i := by
    intro i
    change _ =
        T.psi0 l * ((∑ m ∈ Finset.Icc (l - 1) k,
          T.psi0 (m + 1) * T.varpiS m ^ i) / T.psi0 (l - 1 + 1))
    rw [Nat.sub_add_cancel hl1, mul_div_cancel₀ _ hψl.ne']
  have hW0 : 1 ≤ T.Ufan (l - 1) k 0 := by
    have h := Finset.single_le_sum (f := fun m ↦ T.psi0 (m + 1) * T.varpiS m ^ 0)
      (fun m _ ↦ by rw [pow_zero, mul_one]; exact (hFS.pos m).1.le)
        (Finset.mem_Icc.2 ⟨le_refl (l - 1), hlk'⟩)
    rw [hsumW 0, pow_zero, mul_one, Nat.sub_add_cancel hl1] at h
    nlinarith
  have hWsub : Kit.Weight.SubMult K (fun i ↦ T.Ufan (l - 1) k i) :=
    ⟨hWpos, fun i j ↦ (hCU0 (l - 1) k i j hlk').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos (i + j)).le)⟩
  set W : ℕ → ℝ := fun i ↦ T.Ufan (l - 1) k i
  obtain ⟨a₀, ha₀, hsm, -⟩ := hG.smooth k hk
  have ha₀0 : 0 ≤ max a₀ (T.t (k - 1)) := le_max_of_le_right htk0
  have ha₁ : max a₀ (T.t (k - 1)) < T.t k := max_lt ha₀ htkk
  have hsub₁ : Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (le_max_left _ _) le_rfl
  have hsubI : Icc (T.t k) b ⊆ Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)) :=
    Icc_subset_Icc ha₁.le hb2.le
  have hsubN' : Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)) ⊆ Icc (T.t (k - 1)) (T.t (k + 1)) :=
    Icc_subset_Icc (le_max_right _ _) le_rfl
  obtain ⟨_, hxl, _, hnel⟩ := hG.kin k hk l hl1 (by omega)
  have htInl : T.tIn l ≤ T.t (k - 1) := by change T.t (l - 1) ≤ _; exact hmonoT (by omega)
  have hsubl : Icc (T.t (k - 1)) (T.t (k + 1)) ⊆ Icc (T.tIn l) (T.t (k + 1)) :=
    Icc_subset_Icc htInl le_rfl
  have hApos : ∀ l', l' < l → ∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)), 0 < T.Agrad l' u := by
    intro l' hl' u hu
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1];
          linarith [T.base.A0_ge]
    · rcases le_or_gt (T.t k) u with h | h
      · exact hG.Apos k hk u ⟨h, hu.2⟩ l' (by omega)
      · have hk2 : 1 ≤ k - 1 := by omega
        have hu' : u ∈ Icc (T.t (k - 1)) (T.t (k - 1 + 1)) := by grind
        exact hG.Apos (k - 1) hk2 u hu' l' (by omega)
  have hAwin : ∀ l', l' < l → ∀ u ∈ Icc (T.t k) b, T.Agrad l' u ≤ 8 * T.Aflat l' := by
    intro l' hl' u hu
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1]
      have : T.Aflat 0 = T.base.A0 := by
        change T.Agrad 0 (T.t 0) =
            _; exact (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T _).2.2.1
      rw [this]; linarith [T.base.A0_ge]
    · have hIL := hG.older k hk u (hIk u hu) l' hl'1 (by omega)
      have htl' : T.t l' ≤ u := (hmonoT (show l' ≤ k by omega)).trans hu.1
      have htIn' : T.tIn l' ≤ u := by
        change T.t (l' - 1) ≤ u; exact (hmonoT (show l' - 1 ≤ k by omega)).trans hu.1
      exact (hIL.A_window u ⟨htIn', le_rfl⟩ htl').2
  refine ⟨fun l' hl' ↦ ?_, ?_, ?_, fun u hu ↦ (hnel u (hsubl hu)).1⟩
  · have hl'k : l' ≤ k := by omega
    have hΘs : ContDiffOn ℝ ∞ (T.Theta l') (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) := by
      rcases Nat.eq_zero_or_pos l' with rfl | hl'1
      · exact contDiffOn_const.congr fun u _ ↦
            (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.1
      · obtain ⟨hΘ, -, -, -⟩ := hG.kin k hk l' hl'1 (by omega)
        refine hΘ.mono (Icc_subset_Icc ?_ le_rfl)
        change T.t (l' - 1) ≤ _; exact le_max_of_le_right (hmonoT (by omega))
    have hxns : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xi l' u‖)
        (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) := by
      have h := (hsm l' hl'k).2.2.2.mono hsub₁
      have e : (fun u ↦ ‖T.xi l' u‖) = fun u ↦ T.N l' * ‖T.xiN l' u‖ := by
        funext u; change ‖T.N l' • T.xiN l' u‖ = _
        rw [norm_smul, Real.norm_of_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T l').le]
      rw [e]; exact contDiffOn_const.mul h
    have hBs : ContDiffOn ℝ ∞ (fun u ↦ T.Theta l' u * ‖T.xi l' u‖)
        (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) :=
      hΘs.mul hxns
    have hBabs : ∀ u, |T.Theta l' u * ‖T.xi l' u‖| = T.Agrad l' u := fun u ↦ by
      rw [abs_mul, abs_norm]; rfl
    have hBne : ∀ u ∈ Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)), T.Theta l' u * ‖T.xi l' u‖ ≠ 0 := by
      grind
    have hlogeq : (fun u ↦ Real.log (T.Theta l' u * ‖T.xi l' u‖)) = fun u ↦
        Real.log (T.Agrad l' u) := by
      funext u; rw [← Real.log_abs, hBabs]
    have hlogs : ContDiffOn ℝ ∞ (fun u ↦ Real.log (T.Agrad l' u))
        (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) := by
      rw [← hlogeq]; exact hBs.log hBne
    refine ⟨hBs.mono hsubI, ?_⟩
    have hB := genRows_of_fan_aux_logrows (M := 8 * T.Aflat l') hab hWsub hW0
        (mul_nonneg (le_max_right Cl 0) hCm'0) _ (hBs.mono hsubI)
      (fun u hu ↦ hBne u (hsubI hu)) (fun u hu ↦ by rw [hBabs]; exact hAwin l' hl' u hu) n ?_
    · refine hB.mono le_rfl ?_ hWsub
      calc 8 * T.Aflat l' * (2 ^ n * K * (Cl' * Cm') + 1) ^ n =
            T.Aflat l' * (8 * cB) := by rw [hcB]; ring
        _ ≤ T.Aflat l' * max (8 * cB) (Real.sqrt 2 * cQ) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _)
              (staircase_facts_Apos_aux NStar T hG.core l').le
    intro i hi1 hin u hu
    rw [hlogeq, genRows_of_fan_aux_read hlogs ha₀0 ha₁ hab hb2 i u hu]
    have h := hlogA i hi1 hin k hk l' hl'k u (hIco u hu) (huT u hu)
    calc |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l' x)) (Ici 0) u| ≤
          Cl * T.Ufan l' k i := h
      _ ≤ Cl' * T.Ufan l' k i :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hFS.U_pos l' k i hl'k).le
      _ ≤ Cl' * (Cm' * W i) := mul_le_mul_of_nonneg_left (hmono' l' (l - 1) k i (by omega) hlk')
          (le_max_right _ _)
      _ = Cl' * Cm' * W i := by ring
  · exact ((hxl.mono hsubl).norm ℝ fun u hu ↦ (hnel u (hsubl hu)).1).inv
      fun u hu ↦ norm_ne_zero_iff.2 (hnel u (hsubl hu)).1
  · have hxnl : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN l u‖) (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) :=
      (hsm l hlk).2.2.2.mono hsub₁
    have hnel' : ∀ u ∈ Icc (max a₀ (T.t (k - 1))) (T.t (k + 1)), ‖T.xiN l u‖ ≠ 0 :=
      fun u hu ↦ norm_ne_zero_iff.2 (hnel u (hsubl (hsubN' hu))).1
    have hqs : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN l u‖⁻¹) (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) :=
      hxnl.inv hnel'
    have hsqrt2 : ((2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt 2 := by cas
    have hq := genRows_of_fan_aux_logrows (M := Real.sqrt 2) hab hWsub hW0 (le_max_right Cx 0) _
        (hqs.mono hsubI)
      (fun u hu ↦ inv_ne_zero (hnel' u (hsubI hu))) (fun u hu ↦ ?_) n ?_
    · refine hq.mono le_rfl ?_ hWsub
      calc Real.sqrt 2 * (2 ^ n * K * Cx' + 1) ^ n = Real.sqrt 2 * cQ := by rw [hcQ]
        _ ≤ max (8 * cB) (Real.sqrt 2 * cQ) := le_max_right _ _
    · have hfl := (hnel u (hsubl (hsubN' (hsubI hu)))).2
      rw [abs_of_pos (inv_pos.2 (norm_pos_iff.2 (hnel u (hsubl (hsubN' (hsubI hu)))).1)), ← hsqrt2]
      exact inv_anti₀ (by positivity) hfl
    · intro i hi1 hin u hu
      have hlogeq : (fun u ↦ Real.log (‖T.xiN l u‖⁻¹)) = fun u ↦ (-1) * Real.log ‖T.xiN l u‖ := by
        norm_num
      have hls : ContDiffOn ℝ ∞ (fun u ↦ Real.log ‖T.xiN l u‖)
          (Icc (max a₀ (T.t (k - 1))) (T.t (k + 1))) :=
        hxnl.log hnel'
      rw [hlogeq, iteratedDerivWithin_const_mul hu (uniqueDiffOn_Icc hab) (-1)
        (((hls.mono hsubI).of_le (by exact_mod_cast le_top)) u hu), abs_mul, abs_neg,
          abs_one, one_mul,
        genRows_of_fan_aux_read hls ha₀0 ha₁ hab hb2 i u hu]
      have h := hxin i hi1 hin k hk l hl1 hlk u (hIco u hu) (huT u hu)
      calc |iteratedDerivWithin i (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) u| ≤
            Cx * T.Ufan (l - 1) k i := h
        _ ≤ Cx' * W i := mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos i).le

/-- Weighted bounds on the coordinates of the site temperature gradient errors. -/
theorem genRows_of_fan_aux_errs {NStar : ℝ → ℝ} (T : TowerData κ Pr) (n : ℕ)
    (hG : GenRowsFacts NStar T n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : ℕ) (b : ℝ), 1 ≤ k → 1 ≤ l → l ≤ k → T.t k < b → b < T.t (k + 1) →
      (∀ l', l' < l → ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T l' u) (Icc (T.t (k - 1)) (T.t (k + 1)))) ∧
      (∀ l', 1 ≤ l' → l' < l →
        ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T l' u - T.Theta l' u • T.xi l' u)
          (Icc (T.t (k - 1)) (T.t (k + 1))) ∧
        ∀ j : Fin 2, Kit.Weight.Bdd (C * (T.psi0 (l' + 1) ^ 2 * T.Aflat l'))
          (fun i ↦ T.Ufan (l - 1) k i) n
          (fun u ↦ (Reg.siteG T l' u - T.Theta l' u • T.xi l' u) j) (Icc (T.t k) b)) := by
  have hFS0 := fan_sched NStar T hG.core
  obtain ⟨Ce, herr⟩ := hG.errG
  obtain ⟨Cm, hCm⟩ := hFS0.U_mono
  set Cm' : ℝ := max Cm 0
  have hmono' : ∀ l l' k a, l ≤ l' → l' ≤ k → T.Ufan l k a ≤ Cm' * T.Ufan l' k a :=
    fun l l' k a h1 h2 ↦
    (hCm l l' k a h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hFS0.U_pos l' k a h2).le)
  set Ce' : ℝ := max Ce 0
  have hCe'0 : 0 ≤ Ce' := le_max_right _ _
  refine ⟨8 * Ce' * Cm', by positivity, fun k l b hk hl1 hlk hab hb2 ↦ ?_⟩
  have hFS := fan_sched NStar T hG.core
  have hSF := hG.stair
  have hmonoT := hSF.t_strictMono.monotone
  have hbT : b < T.Tstar := hb2.trans (hSF.t_lt _)
  have htkk : T.t (k - 1) < T.t k := hSF.t_strictMono (by omega)
  have htk0 : 0 ≤ T.t (k - 1) := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
  have hIk : ∀ u ∈ Icc (T.t k) b, u ∈ T.I k := fun u hu ↦ ⟨hu.1, hu.2.trans hb2.le⟩
  have hIco : ∀ u ∈ Icc (T.t k) b, u ∈ Ico (T.t k) (T.t (k + 1)) :=
    fun u hu ↦ ⟨hu.1, hu.2.trans_lt hb2⟩
  have huT : ∀ u ∈ Icc (T.t k) b, u < T.Tstar := fun u hu ↦ hu.2.trans_lt hbT
  have hsubN : Icc (T.t k) b ⊆ Icc (T.t (k - 1)) (T.t (k + 1)) := Icc_subset_Icc htkk.le hb2.le
  have huTN : ∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)), u < T.Tstar :=
    fun u hu ↦ hu.2.trans_lt (hSF.t_lt _)
  have hlk' : l - 1 ≤ k := by omega
  set W : ℕ → ℝ := fun i ↦ T.Ufan (l - 1) k i
  have hGlts : ∀ m, 1 ≤ m → m ≤ l → ContDiffOn ℝ ∞ (T.Glt m) (Icc (T.t (k - 1)) (T.t (k + 1))) := by
    intro m hm1 hml
    obtain ⟨-, -, hG, -⟩ := hG.kin k hk m hm1 (by omega)
    refine hG.mono (Icc_subset_Icc ?_ le_rfl)
    change T.t (m - 1) ≤ _; exact hmonoT (by omega)
  have hGlt0 : ∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)), T.Glt 0 u = 0 := fun u hu ↦ by
    rw [hG.split 0 u (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (huTN u hu)]
    rfl
  have hti₁ : ∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)), ∀ i, i < l → T.t i ≤ u := fun u hu i hi ↦
    (hmonoT (show i ≤ k - 1 by omega)).trans hu.1
  have hsiteG_eq : ∀ l', l' < l → ∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)),
      Reg.siteG T l' u = T.Glt (l' + 1) u - T.Glt l' u := by
    intro l' hl' u hu
    rw [hG.split (l' + 1) u (fun i hi ↦ hti₁ u hu i (by omega)) (huTN u hu),
      hG.split l' u (fun i hi ↦ hti₁ u hu i (by omega)) (huTN u hu),
      Finset.sum_range_succ]
    abel
  have hsiteGs : ∀ l', l' < l →
      ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T l' u) (Icc (T.t (k - 1)) (T.t (k + 1))) := by
    intro l' hl'
    have h1 := hGlts (l' + 1) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · exact (h1.sub (contDiffOn_const (c := (0 : R2)))).congr fun u hu ↦ by
       rw [hsiteG_eq 0 hl' u hu, hGlt0 u hu]
    · exact (h1.sub (hGlts l' hl'1 (by omega))).congr fun u hu ↦ hsiteG_eq l' hl' u hu
  have hApos : ∀ l', 1 ≤ l' → l' < l → ∀ u ∈ Icc (T.t (k - 1)) (T.t (k + 1)), 0 < T.Agrad l' u := by
    intro l' hl'1 hl' u hu
    rcases le_or_gt (T.t k) u with h | h
    · exact hG.Apos k hk u ⟨h, hu.2⟩ l' (by omega)
    · have hk2 : 1 ≤ k - 1 := by omega
      have hu' : u ∈ Icc (T.t (k - 1)) (T.t (k - 1 + 1)) := by grind
      exact hG.Apos (k - 1) hk2 u hu' l' (by omega)
  have hAwin : ∀ l', 1 ≤ l' → l' < l → ∀ u ∈ Icc (T.t k) b, T.Agrad l' u ≤ 8 * T.Aflat l' := by
    intro l' hl'1 hl' u hu
    have hIL := hG.older k hk u (hIk u hu) l' hl'1 (by omega)
    have htl' : T.t l' ≤ u := (hmonoT (show l' ≤ k by omega)).trans hu.1
    have htIn' : T.tIn l' ≤ u := by
      change T.t (l' - 1) ≤ u; exact (hmonoT (show l' - 1 ≤ k by omega)).trans hu.1
    exact (hIL.A_window u ⟨htIn', le_rfl⟩ htl').2
  refine ⟨hsiteGs, fun l' hl'1 hl' ↦ ?_⟩
  obtain ⟨hΘ, hx, -, -⟩ := hG.kin k hk l' hl'1 (by omega)
  have hsub' : Icc (T.t (k - 1)) (T.t (k + 1)) ⊆ Icc (T.tIn l') (T.t (k + 1)) :=
    Icc_subset_Icc (show T.t (l' - 1) ≤ T.t (k - 1) from hmonoT (by omega)) le_rfl
  have hEs : ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T l' u - T.Theta l' u • T.xi l' u)
      (Icc (T.t (k - 1)) (T.t (k + 1))) :=
    (hsiteGs l' hl').sub ((hΘ.mono hsub').smul
      (show ContDiffOn ℝ ∞ (T.xi l') _ from ((hx.mono hsub').const_smul (T.N l'))))
  refine ⟨hEs, fun j i hi x hx ↦ ?_⟩
  have h1 := genRows_of_fan_aux_coord hab (hEs.mono hsubN) j i x hx
  have h2 := herr i hi k hk l' hl'1 (by omega) x (hIco x hx) (huT x hx)
  rw [← genRows_of_fan_aux_read hEs htk0 htkk hab hb2 i x hx] at h2
  have hA8 := hAwin l' hl'1 hl' x hx
  have hψ2 : 0 ≤ T.psi0 (l' + 1) ^ 2 := sq_nonneg _
  have hU0 := (hFS.U_pos l' k i (by omega)).le
  have hm := hmono' l' (l - 1) k i (by omega) hlk'
  have hAf0 : 0 ≤ 8 * T.Aflat l' := by linarith [staircase_facts_Apos_aux NStar T hG.core l']
  have hA0 := (hApos l' hl'1 hl' x (hsubN hx)).le
  calc |iteratedDerivWithin i (fun u ↦ (Reg.siteG T l' u - T.Theta l' u • T.xi l' u) j)
        (Icc (T.t k) b) x|
      ≤ ‖iteratedDerivWithin i (fun u ↦ Reg.siteG T l' u - T.Theta l' u • T.xi l' u)
        (Icc (T.t k) b) x‖ := h1
    _ ≤ Ce * T.psi0 (l' + 1) ^ 2 * T.Agrad l' x * T.Ufan l' k i := h2
    _ ≤ Ce' * T.psi0 (l' + 1) ^ 2 * T.Agrad l' x * T.Ufan l' k i := by
        have h0 : 0 ≤ T.psi0 (l' + 1) ^ 2 * T.Agrad l' x * T.Ufan l' k i :=
          mul_nonneg (mul_nonneg hψ2 hA0) hU0
        have := mul_le_mul_of_nonneg_right (le_max_left Ce 0) h0
        linarith
    _ ≤ Ce' * T.psi0 (l' + 1) ^ 2 * (8 * T.Aflat l') * T.Ufan l' k i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA8 (mul_nonneg hCe'0 hψ2)) hU0
    _ ≤ Ce' * T.psi0 (l' + 1) ^ 2 * (8 * T.Aflat l') * (Cm' * T.Ufan (l - 1) k i) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hCe'0 hψ2) hAf0)
    _ = 8 * Ce' * Cm' * (T.psi0 (l' + 1) ^ 2 * T.Aflat l') * T.Ufan (l - 1) k i := by ring

end SolutionConstruction
end BoussinesqBlowup
