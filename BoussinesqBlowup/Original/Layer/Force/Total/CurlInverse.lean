/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.CurlInversion.Basic

public import BoussinesqBlowup.Original.Layer.Force.QuadraticTransport
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.BogovskiiAnnulus
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.CurlInversion.Basic.Construction

/-!
# Hölder interpolation, the curl inverse and Lemma 4.8(e)

Proves Hölder interpolation between `C^k` norms (`holder_interpolation`) and builds the operator
`Rec` that inverts the curl with support in a ball, with Hölder bounds
(`exists_odd_curl_inverse_interpolation`). It then proves part (e) of Lemma 4.8
(`cnorm_advect_taylor_remainder_le`), the bound on the advection of the Taylor remainder by the
local velocity `uMfun` of each piece, with the Leibniz and envelope bounds
`abs_iteratedPartialDeriv_mul_le_pow_pow` and `envHyp_mul`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- A bound `r` on the `C^j` norm bounds every partial derivative of order at most `j` at every
point. -/
private theorem holder_interpolation_aux_pt {j : ℕ} {g : R2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : BoussinesqBlowup.cnorm j g ≤ ENNReal.ofReal r) (w : List (Fin 2))
    (hw : w.length ≤ j) (x : R2) :
    |iteratedPartialDeriv w g x| ≤ r := by
  rw [BoussinesqBlowup.cnorm, Analysis.cnormOn_univ] at h
  exact Analysis.abs_iterPartial_le_of_cnorm_le hr h w hw x

/-- The derivative of a function of the plane in coordinates, `DG(y) h = h₀ ∂₀G + h₁ ∂₁G`. -/
private theorem holder_interpolation_aux_fderiv (G : R2 → ℝ) (y h : R2) :
    fderiv ℝ G y h = h 0 * pd 0 G y + h 1 * pd 1 G y :=
  (fderiv_apply_eq_sum_smul_partialDeriv G y h).trans (Fin.sum_univ_two _)

/-- A differentiable function whose partial derivatives are at most `b` is `2b` Lipschitz. -/
private theorem holder_interpolation_aux_lip {G : R2 → ℝ} (hG : Differentiable ℝ G)
    {b : ℝ} (hb : 0 ≤ b)
    (hpd : ∀ (i : Fin 2) (z : R2), |pd i G z| ≤ b) (x y : R2) : |G x - G y| ≤ 2 * b * ‖x - y‖ := by
  have hbound : ∀ z ∈ (Set.univ : Set R2), ‖fderiv ℝ G z‖ ≤ 2 * b := by
    intro z _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [holder_interpolation_aux_fderiv, Real.norm_eq_abs]
    have h0 := abs_apply_le_norm v 0
    have h1 := abs_apply_le_norm v 1
    calc |v 0 * pd 0 G z + v 1 * pd 1 G z| ≤ |v 0 * pd 0 G z| + |v 1 * pd 1 G z| := abs_add_le _ _
      _ = |v 0| * |pd 0 G z| + |v 1| * |pd 1 G z| := by rw [abs_mul, abs_mul]
      _ ≤ ‖v‖ * b + ‖v‖ * b :=
          add_le_add (mul_le_mul h0 (hpd 0 z) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul h1 (hpd 1 z) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * b * ‖v‖ := by ring
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hG z) hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs] at this
  exact this

/-- The interpolation inequality behind Hölder bounds: `m ≤ 2a` and `m ≤ 2bd` give
`m ≤ 2 a^(1 - α) b^α d^α` for `0 < α < 1`. -/
private theorem holder_interpolation_aux_real {a b d m α : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hα : 0 < α) (hα1 : α < 1) (h1 : m ≤ 2 * a) (h2 : m ≤ 2 * b * d) :
    m ≤ 2 * a ^ (1 - α) * b ^ α * d ^ α := by
  rcases le_or_gt d (a / b) with hle | hgt
  · have hsplit : d ^ (1 - α) * d ^ α = d := by cas
    have hmono : d ^ (1 - α) ≤ (a / b) ^ (1 - α) := Real.rpow_le_rpow hd.le hle (by linarith)
    have e1 : b ^ α * b ^ (1 - α) = b := by rw [← Real.rpow_add hb]; norm_num
    have hval : b * (a / b) ^ (1 - α) = a ^ (1 - α) * b ^ α := by
      rw [Real.div_rpow ha.le hb.le, mul_div_assoc',
          div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hb _))]
      linear_combination (-(a ^ (1 - α))) * e1
    calc m ≤ 2 * b * d := h2
      _ = 2 * (b * d ^ (1 - α)) * d ^ α := by nlinarith
      _ ≤ 2 * (b * (a / b) ^ (1 - α)) * d ^ α := by gcongr
      _ = 2 * a ^ (1 - α) * b ^ α * d ^ α := by rw [hval]; ring
  · have hab : 0 < a / b := div_pos ha hb
    have hsplit : d ^ (-α) * d ^ α = 1 := by cas
    have hmono : d ^ (-α) ≤ (a / b) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hab hgt.le (by linarith)
    have e2 : a ^ (1 - α) * a ^ α = a := by rw [← Real.rpow_add ha]; norm_num
    have hval : a * (a / b) ^ (-α) = a ^ (1 - α) * b ^ α := by
      rw [Real.rpow_neg hab.le, Real.div_rpow ha.le hb.le, inv_div, mul_div_assoc',
        div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos ha _))]
      linear_combination (-(b ^ α)) * e2
    calc m ≤ 2 * a * 1 := by linarith
      _ = 2 * (a * d ^ (-α)) * d ^ α := by nlinarith
      _ ≤ 2 * (a * (a / b) ^ (-α)) * d ^ α := by gcongr
      _ = 2 * a ^ (1 - α) * b ^ α * d ^ α := by rw [hval]; ring

/-- Hölder interpolation between `C^k` norms: for a smooth `F` and `0 < α < 1`, the `C^(k', α)` norm
is at most `3 ‖F‖_(C^k') ^ (1 - α) ‖F‖_(C^(k'+1)) ^ α`. -/
theorem holder_interpolation (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F) (k' : ℕ) (α : ℝ) (hα : 0 < α)
    (hα1 : α < 1) :
    BoussinesqBlowup.cHolderNorm k' α F ≤
      3 * BoussinesqBlowup.cnorm k' F ^ (1 - α) * BoussinesqBlowup.cnorm (k' + 1) F ^ α := by
  set A := BoussinesqBlowup.cnorm k' F with hAdef
  set B := BoussinesqBlowup.cnorm (k' + 1) F with hBdef
  have h1α : 0 < 1 - α := by linarith
  have hAB : A ≤ B := by
    rw [hAdef, hBdef]; unfold BoussinesqBlowup.cnorm Analysis.cnormOn
    exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (Nat.le_succ_of_le hw) le_rfl
  rcases eq_or_ne A ⊤ with hAtop | hAtop
  · have hBtop : B = ⊤ := top_unique (hAtop ▸ hAB)
    have htop : (3 : ℝ≥0∞) * ⊤ ^ (1 - α) * ⊤ ^ α = ⊤ := by cas
    rw [hAtop, hBtop, htop]
    exact le_top
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hFz : ∀ x, F x = 0 := by
      intro x
      have h := holder_interpolation_aux_pt (le_refl (0 : ℝ))
        (by rw [← hAdef, hA0, ENNReal.ofReal_zero]) [] (Nat.zero_le k') x
      simpa [BoussinesqBlowup.iteratedPartialDeriv_word_pd] using h
    have hF0 : F = fun _ ↦ (0 : ℝ) := funext hFz
    have hIP : ∀ w : List (Fin 2), iteratedPartialDeriv w F = fun _ ↦ (0 : ℝ) := by
      intro w; rw [hF0]; exact Analysis.iterPartial_zero w
    have hsemi : ∀ w : List (Fin 2),
        BoussinesqBlowup.holderSeminormOn univ α (iteratedPartialDeriv w F) = 0 := by
      intro w; rw [hIP w]; simp [BoussinesqBlowup.holderSeminormOn]
    have hL : BoussinesqBlowup.cHolderNorm k' α F = 0 := by
      unfold BoussinesqBlowup.cHolderNorm BoussinesqBlowup.cHolderNormOn
      rw [show Analysis.cnormOn univ k' F = A from rfl, hA0, zero_add]
      simp [hsemi]
    rw [hL]; exact bot_le
  rcases eq_or_ne B ⊤ with hBtop | hBtop
  · have hApos : 0 < A ^ (1 - α) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop
    have htop : (3 : ℝ≥0∞) * A ^ (1 - α) * ⊤ ^ α = ⊤ := by
      rw [ENNReal.top_rpow_of_pos hα]
      exact ENNReal.mul_top (mul_ne_zero (by norm_num) hApos.ne')
    rw [hBtop, htop]
    exact le_top
  set a := A.toReal
  set b := B.toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAtop
  have hab : a ≤ b := ENNReal.toReal_mono hBtop hAB
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hAa : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAtop).symm
  have hBb : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hBtop).symm
  have hptA : ∀ w : List (Fin 2), w.length ≤ k' → ∀ x, |iteratedPartialDeriv w F x| ≤ a :=
    fun w hw x ↦ holder_interpolation_aux_pt ha.le (by rw [← hAdef, hAa]) w hw x
  have hptB : ∀ w : List (Fin 2), w.length ≤ k' + 1 → ∀ x, |iteratedPartialDeriv w F x| ≤ b :=
    fun w hw x ↦ holder_interpolation_aux_pt hb.le (by rw [← hBdef, hBb]) w hw x
  set Rr : ℝ := 2 * a ^ (1 - α) * b ^ α with hRr
  have hRr0 : 0 ≤ Rr := by positivity
  have hquot : ∀ w : List (Fin 2), w.length = k' → ∀ x y : R2, x ≠ y →
      |iteratedPartialDeriv w F x - iteratedPartialDeriv w F y| ≤ Rr * ‖x - y‖ ^ α := by
    intro w hw x y hxy
    set G := iteratedPartialDeriv w F with hGdef
    have hGs : ContDiff ℝ ∞ G := by
      rw [hGdef]; exact contDiff_top_iteratedPartialDeriv hF w
    have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
    have hG0 : ∀ z, |G z| ≤ a := fun z ↦ hptA w hw.le z
    have hG1 : ∀ (i : Fin 2) (z : R2), |pd i G z| ≤ b := fun i z ↦
      hptB (i :: w) (by simp [hw]) z
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have m1 : |G x - G y| ≤ 2 * a := by grind
    have m2 := holder_interpolation_aux_lip hGd hb.le hG1 x y
    have := holder_interpolation_aux_real ha hb hd hα hα1 m1 m2
    rw [hRr]; linarith
  have hsemi : ∀ w : List (Fin 2), w.length = k' →
      BoussinesqBlowup.holderSeminormOn univ α (iteratedPartialDeriv w F) ≤ ENNReal.ofReal Rr := by
    intro w hw
    unfold BoussinesqBlowup.holderSeminormOn
    refine iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ iSup_le fun hxy ↦ ?_
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd α)).ne'
      ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hRr0,
      show ((‖iteratedPartialDeriv w F x - iteratedPartialDeriv w F y‖₊ : ℝ≥0∞)) =
        ENNReal.ofReal ‖iteratedPartialDeriv w F x - iteratedPartialDeriv w F y‖
        from (ofReal_norm _).symm,
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs]
    exact hquot w hw x y hxy
  have hLHS : BoussinesqBlowup.cHolderNorm k' α F ≤ ENNReal.ofReal a + ENNReal.ofReal Rr := by
    unfold BoussinesqBlowup.cHolderNorm BoussinesqBlowup.cHolderNormOn
    refine add_le_add ?_ (iSup₂_le fun w hw ↦ hsemi w hw)
    rw [show Analysis.cnormOn univ k' F = A from rfl, hAa]
  have haa : a ≤ a ^ (1 - α) * b ^ α := by
    calc a = a ^ (1 - α) * a ^ α := by rw [← Real.rpow_add ha]; norm_num
      _ ≤ a ^ (1 - α) * b ^ α := by gcongr
  have hreal : a + Rr ≤ 3 * a ^ (1 - α) * b ^ α := by rw [hRr]; linarith
  have hRHS : ENNReal.ofReal (3 * a ^ (1 - α) * b ^ α) = 3 * A ^ (1 - α) * B ^ α := by
    rw [hAa, hBb, ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hb,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  calc BoussinesqBlowup.cHolderNorm k' α F ≤ ENNReal.ofReal a + ENNReal.ofReal Rr := hLHS
    _ = ENNReal.ofReal (a + Rr) := (ENNReal.ofReal_add ha.le hRr0).symm
    _ ≤ ENNReal.ofReal (3 * a ^ (1 - α) * b ^ α) := ENNReal.ofReal_le_ofReal hreal
    _ = 3 * A ^ (1 - α) * B ^ α := hRHS

/-- The curl inverse with support in a ball. For each radius `Rad > 0` there is an operator
`Rec`, linear on the data of Lemma 0.2, sending a datum `F` to an odd field smooth and supported
in the ball of radius `2 Rad` with `curl (Rec F) = F`. It gains one derivative in Hölder norms, and
its `C^(k'+1)` norm is bounded by the interpolation `‖F‖_(C^k') ^ (1 - α) ‖F‖_(C^(k'+1)) ^ α` and
its `C^k` norm by `‖F‖_(C^k)`, with constants depending on the orders. -/
theorem exists_odd_curl_inverse_interpolation (Rad : ℝ) (hRad : 0 < Rad) :
    ∃ Rec : (R2 → ℝ) → (R2 → R2),
      (∀ F₁ F₂ : R2 → ℝ, ∀ a b : ℝ, CurlInversion.EvenMeanZeroData Rad F₁ →
        CurlInversion.EvenMeanZeroData Rad F₂ →
          Rec (a • F₁ + b • F₂) = a • Rec F₁ + b • Rec F₂) ∧
      (∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData Rad F →
          IsSmoothSupportedIn (Metric.ball (0 : R2) (2 * Rad)) (Rec F) ∧
          CurlInversion.IsOddField (Rec F) ∧
          ∀ x, curl2 (Rec F) x = F x) ∧
      (∀ (k' : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ C : ℝ≥0, ∀ F : R2 → ℝ,
        CurlInversion.EvenMeanZeroData Rad F →
          ∀ i : Fin 2, BoussinesqBlowup.cHolderNorm (k' + 1) α (fun x ↦ Rec F x i) ≤
            C * BoussinesqBlowup.cHolderNorm k' α F) ∧
      (∀ (k' : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ C : ℝ≥0, ∀ F : R2 → ℝ,
        CurlInversion.EvenMeanZeroData Rad F →
          ∀ i : Fin 2, BoussinesqBlowup.cnorm (k' + 1) (fun x ↦ Rec F x i) ≤
            C * BoussinesqBlowup.cnorm k' F ^ (1 - α) * BoussinesqBlowup.cnorm (k' + 1) F ^ α) ∧
      (∀ k : ℕ, ∃ C : ℝ≥0, ∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData Rad F →
          ∀ i : Fin 2, BoussinesqBlowup.cnorm k (fun x ↦ Rec F x i) ≤
            C * BoussinesqBlowup.cnorm k F) := by
  have hB := Lit.bogovskii_annulus_R2
  have hP := Lit.potential_theory_R2
  obtain ⟨Rec, hlin, hprop, hhold, C₀, hC0⟩ := CurlInversion.exists_odd_curl_inverse hB hP Rad hRad
  have hmono : ∀ (k : ℕ) (g : R2 → ℝ), BoussinesqBlowup.cnorm k g ≤
      BoussinesqBlowup.cnorm (k + 1) g := by
    intro k g
    unfold BoussinesqBlowup.cnorm Analysis.cnormOn
    exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (Nat.le_succ_of_le hw) le_rfl
  have hint : ∀ (k' : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ C : ℝ≥0, ∀ F : R2 → ℝ,
      CurlInversion.EvenMeanZeroData Rad F →
      ∀ i : Fin 2, BoussinesqBlowup.cnorm (k' + 1) (fun x ↦ Rec F x i) ≤
        C * BoussinesqBlowup.cnorm k' F ^ (1 - α) * BoussinesqBlowup.cnorm (k' + 1) F ^ α := by
    intro k' α hα hα1
    obtain ⟨C, hC⟩ := hhold k' α hα hα1
    refine ⟨C * 3, fun F hF i ↦ ?_⟩
    have hFs : ContDiff ℝ ∞ F := hF.smooth.1
    calc BoussinesqBlowup.cnorm (k' + 1) (fun x ↦ Rec F x i)
        ≤ BoussinesqBlowup.cHolderNorm (k' + 1) α (fun x ↦ Rec F x i) := by
          unfold BoussinesqBlowup.cHolderNorm BoussinesqBlowup.cHolderNormOn BoussinesqBlowup.cnorm
          exact le_self_add
      _ ≤ C * BoussinesqBlowup.cHolderNorm k' α F := hC F hF i
      _ ≤ C * (3 * BoussinesqBlowup.cnorm k' F ^ (1 - α) * BoussinesqBlowup.cnorm (k' + 1) F ^ α) :=
          mul_le_mul_right (holder_interpolation F hFs k' α hα hα1) _
      _ = ((C * 3 : ℝ≥0) : ℝ≥0∞) * BoussinesqBlowup.cnorm k' F ^ (1 - α) *
            BoussinesqBlowup.cnorm (k' + 1) F ^ α := by cas
  refine ⟨Rec, hlin, hprop, hhold, hint, ?_⟩
  intro k
  rcases k with _ | k'
  · exact ⟨C₀, hC0⟩
  · obtain ⟨C, hC⟩ := hint k' (1 / 2) (by norm_num) (by norm_num)
    refine ⟨C, fun F hF i ↦ ?_⟩
    have h := hC F hF i
    have hAB := hmono k' F
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at h
    calc BoussinesqBlowup.cnorm (k' + 1) (fun x ↦ Rec F x i)
        ≤ C * BoussinesqBlowup.cnorm k' F ^ (1 / 2 : ℝ) * BoussinesqBlowup.cnorm (k' + 1) F ^
          (1 / 2 : ℝ) := h
      _ ≤ C * BoussinesqBlowup.cnorm (k' + 1) F ^ (1 / 2 : ℝ) *
            BoussinesqBlowup.cnorm (k' + 1) F ^ (1 / 2 : ℝ) :=
          mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hAB (by norm_num)) _) _
      _ = C * BoussinesqBlowup.cnorm (k' + 1) F := by
          rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num

/-- For `0 < β ≤ 1/80`, `m₀ = ⌊1/(8β)⌋ - 10` and `M = ⌈1/β²⌉`, the exponent `β + 2 m₀ - 2βM` is at
most `-3`. -/
theorem beta_add_two_m0_sub_le (β : ℝ) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : m0 = Nat.floor (1 / (8 * β)) - 10) (hM : M = Nat.ceil (1 / β ^ 2)) :
    β + 2 * (m0 : ℝ) - 2 * β * M ≤ -3 := by
  have hβu : β * (1 / β) = 1 := mul_one_div_cancel hβ0.ne'
  have hu : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have h1 : (m0 : ℝ) ≤ (1 / β) / 8 := by
    have : (m0 : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by rw [hm0]; exact_mod_cast Nat.sub_le _ _
    have h' : (Nat.floor (1 / (8 * β)) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
    have e : 1 / (8 * β) = (1 / β) / 8 := by ring
    linarith
  have h2 : (1 / β) ^ 2 ≤ (M : ℝ) := by rw [hM, one_div_pow]; exact Nat.le_ceil _
  have h3 : 2 * (1 / β) ≤ 2 * β * M := by nlinarith
  linarith

/-- Derivative bounds for a Taylor remainder: if `f - jet_Mβ f` has the Taylor bound
`CT A ‖y‖ ^ (Mβ + 1 - |w|)` on the unit ball, then its partial derivatives are smooth and bounded on
the ball of radius `2ℓ'` by `CT A (2ℓ') ^ (Mβ - m)` in order `m ≤ Mβ`. -/
theorem abs_deriv_pd_taylor_remainder_le (Mβ : ℕ) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (f : R2 → ℝ) (A : ℝ) (hA0 : 0 ≤ A) (hf : ContDiff ℝ ∞ f)
    (hfb : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A)
    (i : Fin 2) (ℓ' : ℝ) (hℓ0 : 0 < ℓ') (hℓ : 2 * ℓ' ≤ 1) (m : ℕ) (hm : m ≤ Mβ) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i (fun x ↦ f x - Analysis.taylorTrunc Mβ f x)) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (pd i (fun x ↦ f x - Analysis.taylorTrunc Mβ f x)) y| ≤
        (CT * A * (2 * ℓ') ^ Mβ) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hTs : ContDiff ℝ ∞ (Analysis.taylorTrunc Mβ f) := brace_split_aux_taylor Mβ _
  have hRs : ContDiff ℝ ∞ (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) := hf.sub hTs
  refine ⟨contDiff_top_iteratedPartialDeriv hRs [i], fun v hv y hy ↦ ?_⟩
  rw [iteratedPartialDeriv_pd i _ v]
  have hy2 : ‖y‖ < 2 * ℓ' := by simpa using hy
  have hy1 : ‖y‖ ≤ 1 := by linarith
  have hvM' : v.length ≤ Mβ := hv.trans hm
  have hvM : (v ++ [i]).length ≤ Mβ + 1 := by simp; omega
  have h1 := hCT f A hA0 hf hfb (v ++ [i]) hvM y hy1
  have hlen : Mβ + 1 - (v ++ [i]).length = Mβ - v.length := by simp
  rw [hlen] at h1
  have hpow : ‖y‖ ^ (Mβ - v.length) ≤ (2 * ℓ') ^ Mβ * ((2 * ℓ')⁻¹) ^ v.length := by
    calc ‖y‖ ^ (Mβ - v.length) ≤
          (2 * ℓ') ^ (Mβ - v.length) := pow_le_pow_left₀ (norm_nonneg _) hy2.le _
      _ = (2 * ℓ') ^ Mβ * ((2 * ℓ')⁻¹) ^ v.length := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
              Nat.sub_add_cancel hvM']
  calc |iteratedPartialDeriv (v ++ [i]) (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y|
      ≤ CT * A * ‖y‖ ^ (Mβ - v.length) := h1
    _ ≤ CT * A * ((2 * ℓ') ^ Mβ * ((2 * ℓ')⁻¹) ^ v.length) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The Taylor bounds of `S4Hyp` on the background velocity give `C^k` bounds `2 P ^ (Mβ + 3)` on
the background vorticity on the ball of radius 2, for `k ≤ Mβ + 1`. -/
private theorem cnormOn_Om_le_of_cnormOn_U_le {B : Background} (hwf : B.WellFormed) {P : ℝ}
    (hP1 : 1 ≤ P) (M m0 Mβ : ℕ)
    (hMβ : Mβ + 2 ≤ m0 + 2 + (M + 1) * (2 * M + 2))
    (hU : ∀ t ∈ Icc B.tIn B.τ, ∀ (i : Fin 2), ∀ k ≤ m0 + 2 + (M + 1) * (2 * M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x i) ≤
        ENNReal.ofReal (P ^ (k + 1)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Om t) ≤
      ENNReal.ofReal (2 * P ^ (Mβ + 3)) := by
  intro k hk
  have hUs : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ B.U t y k) := fun k ↦
    contDiff_infty.mpr fun n ↦ contDiff_U_component B hwf t ht k n
  have hOmf : B.Om t = fun x ↦
      pd 0 (fun y ↦ B.U t y 1) x + (-1 : ℝ) * pd 1 (fun y ↦ B.U t y 0) x := by
    funext x; rw [hwf.Om_eq t ht x]; simp [curl2]; ring
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 (fun y ↦ B.U t y 1)) :=
    contDiff_top_iteratedPartialDeriv (hUs 1) [0]
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 (fun y ↦ B.U t y 0)) :=
    contDiff_top_iteratedPartialDeriv (hUs 0) [1]
  rw [hOmf, Analysis.iterPartial_add (hp0.of_le (by exact_mod_cast le_top))
    ((contDiff_const.mul hp1).of_le (by exact_mod_cast le_top)) w le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  have hb : ∀ (k' j : Fin 2), |iteratedPartialDeriv w (pd j (fun y ↦ B.U t y k')) x| ≤
      P ^ (Mβ + 3) := by
    intro k' j
    rw [iteratedPartialDeriv_pd j _ w]
    have h1 := hU t ht k' (w.length + 1) (by omega)
    have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) h1
        (w ++ [j]) (by simp) x hx
    exact h2.trans (pow_le_pow_right₀ hP1 (by omega))
  calc |iteratedPartialDeriv w (pd 0 fun y ↦ B.U t y 1) x +
        -1 * iteratedPartialDeriv w (pd 1 fun y ↦ B.U t y 0) x|
      ≤ |iteratedPartialDeriv w (pd 0 fun y ↦ B.U t y 1) x| +
        |(-1 : ℝ) * iteratedPartialDeriv w (pd 1 fun y ↦ B.U t y 0) x| :=
        abs_add_le _ _
    _ ≤ P ^ (Mβ + 3) + P ^ (Mβ + 3) := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hb 1 0) (hb 0 1)
    _ = 2 * P ^ (Mβ + 3) := by ring

/-- The local velocity `uMfun` of a presentation vanishes off any closed set off which all its
coefficients vanish. -/
theorem uMfun_eq_zero_off {Kc : Set R2} (hK : IsClosed Kc) (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ)
    {P : Analysis.Pres} {t : ℝ} (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, P.g l sl t x = 0) :
    ∀ x ∉ Kc, uMfun M X N P t x = 0 := by
  have hK1 : ∀ (g : R2 → ℝ), (∀ x ∉ Kc, g x = 0) → ∀ (φl : R2 → ℝ) (ϑ : ℝ), ∀ x ∉ Kc,
      uK N φl ϑ g M x = 0 := by
    intro g hg φl ϑ
    have hA : ∀ x ∉ Kc, parAK N φl g M x = 0 := fun x hx ↦ by
      unfold parAK; exact Finset.sum_eq_zero fun k _ ↦ parA_eq_zero_off hK hg N φl k x hx
    have hψ : ∀ x ∉ Kc, psiK N φl ϑ g M x = 0 := fun x hx ↦ by
      unfold psiK; rw [hA x hx]; simp
    intro x hx
    have hD := fderiv_eq_zero_of_eq_zero_off hK hψ x hx
    unfold uK perpGrad pd
    rw [hD]
    simp
  intro x hx
  unfold uMfun
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ hK1 _ (h l q) _ _ x hx

/-- Arithmetic for `uMf_smooth_bound`: the frozen part and the expansion remainder of the local
velocity of a piece add up to at most `Cu L ^ Cu N ^ (β + m)`. -/
private theorem uMf_arith (m M e : ℕ)
    (N L β g ρ T C γ CX G0 ν Lc C₀ ϑ LZ lam Cg Dc Cu : ℝ)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hβ0 : 0 < β) (hβ1 : 2 * β ≤ 1) (hg1 : 1 ≤ g)
    (hgL : g ≤ L ^ max Cg 0)
    (hρg : ρ ≤ g) (hT1 : 1 ≤ T) (hC0 : 0 ≤ C) (hγ0 : 0 ≤ γ + CX) (hγg : γ + CX ≤ 2 * g)
    (hG0 : G0 = ν * Lc * (C₀ * L ^ C₀) * ϑ) (hν0 : 0 ≤ ν) (hνle : ν ≤ N * g) (hϑ0 : 0 ≤ ϑ)
    (hϑle : ϑ ≤ 2 * N ^ (-1 + β)) (hLc0 : 0 ≤ Lc) (hC₀1 : 1 ≤ C₀) (hLZ0 : 0 ≤ LZ)
    (hLZ : LZ + 1 ≤ 2 ^ (M + 1))
    (hlam : lam = N ^ (2 * β))
    (hDc : Dc = 4 * 2 ^ (M + 1) * (C * 2 ^ e * (2 * Lc * C₀ * (2 * 2 ^ (M + 1)) ^ m)))
    (hCu : Cu = 4 * T + Dc + (max Cg 0 * ((e : ℝ) + 2) + C₀ + T)) :
    2 * (2 * ρ * (T * L ^ T * N ^ (β + m))) +
        4 * (LZ + 1) * (C * (γ + CX) ^ e * (G0 * (2 * N * (LZ + 1)) ^ m * (lam / N) ^ (M + 1))) ≤
      Cu * L ^ Cu * N ^ (β + m) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hmax0 : 0 ≤ max Cg 0 := le_max_right _ _
  have hNβm : 0 ≤ N ^ (β + m) := Real.rpow_nonneg hN0.le _
  have hDc0 : 0 ≤ Dc := by rw [hDc]; positivity
  have hLCu : 0 ≤ L ^ Cu := Real.rpow_nonneg hL0 _
  have heT : max Cg 0 + T ≤ Cu := by
    rw [hCu]
    have : max Cg 0 ≤ max Cg 0 * ((e : ℝ) + 2) := le_mul_of_one_le_right hmax0 (by linarith)
    linarith
  have heD : max Cg 0 * (((e + 1 : ℕ) : ℝ)) + C₀ ≤ Cu := by grind
  have hu : 2 * (2 * ρ * (T * L ^ T * N ^ (β + m))) ≤ 4 * T * L ^ Cu * N ^ (β + m) := by
    have h1 : ρ * L ^ T ≤ L ^ Cu := by
      calc ρ * L ^ T ≤ g ^ 1 * L ^
            T := by rw [pow_one]; exact mul_le_mul_of_nonneg_right hρg (Real.rpow_nonneg hL0 _)
        _ ≤ L ^ (max Cg 0 * ((1 : ℕ) : ℝ) + T) := pow_mul_rpow_le_rpow g L Cg T 1 hg0 hgL hL1
        _ ≤ L ^ Cu := Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
    calc 2 * (2 * ρ * (T * L ^ T * N ^ (β + m))) = 4 * T * (ρ * L ^ T) * N ^ (β + m) := by ring
      _ ≤ 4 * T * L ^ Cu * N ^ (β + m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hNβm
  have hlamN : (lam / N) ^ (M + 1) ≤ 1 := by
    have h1 : lam ≤ N := by
      rw [hlam]; nth_rw 2 [← Real.rpow_one N]; exact Real.rpow_le_rpow_of_exponent_le hN1 hβ1
    have h0 : 0 ≤ lam / N := div_nonneg (by rw [hlam]; exact Real.rpow_nonneg hN0.le _) hN0.le
    exact pow_le_one₀ h0 ((div_le_one hN0).mpr h1)
  have hlamN0 : 0 ≤ (lam / N) ^ (M + 1) :=
    pow_nonneg (div_nonneg (by rw [hlam]; exact Real.rpow_nonneg hN0.le _) hN0.le) _
  have hγe : (γ + CX) ^ e ≤ 2 ^ e * g ^ e := by rw [← mul_pow]; exact pow_le_pow_left₀ hγ0 hγg _
  have hG0le : G0 ≤ 2 * Lc * C₀ * (g * L ^ C₀ * (N * N ^ (-1 + β))) := by
    rw [hG0]
    calc ν * Lc * (C₀ * L ^ C₀) * ϑ ≤ (N * g) * Lc * (C₀ * L ^ C₀) * (2 * N ^ (-1 + β)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνle hLc0)
            (mul_nonneg hC₀0 (Real.rpow_nonneg hL0 _))) hϑle hϑ0 (by positivity)
      _ = 2 * Lc * C₀ * (g * L ^ C₀ * (N * N ^ (-1 + β))) := by ring
  have hG00 : 0 ≤ G0 := by
    rw [hG0]; exact mul_nonneg (mul_nonneg (mul_nonneg hν0 hLc0) (by positivity)) hϑ0
  have hLm : (2 * N * (LZ + 1)) ^ m ≤ (2 * 2 ^ (M + 1)) ^ m * N ^ (m : ℝ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) * 2 ^ (M + 1)) m,
        ← Real.mul_rpow (by positivity) hN0.le, Real.rpow_natCast]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hNexp : N * N ^ (-1 + β) * N ^ (m : ℝ) = N ^ (β + m) := by
    rw [← Real.rpow_one N, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0]
    norm_num
  have hgam : g ^ (e + 1) * L ^ C₀ ≤ L ^ Cu :=
    (pow_mul_rpow_le_rpow g L Cg C₀ (e + 1) hg0 hgL hL1).trans
      (Real.rpow_le_rpow_of_exponent_le hL1 heD)
  have hD :
      4 * (LZ + 1) * (C * (γ + CX) ^ e * (G0 * (2 * N * (LZ + 1)) ^ m * (lam / N) ^ (M + 1))) ≤
      Dc * L ^ Cu * N ^ (β + m) := by
    calc 4 * (LZ + 1) * (C * (γ + CX) ^ e * (G0 * (2 * N * (LZ + 1)) ^ m * (lam / N) ^ (M + 1)))
        ≤ 4 * 2 ^ (M + 1) * (C * (2 ^ e * g ^ e) *
            ((2 * Lc * C₀ * (g * L ^ C₀ * (N * N ^ (-1 + β)))) *
              ((2 * 2 ^ (M + 1)) ^ m * N ^ (m : ℝ)) * 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hLZ (by norm_num)) ?_ (by positivity)
              (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left hγe hC0) ?_ (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul hG0le hLm (by positivity) (by positivity)) hlamN hlamN0
              (by positivity)
      _ = Dc * (g ^ (e + 1) * L ^ C₀) * (N * N ^ (-1 + β) * N ^ (m : ℝ)) := by rw [hDc]; ring
      _ ≤ Dc * L ^ Cu * N ^ (β + m) := by
          rw [hNexp]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgam hDc0) hNβm
  have hsum : 4 * T + Dc ≤ Cu := by
    rw [hCu]
    have : 0 ≤ max Cg 0 * ((e : ℝ) + 2) + C₀ + T := by positivity
    linarith
  calc _ ≤ 4 * T * L ^ Cu * N ^ (β + m) + Dc * L ^ Cu * N ^ (β + m) := add_le_add hu hD
    _ = (4 * T + Dc) * (L ^ Cu * N ^ (β + m)) := by ring
    _ ≤ Cu * (L ^ Cu * N ^ (β + m)) := mul_le_mul_of_nonneg_right hsum (mul_nonneg hLCu hNβm)
    _ = Cu * L ^ Cu * N ^ (β + m) := by ring

/-- Above a threshold, the local velocity `uMf` of piece `j`, `1 ≤ j ≤ M`, is smooth, supported in
the ball of radius `γ* ℓ`, and has `C^m₀` norm at most `Cu (log N) ^ Cu N ^ (β + m₀)`. -/
private theorem uMf_smooth_bound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x i) ∧
        tsupport (fun x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (fun x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + p.m0)) := by
  have hP := Lit.potential_theory_R2
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 1, le_rfl, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ x : ℝ, x = ((Mβ : ℝ) + 1) * 2 ^ Mβ := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  obtain ⟨C, hC0, e, hU⟩ := exists_velCnorm_biotSavart_realOm_sub_uMfun_le mβ Mβ
  obtain ⟨N₁, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₂, henvs⟩ := piece_vorticity_envHyp Pr β Cg
  obtain ⟨N₃, hupto⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨C₀, hC₀1, hC₀⟩ := hupto Mβ (mβ + 2 * Mβ + 2)
  obtain ⟨N₄, htar⟩ := exists_piece_cnorm_targets Pr β Cg
  obtain ⟨T, hT1, hT⟩ := htar mβ Mβ
  obtain ⟨Dc, hDc⟩ : ∃ x : ℝ, x =
      4 * 2 ^ (Mβ + 1) * (C * 2 ^ e * (2 * Lc * C₀ * (2 * 2 ^ (Mβ + 1)) ^ mβ)) :=
    ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ x : ℝ, x = 4 * T + Dc + (max Cg 0 * ((e : ℝ) + 2) + C₀ + T) := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := zero_le_one.trans hC₀1
  have hDc0 : 0 ≤ Dc := by rw [hDc]; positivity
  have hCu1 : 1 ≤ Cu := by
    rw [hCu]
    have : 0 ≤ max Cg 0 * ((e : ℝ) + 2) + C₀ + T := by positivity
    linarith
  refine ⟨max (max N₁ N₂) (max N₃ N₄), Cu, hCu1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j hj1 hjM t ht i
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hN3 : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  obtain ⟨hm0e, hMe, -, -⟩ := layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hjM' : j ≤ Mβ := hM ▸ hjM
  have hLcEq : ((p.M : ℝ) + 1) * 2 ^ p.M = Lc := by rw [hLc, hM]
  have h2eq : (2 : ℝ) ^ (p.M + 1) = 2 ^ (Mβ + 1) := by rw [hM]
  have hNpos := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hγpos : 0 < p.gammaStar := by
    unfold LayerParams.gammaStar; exact div_pos (by norm_num) hG.psi0_pos
  obtain ⟨hν0, hνle⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hell1 : p.ell ≤ 1 := by
    unfold LayerParams.ell
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1' (by have := p.β_pos; linarith)
  have hellpos := p.ell_pos
  have hρ0 : 0 < p.gammaStar * p.ell := mul_pos hγpos hellpos
  have hρΓ : p.gammaStar * p.ell ≤ p.gauge Cg := by
    calc p.gammaStar * p.ell ≤ p.gammaStar * 1 := mul_le_mul_of_nonneg_left hell1 hγpos.le
      _ ≤ p.gauge Cg := by rw [mul_one]; exact hG.gammaStar
  obtain ⟨-, -, -, hϑ0, hϑle⟩ := envScale_bounds p R hA t ht j hj1 hN1'
  have hPh0 := hphase p hpβ hN1 R K Nprev hG hS t ht
  have hPh : PhaseHyp (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    (congrArg (fun n ↦ PhaseHyp (R.X t) n p.gammaStar K.CX (p.gammaStar * p.ell)) hM).mp hPh0
  have hγCX0 : 0 ≤ p.gammaStar + K.CX := by linarith [hPh.one_le_γ, hPh.CX_pos]
  have hγCX : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith [hG.gammaStar, hG.CX]
  have hUp := hC₀ p hpβ hN3 R K Nprev hG hS hA j hj1 hjM'
  obtain ⟨⟨hzZ, hLZ, hEnvZ⟩, -⟩ :=
    henvs p hpβ hN2 R K Nprev hG hS hA C₀ hC₀1 j (mβ + 2 * Mβ + 2) hj1 hjM hUp t ht
  have hLZ' := hLZ.trans (le_of_eq h2eq)
  set G0 : ℝ := B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
    (R.growth t * p.thetaSeed) with hG0
  have hG0eq : G0 = B.nu κ p.N * Lc * (C₀ * Real.log p.N ^ C₀) * (R.growth t * p.thetaSeed) := by
    rw [hG0, hLcEq]
  have hCG : 0 ≤ C₀ * Real.log p.N ^ C₀ :=
    mul_nonneg hC₀0 (Real.rpow_nonneg (le_trans zero_le_one hlog) _)
  have hG00 : 0 ≤ G0 := mul_nonneg (mul_nonneg (mul_nonneg hν0 (by positivity)) hCG) hϑ0
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  obtain ⟨hFs, hFc, hFts, hDsm, hDb⟩ := hU R.X t p.gammaStar K.CX (p.gammaStar * p.ell) hPh p.N hN1'
    (pieceFam Pr p R Nprev j j) G0 (p.N ^ (2 * p.β)) hG00 hlam0 hzZ hEnvZ
  obtain ⟨-, ⟨-, -, hOm_bd⟩, -, -⟩ := hT p hpβ hN4 R K Nprev hG hS hA j hj1 hjM' t ht
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hAω0 : 0 ≤ T * Real.log p.N ^ T * p.N ^ (p.β + (mβ : ℝ)) := by positivity
  have hOm_bd' : Analysis.cnorm mβ (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t) ≤
      ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + (mβ : ℝ))) := by rw [hZj]; exact hOm_bd
  have hu_sm : ContDiff ℝ ∞ (biotSavart (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t)) :=
    biotSavart_contDiff hP _ hFs hFc
  have hu_bd := velCnorm_biotSavart_le _ hFs _ hρ0 hFts mβ _ hAω0 hOm_bd'
  set D : R2 → R2 := fun y ↦ biotSavart (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t) y -
    uMfun Mβ R.X p.N (pieceFam Pr p R Nprev j j).om t y with hD
  have huMeq : Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t =
      uMfun Mβ R.X p.N (pieceFam Pr p R Nprev j j).om t := by
    change uMfun p.M R.X p.N _ t = _
    exact congrArg (fun n ↦ uMfun n R.X p.N (pieceFam Pr p R Nprev j j).om t) hM
  have huM : (fun x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x i) =
      fun x ↦ (biotSavart (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t) x) i +
        (-1 : ℝ) * D x i := by
    funext x
    rw [huMeq]
    simp only [hD, PiLp.sub_apply]
    ring
  have hu_i : ContDiff ℝ ∞ (fun x ↦
      (biotSavart (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t) x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hu_sm
  have hD_i : ContDiff ℝ ∞ (fun x ↦ D x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hDsm
  have hcomp : ∀ (V : R2 → R2) (r : ℝ≥0∞), velCnorm mβ V ≤ r →
      Analysis.cnorm mβ (fun x ↦ V x i) ≤ r := by
    intro V r hV
    refine le_trans ?_ hV
    unfold velCnorm
    fin_cases i
    · exact le_self_add
    · exact le_add_self
  have hcu := hcomp _ _ hu_bd
  have hcD := hcomp _ _ hDb
  have hDb0 : 0 ≤ 4 * (((pieceFam Pr p R Nprev j j).om.L : ℝ) + 1) * (C * (p.gammaStar + K.CX) ^ e *
      (G0 * (2 * p.N * (((pieceFam Pr p R Nprev j j).om.L : ℝ) + 1)) ^ mβ *
        (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1))) := by
    have : 0 ≤ p.N ^ (2 * p.β) / p.N := div_nonneg hlam0 hNpos.le
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [huM]; exact hu_i.add (contDiff_const.mul hD_i)
  · have hKc : IsClosed (seedSupp Pr p R t) := by
      change IsClosed ((fun x ↦ R.backLabel t B.tIn x) ⁻¹' tsupport (fun y ↦ Pr.f (p.ell⁻¹ • y)))
      exact (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
    have hVan : ∀ (l' : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
        (pieceFam Pr p R Nprev j j).om.g l' sl t x = 0 := by
      intro l' sl x hx
      rw [hZj]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (((layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht).1 j hj1 l' sl).2.1 hm)
    have hz := uMfun_eq_zero_off hKc Mβ R.X p.N hVan
    refine (closure_minimal (fun x hx ↦ ?_) hKc).trans
        (layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht).2
    by_contra hx'
    refine Function.mem_support.mp hx ?_
    show Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x i = 0
    rw [huMeq, hz x hx']
    rfl
  · rw [huM, hm0]
    have hpt : ∀ w : List (Fin 2), w.length ≤ mβ → ∀ x,
        |iteratedPartialDeriv w (fun x ↦
            (biotSavart (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t) x) i +
          (-1 : ℝ) * D x i) x| ≤
          2 * (2 * (p.gammaStar * p.ell) * (T * Real.log p.N ^ T * p.N ^ (p.β + (mβ : ℝ)))) +
          4 * (((pieceFam Pr p R Nprev j j).om.L : ℝ) + 1) * (C * (p.gammaStar + K.CX) ^ e *
            (G0 * (2 * p.N * (((pieceFam Pr p R Nprev j j).om.L : ℝ) + 1)) ^ mβ *
              (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1))) := by
      intro w hw x
      rw [Analysis.iterPartial_add (hu_i.of_le (by exact_mod_cast le_top))
        ((contDiff_const.mul hD_i).of_le (by exact_mod_cast le_top)) w le_rfl]
      simp only [Analysis.iterPartial_const_mul]
      refine (abs_add_le _ _).trans
          (add_le_add (Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hcu w hw x) ?_)
      rw [abs_mul, abs_neg, abs_one, one_mul]
      exact Analysis.abs_iterPartial_le_of_cnorm_le hDb0 hcD w hw x
    refine (Analysis.cnorm_le_of_forall_le hpt).trans (ENNReal.ofReal_le_ofReal ?_)
    exact uMf_arith mβ Mβ e p.N (Real.log p.N) p.β (p.gauge Cg)
        (p.gammaStar * p.ell) T C
      p.gammaStar K.CX G0 (B.nu κ p.N) Lc C₀ (R.growth t * p.thetaSeed)
        ((pieceFam Pr p R Nprev j j).om.L : ℝ)
      (p.N ^ (2 * p.β)) Cg Dc Cu hN1' hlog p.β_pos (by linarith [p.β_le]) hΓ1 hΓG hρΓ hT1 hC0
      hγCX0 hγCX hG0eq hν0 hνle hϑ0 hϑle hLc0 hC₀1 (by positivity) hLZ' rfl hDc hCu

/-- A product `g T` with `g` smooth and supported in the ball of radius `ℓ'` and `T` with derivative
bounds `KT L ^ k` on the ball of radius `2ℓ'` is smooth, supported in the ball of radius `ℓ'`, with
`cnorm m (g T) ≤ 2 ^ m KT (m + 1) ‖g‖_(C^m) Λ ^ m` for any `Λ ≥ L`. -/
theorem cnorm_envelope_mul_le (m : ℕ) (g T : R2 → ℝ) (ℓ' KT L Gz Λ : ℝ)
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hKT : 0 ≤ KT) (hL : 1 ≤ L) (hLΛ : L ≤ Λ) (hGz : 0 ≤ Gz)
    (hTb : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v T y| ≤ KT * L ^ v.length)
    (hgb : Analysis.cnorm m g ≤ ENNReal.ofReal Gz) :
    ContDiff ℝ ∞ (fun x ↦ g x * T x) ∧
    tsupport (fun x ↦ g x * T x) ⊆ Metric.ball (0 : R2) ℓ' ∧
    Analysis.cnorm m (fun x ↦ g x * T x) ≤
          ENNReal.ofReal (2 ^ m * KT * (((m : ℝ) + 1) * (Gz * Λ ^ m))) := by
  refine ⟨hg.mul hT, tsupport_mul_subset_left.trans hgs, ?_⟩
  have h1 := cnorm_mul_le_of_deriv_bound m g T ℓ' KT L hg hgs hT hKT hL hTb
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have htop : Analysis.cnorm m g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgb
  have hcm : Analysis.cn m g ≤ Gz := cn_le_of_cnorm_le hGz hgb
  have hΛ1 : 1 ≤ Λ := hL.trans hLΛ
  have heach : ∀ n ∈ Finset.range (m + 1), Analysis.cn n g * L ^ (m - n) ≤ Gz * Λ ^ m := by
    intro n hn
    have hn' : n ≤ m := by have := Finset.mem_range.mp hn; omega
    calc Analysis.cn n g * L ^ (m - n) ≤ Gz * Λ ^ (m - n) :=
          mul_le_mul ((Analysis.cn_mono hn' htop).trans hcm) (pow_le_pow_left₀ (by linarith) hLΛ _)
            (by positivity) hGz
      _ ≤ Gz * Λ ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 (by omega)) hGz
  refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Arithmetic for `advect_taylor_remainder_smooth_bound`: the bound of the advection of the Taylor
remainder by the local velocity is at most a gauge power times `N ^ (-3)` when the exponent
condition `β + 2k - 2βMβ ≤ -3` holds. -/
theorem remainder_advection_arith (k Mβ : ℕ) (N L β g Cg CT P γs Cu : ℝ) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hgL : g ≤ L ^ max Cg 0) (hCT : 0 ≤ CT) (hP1 : 1 ≤ P) (hPg : P ≤ g) (hγ1 : 1 ≤ γs)
    (hγg : γs ≤ g) (hCu : 0 ≤ Cu) (hexpo : β + 2 * (k : ℝ) - 2 * β * Mβ ≤ -3) :
    2 * (2 ^ k * (CT * (2 * P ^ (Mβ + 3)) * (2 * (γs * N ^ (-(2 * β)))) ^ Mβ) *
        (((k : ℝ) + 1) * (Cu * L ^ Cu * N ^ (β + k) * N ^ k))) ≤
      (4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ) * L ^
        (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) *
        N ^ (-3 : ℝ) := by
  have hg1 : 1 ≤ g := by linarith
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hNpow : (N ^ (-(2 * β))) ^ Mβ * (N ^ (β + k) * N ^ k) ≤ N ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast (N ^ (-(2 * β))) Mβ, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast N k,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith
  have hPγ : P ^ (Mβ + 3) * γs ^ Mβ ≤ g ^ (2 * Mβ + 3) := by
    calc P ^ (Mβ + 3) * γs ^ Mβ ≤ g ^ (Mβ + 3) * g ^ Mβ :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hPg _) (pow_le_pow_left₀ (by linarith) hγg _)
            (by positivity) (by positivity)
      _ = g ^ (2 * Mβ + 3) := by rw [← pow_add]; congr 1; omega
  have hgam : P ^ (Mβ + 3) * γs ^ Mβ * L ^ Cu ≤ L ^ (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) :=
    (mul_le_mul_of_nonneg_right hPγ (Real.rpow_nonneg hL0 _)).trans
      (pow_mul_rpow_le_rpow g L Cg Cu (2 * Mβ + 3) hg0 hgL hL)
  have hA0 : 0 ≤ 4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ := by positivity
  calc 2 * (2 ^ k * (CT * (2 * P ^ (Mβ + 3)) * (2 * (γs * N ^ (-(2 * β)))) ^ Mβ) *
        (((k : ℝ) + 1) * (Cu * L ^ Cu * N ^ (β + k) * N ^ k)))
      = (4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ) * (P ^ (Mβ + 3) * γs ^ Mβ * L ^ Cu) *
          ((N ^ (-(2 * β))) ^ Mβ * (N ^ (β + k) * N ^ k)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ) * L ^
        (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) *
          N ^ (-3 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgam hA0) hNpow (by positivity)
          (mul_nonneg hA0 (Real.rpow_nonneg hL0 _))

/-- Core of Lemma 4.8(e). Above a threshold, the local velocity of piece `j` advecting the Taylor
remainder `Th - jet_M Th` of the background temperature is at most `A (log N) ^ e N ^ (-3)` in
`C^m₀`, and the same advection of the vorticity remainder is smooth, compactly supported and of the
same size. -/
private theorem advect_taylor_remainder_smooth_bound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Th t y - B.PMTh p.M t y)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-3 : ℝ)) ∧
        ContDiff ℝ ∞ (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y)) ∧
        tsupport (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Om t y - B.PMOm p.M t y)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-3 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := taylor_rem_ball Mβ
  obtain ⟨N₁, Cu, hCu1, huM⟩ := uMf_smooth_bound Pr β Cg
  have hCu0 : 0 ≤ Cu := zero_le_one.trans hCu1
  obtain ⟨N₂, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₃, hN₃⟩ := polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := beta_add_two_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ := by
    have : (k : ℝ) ≤ (Mβ : ℝ) := by nlinarith
    exact_mod_cast this
  set A : ℝ := 4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ with hAdef
  refine ⟨max (max N₁ N₂) N₃, A, max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hPH := hph p hp hN₂ R K Nprev hG hS t ht
  have hwf := hS.wf
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1 : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by
          have : p.gauge Cg = Real.log p.N ^ Cg := rfl
          rw [← this]; linarith
      _ ≤ _ := h1
  have hL1 : 1 ≤ (2 * ℓ')⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : (2 * ℓ')⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  set Rθ : R2 → ℝ := fun x ↦ B.Th t x - Analysis.taylorTrunc Mβ (B.Th t) x with hRθ
  set Rω : R2 → ℝ := fun x ↦ B.Om t x - Analysis.taylorTrunc Mβ (B.Om t) x with hRω
  set KT : ℝ := CT * (2 * K.P ^ (Mβ + 3)) * (2 * ℓ') ^ Mβ with hKT
  have hKT0 : 0 ≤ KT := by positivity
  have hAP0 : 0 ≤ 2 * K.P ^ (Mβ + 3) := by positivity
  have hMβle : Mβ + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hM]; nlinarith
  have hThb : ∀ k' ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k' (B.Th t) ≤
      ENNReal.ofReal (2 * K.P ^ (Mβ + 3)) := by
    intro k' hk'
    refine (hS.taylorTh t ht k' (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc K.P ^ (k' + 1) ≤ K.P ^ (Mβ + 3) := pow_le_pow_right₀ hP1 (by omega)
      _ ≤ 2 * K.P ^ (Mβ + 3) := by linarith [pow_nonneg (zero_le_one.trans hP1) (Mβ + 3)]
  have hOmb := cnormOn_Om_le_of_cnormOn_U_le hwf hP1 p.M p.m0 Mβ hMβle hS.taylorU t ht
  have hremθ : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i Rθ) ∧
      ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (pd i Rθ) y| ≤ KT * ((2 * ℓ')⁻¹) ^ v.length := fun i ↦
    abs_deriv_pd_taylor_remainder_le Mβ CT hCT0 hCT (B.Th t) _ hAP0
            (brace_split_aux_Th B hwf t ht) hThb i ℓ'
            hℓpos h2ℓ k hkM
  have hremω : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i Rω) ∧
      ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (pd i Rω) y| ≤ KT * ((2 * ℓ')⁻¹) ^ v.length := fun i ↦
    abs_deriv_pd_taylor_remainder_le Mβ CT hCT0 hCT (B.Om t) _ hAP0
            (brace_split_aux_Om B hwf t ht) hOmb i ℓ'
            hℓpos h2ℓ k hkM
  set Gz : ℝ := Cu * Real.log p.N ^ Cu * p.N ^ (β + k) with hGz
  have hGz0 : 0 ≤ Gz := by positivity
  set uM : Fin 2 → R2 → ℝ := fun i x ↦ Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x i with huMdef
  have huMf : ∀ i : Fin 2, ContDiff ℝ ∞ (uM i) ∧ tsupport (uM i) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (uM i) ≤ ENNReal.ofReal Gz := by
    intro i
    obtain ⟨h1, h2, h3⟩ := huM p hp hN₁ R K Nprev hG hS hA j hj hjM t ht i
    rw [hm0, hp] at h3
    exact ⟨h1, h2, h3⟩
  set X : ℝ := 2 ^ k * KT * (((k : ℝ) + 1) * (Gz * p.N ^ k)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hprodθ : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uM i x * pd i Rθ x) ∧
      tsupport (fun x ↦ uM i x * pd i Rθ x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ uM i x * pd i Rθ x) ≤ ENNReal.ofReal X := fun i ↦
    cnorm_envelope_mul_le k (uM i) (pd i Rθ) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N (huMf i).1 (huMf i).2.1
      (hremθ i).1 hKT0 hL1 hLN hGz0 (hremθ i).2 (huMf i).2.2
  have hprodω : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uM i x * pd i Rω x) ∧
      tsupport (fun x ↦ uM i x * pd i Rω x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ uM i x * pd i Rω x) ≤ ENNReal.ofReal X := fun i ↦
    cnorm_envelope_mul_le k (uM i) (pd i Rω) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N (huMf i).1 (huMf i).2.1
      (hremω i).1 hKT0 hL1 hLN hGz0 (hremω i).2 (huMf i).2.2
  have hPMTh : B.PMTh p.M t = Analysis.taylorTrunc Mβ (B.Th t) :=
    (congrArg (fun n ↦ B.PMTh n t) hM).trans rfl
  have hPMOm : B.PMOm p.M t = Analysis.taylorTrunc Mβ (B.Om t) :=
    (congrArg (fun n ↦ B.PMOm n t) hM).trans rfl
  have hfunθ : advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
      B.Th t y - B.PMTh p.M t y) =
      fun x ↦ uM 0 x * pd 0 Rθ x + uM 1 x * pd 1 Rθ x := by
    funext x; simp only [advect, hPMTh, huMdef, hRθ]
  have hfunω : advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
      B.Om t y - B.PMOm p.M t y) =
      fun x ↦ uM 0 x * pd 0 Rω x + uM 1 x * pd 1 Rω x := by
    funext x; simp only [advect, hPMOm, huMdef, hRω]
  have h2X : 2 * X ≤ A * Real.log p.N ^ (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) *
      p.N ^ (-3 : ℝ) := by
    have harith := remainder_advection_arith k Mβ p.N (Real.log p.N) β (p.gauge Cg) Cg CT
        K.P p.gammaStar Cu
      hN1 hlog1 hΓG hCT0 hP1 hPG hγs hγG hCu0 hexpo
    calc 2 * X = 2 * (2 ^ k *
        (CT * (2 * K.P ^ (Mβ + 3)) * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ Mβ) *
          (((k : ℝ) + 1) * (Cu * Real.log p.N ^ Cu * p.N ^ (β + k) * p.N ^ k))) := by grind
      _ ≤ _ := harith
      _ = _ := by rw [hAdef]
  have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (k : ℕ∞) f := fun hf ↦
    hf.of_le (by exact_mod_cast le_top)
  rw [hm0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunθ]
    refine (Analysis.cnorm_add_le (hcast (hprodθ 0).1) (hcast (hprodθ 1).1)).trans ?_
    refine (add_le_add (hprodθ 0).2.2 (hprodθ 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X
  · rw [hfunω]; exact (hprodω 0).1.add (hprodω 1).1
  · rw [hfunω]
    exact (tsupport_add (fun x ↦ uM 0 x * pd 0 Rω x) (fun x ↦ uM 1 x * pd 1 Rω x)).trans
      (Set.union_subset (hprodω 0).2.1 (hprodω 1).2.1)
  · rw [hfunω]
    refine (Analysis.cnorm_add_le (hcast (hprodω 0).1) (hcast (hprodω 1).1)).trans ?_
    refine (add_le_add (hprodω 0).2.2 (hprodω 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X

/-- Lemma 4.8(e). Above a threshold, for each piece `1 ≤ j ≤ M` and each time of the stage, the
advection by its local velocity of the Taylor remainder of the background temperature is at most
`N ^ (-2)` in `C^m₀`, and the velocity norm of the matching vorticity term is at most `N ^ (-2)`. -/
theorem cnorm_advect_taylor_remainder_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Th t y - B.PMTh p.M t y)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnorm p.m0 (biotSavart (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Om t y - B.PMOm p.M t y))) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  by_cases hP0 : PotentialTheoryR2
  swap
  · exact ⟨0, fun p _ _ κ B R K Nprev _ _ _ hP ↦ absurd hP hP0⟩
  obtain ⟨N₀, A, e, hA0, hcore⟩ := advect_taylor_remainder_smooth_bound Pr β Cg
  obtain ⟨N₁, hN₁⟩ := polylog_absorb (4 * A) e 1 one_pos
  obtain ⟨N₂, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max (max N₀ N₁) N₂, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP j hj hjM t ht
  have hN₀ : N₀ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h4A := hN₁ p.N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN₂ : N₂ ≤ p.N := le_trans (le_max_right _ _) hN
  obtain ⟨hθ, hsm, hsupp, hω⟩ := hcore p hp hN₀ R K Nprev hG hS hA j hj hjM t ht
  have hPH := hph p hp hN₂ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  set X : ℝ := A * Real.log p.N ^ e * p.N ^ (-3 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have h4X : 4 * X ≤ p.N ^ (-(2 : ℝ)) := by
    calc 4 * X = (4 * A * Real.log p.N ^ e) * p.N ^ (-3 : ℝ) := by rw [hX]; ring
      _ ≤ p.N ^ (1 : ℝ) * p.N ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right h4A (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
  constructor
  · exact hθ.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have hℓpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
    have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPH.ℓ'_le.trans (min_le_left _ _)
    refine (velCnorm_biotSavart_le _ hsm _ hℓpos hsupp p.m0 X hX0 hω).trans
        (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * (2 * (p.gammaStar * p.ell) * X) ≤ 2 * (2 * 1 * X) := by gcongr
      _ = 4 * X := by ring
      _ ≤ _ := h4X

/-- Leibniz bound when both factors have derivatives growing like `L ^ k`: the product has
derivatives at most `2 ^ n A B L ^ k`. -/
theorem abs_iteratedPartialDeriv_mul_le_pow_pow (S : Set R2) (n : ℕ) (f g : R2 → ℝ) (A B L : ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hL : 1 ≤ L)
    (hA : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v f y| ≤ A * L ^ v.length)
    (hB : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v g y| ≤ B * L ^ v.length) :
    ∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun y ↦ f y * g y) y| ≤ 2 ^ n * A * B * L ^ w.length := by
  intro w hw y hy
  have hfs := contDiff_infty.mp hf
  have hgs := contDiff_infty.mp hg
  have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
  have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv u f z| * |iteratedPartialDeriv v g z| ≤ A * B * L ^ w.length := by
    intro u v huv z hz
    have h1 := hA u (by omega) z hz
    have h2 := hB v (by omega) z hz
    have h3 : L ^ (u.length + v.length) ≤ L ^ w.length := pow_le_pow_right₀ hL huv
    calc |iteratedPartialDeriv u f z| * |iteratedPartialDeriv v g z| ≤
          (A * L ^ u.length) * (B * L ^ v.length) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = A * B * L ^ (u.length + v.length) := by rw [pow_add]; ring
      _ ≤ A * B * L ^ w.length := mul_le_mul_of_nonneg_left h3 hAB
  have h := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S w f g _ (hfs _) (hgs _) hM y hy
  have hL0 : 0 ≤ L ^ w.length := pow_nonneg (by linarith) _
  exact h.trans (by
    have : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hw
    nlinarith [mul_nonneg hAB hL0])

/-- An envelope times a smooth function `r` whose derivatives on the ball of radius `2ℓ'` are at
most `Br λ ^ k` is again an envelope, with size `2 ^ imax G0 Br`. -/
theorem envHyp_mul {g r : R2 → ℝ} {ℓ' G0 lam Nl Br : ℝ} {imax : ℕ}
    (hE : EnvHyp g ℓ' G0 lam Nl imax) (hr : ContDiff ℝ ∞ r) (hBr : 0 ≤ Br)
    (hrb : ∀ v : List (Fin 2), v.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v r y| ≤ Br * lam ^ v.length) :
    EnvHyp (fun x ↦ g x * r x) ℓ' (2 ^ imax * G0 * Br) lam Nl imax := by
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hℓ : 0 < ℓ' := by
    rcases le_or_gt ℓ' 0 with h | h
    · have := hE.lam_ell; nlinarith
    · exact h
  have hsub : tsupport (fun x ↦ g x * r x) ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    tsupport_mul_subset_left.trans (hE.supp.trans (Metric.ball_subset_ball (by linarith)))
  refine ⟨hE.smooth.mul hr, tsupport_mul_subset_left.trans hE.supp, by positivity, hlam1, hE.lam_le,
    hE.lam_ell, ?_⟩
  intro i hi
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset
    hsub]
  apply Analysis.cnormOn_le_of_forall
  intro w hw x hx
  have hA : ∀ v : List (Fin 2), v.length ≤ i → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v g y| ≤ G0 * lam ^ v.length := fun v hv y _ ↦
    Analysis.abs_iterPartial_le_of_cnorm_le (by positivity)
          (hE.bound v.length (by omega)) v le_rfl y
  have hB : ∀ v : List (Fin 2), v.length ≤ i → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v r y| ≤ Br * lam ^ v.length := fun v hv y hy ↦ hrb v (by omega) y hy
  have h := abs_iteratedPartialDeriv_mul_le_pow_pow _ i g r G0 Br lam hE.smooth hr hG0 hBr hlam1
      hA hB w hw x hx
  have h1 : (2 : ℝ) ^ i ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hi
  have h2 : lam ^ w.length ≤ lam ^ i := pow_le_pow_right₀ hlam1 hw
  calc _ ≤ 2 ^ i * G0 * Br * lam ^ w.length := h
    _ ≤ 2 ^ imax * G0 * Br * lam ^ i :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hG0) hBr) h2
          (by positivity) (by positivity)

/-- For `λρ ≥ 1`, `ρ ^ (M + 1 - n) ≤ ρ ^ (M + 1) λ ^ n`. -/
theorem zpow_le_pow_mul_pow (ρ lam : ℝ) (hρ : 0 < ρ) (hle : 1 ≤ lam * ρ) (M n : ℕ) :
    ρ ^ ((M : ℤ) + 1 - n) ≤ ρ ^ (M + 1) * lam ^ n := by
  have h1 : ρ ^ ((M : ℤ) + 1 - n) = ρ ^ (M + 1) * (ρ⁻¹) ^ n := by
    have : ((M : ℤ) + 1 - n) = ((M + 1 : ℕ) : ℤ) - (n : ℤ) := by push_cast; ring
    rw [this, zpow_sub₀ hρ.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have h2 : ρ⁻¹ ≤ lam := by
    have h := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ.le)
    rw [mul_one] at h
    calc ρ⁻¹ ≤ ρ⁻¹ * (lam * ρ) := h
      _ = lam := by field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) h2 n) (by positivity)

end Layer
end BoussinesqBlowup
