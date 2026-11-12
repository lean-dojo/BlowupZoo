/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.OlderSums

/-!
# The background rows and the site coefficients

We rescale the numerical constant and the constant terms of the background time data by a factor
`Θ ≥ 1` (`timeReg_bgTimeData_ring_s_tr_1_aux_constWT`), which gives the background rows of a layer
at the rate `L = (1/2) max K₀ K' (1 + junk) envU` (`timeReg_bgTimeData_ring_s_tr_1_aux_A2iiiD`).
We bound the node offsets by `2 N^(-2+2β) P` and each site coefficient of the lower layers, with
its logarithmic factor, by a constant times `N l ^ (1 / 5)`
(`exists_cfR_mul_log_rpow_le_N_rpow_one_fifth`). The junk ratio and the segment rows are in
`EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows`, and the older layer sums
in `EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.OlderSums`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Arithmetic bound of the numerical constant with the displacement factor. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_KnumD (n : ℕ) (Xb cX Kn Dn : ℝ) (hKn : 1 ≤ Kn)
    (hXb : 0 ≤ Xb) (hcX : 1 ≤ cX) (hDn : 0 ≤ Dn) :
    16 * Kn ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) ∧
    2 ^ 8 * cX * Kn ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) ∧
    4 * (1 + Dn) ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) ∧
    2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn ≤
      2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
        (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) := by
  have hD1 : (1 : ℝ) ≤ 1 + Dn := by linarith
  have hA : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hB : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_pow₀ (by linarith))) (one_le_pow₀ (by linarith))
  have hD : (1 : ℝ) ≤ (1 + Xb) ^ (n + 1) := one_le_pow₀ (by linarith)
  have hE : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hABDE : (1 : ℝ) ≤ (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
      (1 + Xb) ^ (n + 1) * 2 ^ n :=
        one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hB) hD) hE
  set K0 : ℝ := 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn with hK0
  have hKn0 : 0 ≤ Kn := by linarith
  have hcX0 : 0 ≤ cX := by linarith
  have hK0ge : 2 ^ 12 * cX * Kn ≤ K0 := by
    rw [hK0]
    have e : 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
        (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn =
          2 ^ 12 * ((((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
            (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n) * cX * Kn := by ring
    rw [e]
    have := le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2 ^ 12) hABDE
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hcX0) hKn0
  have hK00 : 0 ≤ K0 := le_trans (by positivity) hK0ge
  have hK0D : K0 ≤ K0 * (1 + Dn) := le_mul_of_one_le_right hK00 hD1
  have hcK : cX * Kn ≥ 1 := one_le_mul_of_one_le_of_one_le hcX hKn
  refine ⟨?_, ?_, ?_, hK0D⟩
  · have : 16 * Kn ≤ 2 ^ 12 * cX * Kn := by nlinarith
    linarith
  · have : 2 ^ 8 * cX * Kn ≤ 2 ^ 12 * cX * Kn := by nlinarith
    linarith
  · nlinarith

/-- Rescaling `Y` by `Θ ≥ 1` in the triangular sums costs `Θ^n`. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_sumScaleT (f : ℕ → ℕ → ℝ) (Y Λ Θ : ℝ) (i n : ℕ)
    (hf : ∀ p q, 0 ≤ f p q) (hY0 : 0 ≤ Y) (hΛ0 : 0 ≤ Λ) (hΘ : 1 ≤ Θ) (hin : i ≤ n) :
    ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), f p q * Y ^ q * Λ ^ (i - p) ≤
      Θ ^ n * ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        f p q * (Y / Θ) ^ q * Λ ^ (i - p) := by
  have hΘ0 : 0 < Θ := lt_of_lt_of_le zero_lt_one hΘ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hqn : q ≤ n := by grind
  have hYq : Y ^ q = (Y / Θ) ^ q * Θ ^ q := by
    rw [← mul_pow, div_mul_cancel₀ _ hΘ0.ne']
  have hΘqn : Θ ^ q ≤ Θ ^ n := pow_le_pow_right₀ hΘ hqn
  have hYΘ : 0 ≤ (Y / Θ) ^ q := pow_nonneg (div_nonneg hY0 hΘ0.le) q
  calc f p q * Y ^ q * Λ ^ (i - p) =
        Θ ^ q * (f p q * (Y / Θ) ^ q * Λ ^ (i - p)) := by rw [hYq]; ring
    _ ≤ Θ ^ n * (f p q * (Y / Θ) ^ q * Λ ^ (i - p)) :=
        mul_le_mul_of_nonneg_right hΘqn (mul_nonneg (mul_nonneg (hf p q) hYΘ) (pow_nonneg hΛ0 _))

/-- `max(1, Y)^i ≤ Θ^n max(1, Y / Θ)^i`. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_maxScaleT (Y Θ : ℝ) (i n : ℕ) (hΘ : 1 ≤ Θ)
    (hin : i ≤ n) :
    (max 1 Y) ^ i ≤ Θ ^ n * (max 1 (Y / Θ)) ^ i := by
  have hΘ0 : 0 < Θ := lt_of_lt_of_le one_pos hΘ
  have hΘne : Θ ≠ 0 := hΘ0.ne'
  have hM1 : 1 ≤ max 1 (Y / Θ) := le_max_left _ _
  have hM0 : 0 ≤ max 1 (Y / Θ) := zero_le_one.trans hM1
  have hle : max 1 Y ≤ Θ * max 1 (Y / Θ) := by
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Θ * max 1 (Y / Θ) := mul_le_mul hΘ hM1 zero_le_one hΘ0.le
    · have hY : Θ * (Y / Θ) = Y := by field_simp
      calc Y = Θ * (Y / Θ) := hY.symm
        _ ≤ Θ * max 1 (Y / Θ) := mul_le_mul_of_nonneg_left (le_max_right _ _) hΘ0.le
  have h0 : 0 ≤ max 1 Y := zero_le_one.trans (le_max_left _ _)
  calc (max 1 Y) ^ i ≤ (Θ * max 1 (Y / Θ)) ^ i := pow_le_pow_left₀ h0 hle i
    _ = Θ ^ i * (max 1 (Y / Θ)) ^ i := mul_pow _ _ _
    _ ≤ Θ ^ n * (max 1 (Y / Θ)) ^ i :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΘ hin) (pow_nonneg hM0 i)

/-- The numerical constant bound with the rescaling factor `Θ^(2n)`. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_KnumDT (n : ℕ) (Xb cX Kn Dn Θ : ℝ) (hKn : 1 ≤ Kn)
    (hXb : 0 ≤ Xb) (hcX : 1 ≤ cX) (hDn : 0 ≤ Dn)
    (hΘ : 1 ≤ Θ) :
    16 * Kn ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) * Θ ^ (2 * n) ∧
    2 ^ 8 * cX * Kn ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) * Θ ^ (2 * n) ∧
    4 * (1 + Dn) ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) * Θ ^ (2 * n) ∧
    2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * Θ ^ (2 * n) ≤
      2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
        (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
        (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) * Θ ^ (2 * n) := by
  obtain ⟨h1, h2, h3, h4⟩ := timeReg_bgTimeData_ring_s_tr_1_aux_KnumD n Xb cX Kn Dn hKn hXb hcX hDn
  have hT : (1 : ℝ) ≤ Θ ^ (2 * n) := one_le_pow₀ hΘ
  have hT0 : (0 : ℝ) ≤ Θ ^ (2 * n) := zero_le_one.trans hT
  have hQ0 := le_trans (show (0 : ℝ) ≤ 4 * (1 + Dn) by linarith) h3
  exact ⟨h1.trans (le_mul_of_one_le_right hQ0 hT), h2.trans (le_mul_of_one_le_right hQ0 hT),
    h3.trans (le_mul_of_one_le_right hQ0 hT), mul_le_mul_of_nonneg_right h4 hT0⟩

/-- The constant terms with the rescaling are at most half the target. -/
private theorem timeReg_bgTimeData_ring_s_tr_1_aux_constWT (n kmax k i : ℕ)
    (U S Kn Y y Λ L K' Xb B cX K4P Θ : ℝ) (C0 CSt CΓ : ℕ → ℝ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hk : k ≤ kmax)
    (hC : ∀ j, 0 ≤ C0 j ∧ 0 ≤ CSt j ∧ 0 ≤ CΓ j) (hcX : 1 ≤ cX)
    (hCB : ∀ j, j < n + kmax + 3 → C0 j ≤ cX * B ∧ CSt j ≤ cX * B ∧ CΓ j ≤ cX * B) (hB1 : 1 ≤ B)
    (hBU : B ≤ U) (hU1 : 1 ≤ U)
    (hKn : 1 ≤ Kn) (hS0 : 0 ≤ S) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 2 * Kn * (U + S)) (hY0 : 0 ≤ Y)
    (hYy : Y ≤ y) (hΘ : 1 ≤ Θ) (hy1 : y ≤ Θ)
    (hsupp : ∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ Θ) (hYB : Y * B ≤ Θ) (hXb : 0 ≤ Xb)
    (hL : 1 / 2 * K' * U ≤ L)
    (hK' : 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
      (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * Θ ^ (2 * n) ≤ K') (hK4P : 1 ≤ K4P) :
    ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
        ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) ∧
    ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
        ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
              ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
            (i - p)) * (max 1 Y) ^ i +
          (Xb + Y * Λ ^ i) +
        ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
        ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) := by
  have hΘ0 : 0 < Θ := by linarith
  have hΘne : Θ ≠ 0 := hΘ0.ne'
  have hT0 : 0 < Θ ^ (2 * n) := pow_pos hΘ0 _
  have hT1 : 1 ≤ Θ ^ (2 * n) := one_le_pow₀ hΘ
  have hΘn1 : 1 ≤ Θ ^ n := one_le_pow₀ hΘ
  have hΘn0 : 0 ≤ Θ ^ n := by positivity
  have hTn : Θ ^ (2 * n) = Θ ^ n * Θ ^ n := by rw [two_mul, pow_add]
  have hc0 : 0 ≤ ((n : ℝ) + 3) ^ n := by positivity
  have hXb1 : 0 ≤ 1 + Xb := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hnum0 : 0 ≤ 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) * (1 + Xb) ^ (n + 1) * 2 ^ n *
      cX * Kn * Θ ^ (2 * n) := by positivity
  have hK'0 : 0 ≤ K' := hnum0.trans hK'
  have hL0 : 0 ≤ L := le_trans (mul_nonneg (mul_nonneg (by norm_num) hK'0) hU0) hL
  have hY0' : 0 ≤ Y / Θ := div_nonneg hY0 hΘ0.le
  have hYy' : Y / Θ ≤ y / Θ := div_le_div_of_nonneg_right hYy hΘ0.le
  have hy1' : y / Θ ≤ 1 := (div_le_one hΘ0).2 hy1
  have hsupp' : ∀ s, 1 ≤ s → s ≤ n → y / Θ * (2 * Kn * S) ^ s ≤ 1 := fun s hs1 hsn ↦ by
    rw [div_mul_eq_mul_div, div_le_one hΘ0]; exact hsupp s hs1 hsn
  have hYB' : Y / Θ * B ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hΘ0]; exact hYB
  have hL' : 1 / 2 * (K' / Θ ^ (2 * n)) * U ≤ L / Θ ^ (2 * n) := by
    have h := div_le_div_of_nonneg_right hL hT0.le
    calc 1 / 2 * (K' / Θ ^ (2 * n)) * U = 1 / 2 * K' * U / Θ ^ (2 * n) := by ring
      _ ≤ L / Θ ^ (2 * n) := h
  have hK'' : 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) * (1 + Xb) ^ (n + 1) * 2 ^ n *
      cX * Kn ≤ K' / Θ ^ (2 * n) := (le_div_iff₀ hT0).2 hK'
  obtain ⟨h1, h2⟩ := timeReg_bgTimeData_ring_s_tr_1_aux_constW n kmax k i U S Kn (Y / Θ) (y / Θ) Λ
      (L / Θ ^ (2 * n)) (K' / Θ ^ (2 * n)) Xb B cX K4P
    C0 CSt CΓ hi1 hin hk hC hcX hCB hB1 hBU hU1 hKn hS0 hΛ1 hΛ hY0' hYy' hy1' hsupp' hYB'
      hXb hL' hK'' hK4P
  have hf1 : ∀ p q : ℕ, 0 ≤ ((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) *
      (1 + Xb) ^ p := fun p q ↦
    mul_nonneg (mul_nonneg hc0 (Finset.sum_nonneg fun q' _ ↦ (hC _).2.2)) (pow_nonneg hXb1 p)
  have hf0 : ∀ _ q : ℕ, 0 ≤ C0 (k + q) := fun _ q ↦ (hC _).1
  have hf2 : ∀ p q : ℕ, 0 ≤
      ((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p := fun p q ↦
    mul_nonneg (mul_nonneg hc0 (Finset.sum_nonneg fun p' _ ↦
      Finset.sum_nonneg fun q' _ ↦ (hC _).2.1)) (pow_nonneg hXb1 p)
  have hS1 : ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) * Y ^
      q * Λ ^ (i - p) ≤
      Θ ^ n * ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
        (Y / Θ) ^ q * Λ ^ (i - p) :=
    timeReg_bgTimeData_ring_s_tr_1_aux_sumScaleT (fun p q ↦
      ((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) Y Λ Θ i n
      hf1 hY0 hΛ0 hΘ hin
  have hS0 : ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), C0 (k + q) * Y ^ q * Λ ^ (i - p) ≤
      Θ ^ n * ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p) :=
    timeReg_bgTimeData_ring_s_tr_1_aux_sumScaleT (fun _ q ↦ C0 (k + q)) Y Λ Θ i n hf0 hY0 hΛ0 hΘ hin
  have hS2 : ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^
      q * Λ ^ (i - p) ≤
      Θ ^ n * ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
          ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * (Y / Θ) ^
        q * Λ ^ (i - p) :=
    timeReg_bgTimeData_ring_s_tr_1_aux_sumScaleT (fun p q ↦
      ((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) Y Λ Θ i n
      hf2 hY0 hΛ0 hΘ hin
  have hM : (max 1 Y) ^ i ≤ Θ ^ n * (max 1 (Y / Θ)) ^ i :=
    timeReg_bgTimeData_ring_s_tr_1_aux_maxScaleT Y Θ i n hΘ hin
  have hA1 : 0 ≤ ((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i :=
    mul_nonneg (mul_nonneg hc0 (Finset.sum_nonneg fun q' _ ↦ (hC _).2.2)) (pow_nonneg hXb1 i)
  have hA2 : 0 ≤ ((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
      ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i :=
    mul_nonneg (mul_nonneg hc0 (Finset.sum_nonneg fun p' _ ↦
      Finset.sum_nonneg fun q' _ ↦ (hC _).2.1)) (pow_nonneg hXb1 i)
  have hS1h : 0 ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
      (Y / Θ) ^ q * Λ ^ (i - p) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hf1 p q) (pow_nonneg hY0' q)) (pow_nonneg hΛ0 _)
  have hS0h : 0 ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hf0 p q) (pow_nonneg hY0' q)) (pow_nonneg hΛ0 _)
  have hS2h : 0 ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * (Y / Θ) ^
      q * Λ ^ (i - p) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hf2 p q) (pow_nonneg hY0' q)) (pow_nonneg hΛ0 _)
  have hMY : 0 ≤ (max 1 Y) ^ i := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) i
  have hC0k : 0 ≤ C0 k := (hC k).1
  have G1 : ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
        ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) * Y ^
        q * Λ ^ (i - p)) * (max 1 Y) ^ i ≤
      Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
        ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := by
    have hin1 : ((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i +
        ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) * Y ^
        q * Λ ^ (i - p) ≤
        Θ ^ n * (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p)) := by
      rw [mul_add]; exact add_le_add (le_mul_of_one_le_left hA1 hΘn1) hS1
    calc ((n : ℝ) + 3) ^ n *
          ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
        ≤ ((n : ℝ) + 3) ^ n * (Θ ^ n *
          (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            (Y / Θ) ^ q * Λ ^ (i - p))) * (Θ ^ n * (max 1 (Y / Θ)) ^ i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hin1 hc0) hM hMY
            (mul_nonneg hc0 (mul_nonneg hΘn0 (add_nonneg hA1 hS1h)))
      _ = Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
          ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := by rw [hTn]; ring
  have G0 : ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i ≤
      Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := by
    have hin0 : C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        C0 (k + q) * Y ^ q * Λ ^ (i - p) ≤
        Θ ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) := by
      rw [mul_add]; exact add_le_add (le_mul_of_one_le_left hC0k hΘn1) hS0
    calc ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
        ≤ ((n : ℝ) + 3) ^ n * (Θ ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p))) * (Θ ^ n * (max 1 (Y / Θ)) ^ i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hin0 hc0) hM hMY
            (mul_nonneg hc0 (mul_nonneg hΘn0 (add_nonneg hC0k hS0h)))
      _ = Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^
          i) := by rw [hTn]; ring
  have G2 : ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
        ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) + ∑ p ∈ Finset.range i,
      ∑ q ∈ Finset.Icc 1 (i - p),
      (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
      (i - p)) * (max 1 Y) ^ i ≤
      Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
        ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
          ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) + ∑ p ∈ Finset.range i,
        ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
          ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) *
        (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := by
    have hin2 : ((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
        ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i + ∑ p ∈ Finset.range i,
        ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
          ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^
        q * Λ ^ (i - p) ≤
        Θ ^ n * (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
          ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
            ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p)) := by
      rw [mul_add]; exact add_le_add (le_mul_of_one_le_left hA2 hΘn1) hS2
    calc ((n : ℝ) + 3) ^ n *
          ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
            ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
            ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
          (i - p)) * (max 1 Y) ^ i
        ≤ ((n : ℝ) + 3) ^ n * (Θ ^ n *
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
            ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
            ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p))) * (Θ ^ n * (max 1 (Y / Θ)) ^ i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hin2 hc0) hM hMY
            (mul_nonneg hc0 (mul_nonneg hΘn0 (add_nonneg hA2 hS2h)))
      _ = Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
          ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
            ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
            ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := by rw [hTn]; ring
  have GX : (Xb + Y * Λ ^ i) ≤ Θ ^ (2 * n) * (Xb + (Y / Θ) * Λ ^ i) := by
    have hYΛ : 0 ≤ Y / Θ * Λ ^ i := mul_nonneg hY0' (pow_nonneg hΛ0 i)
    have hΘT : Θ ≤ Θ ^ (2 * n) := le_self_pow₀ hΘ (by omega)
    have hYeq : Y * Λ ^ i = Θ * (Y / Θ * Λ ^ i) := by
      rw [← mul_assoc, mul_comm Θ, div_mul_cancel₀ Y hΘne]
    rw [mul_add, hYeq]
    exact add_le_add (le_mul_of_one_le_left hXb hT1) (mul_le_mul_of_nonneg_right hΘT hYΛ)
  have hfin : Θ ^ (2 * n) * (1 / 2 * (K4P ^ (k + 1) * (L / Θ ^ (2 * n)) ^ i)) ≤
      1 / 2 * (K4P ^ (k + 1) * L ^ i) := by
    have hTi : Θ ^ (2 * n) ≤ (Θ ^ (2 * n)) ^ i := le_self_pow₀ hT1 (by omega)
    have hq : Θ ^ (2 * n) / (Θ ^ (2 * n)) ^ i ≤ 1 := (div_le_one (by positivity)).2 hTi
    have hKL : 0 ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) := by positivity
    calc Θ ^ (2 * n) * (1 / 2 * (K4P ^ (k + 1) * (L / Θ ^ (2 * n)) ^ i)) =
          1 / 2 * (K4P ^ (k + 1) * L ^ i) *
          (Θ ^ (2 * n) / (Θ ^ (2 * n)) ^ i) := by rw [div_pow]; ring
      _ ≤ 1 / 2 * (K4P ^ (k + 1) * L ^ i) * 1 := mul_le_mul_of_nonneg_left hq hKL
      _ = 1 / 2 * (K4P ^ (k + 1) * L ^ i) := mul_one _
  refine ⟨?_, ?_⟩
  · calc _ ≤
          Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
            ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
              ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^
                p) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) +
          Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i,
            ∑ q ∈ Finset.Icc 1 (i - p), C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^
            i) := add_le_add G1 G0
      _ = Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
          ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i +
          ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := (mul_add _ _ _).symm
      _ ≤ Θ ^ (2 * n) * (1 / 2 * (K4P ^ (k + 1) * (L / Θ ^ (2 * n)) ^ i)) :=
        mul_le_mul_of_nonneg_left h1 hT0.le
      _ ≤ _ := hfin
  · calc _ ≤
          Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
            ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
              ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
            ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) +
          Θ ^ (2 * n) * (Xb + (Y / Θ) * Λ ^ i) +
          Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i,
            ∑ q ∈ Finset.Icc 1 (i - p), C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^
            i) := add_le_add (add_le_add G2 GX) G0
      _ = Θ ^ (2 * n) * (((n : ℝ) + 3) ^ n *
          ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
            ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p),
          (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
            ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) *
          (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i +
          (Xb + (Y / Θ) * Λ ^ i) +
          ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            C0 (k + q) * (Y / Θ) ^ q * Λ ^ (i - p)) * (max 1 (Y / Θ)) ^ i) := by ring
      _ ≤ Θ ^ (2 * n) * (1 / 2 * (K4P ^ (k + 1) * (L / Θ ^ (2 * n)) ^ i)) :=
        mul_le_mul_of_nonneg_left h2 hT0.le
      _ ≤ _ := hfin

/-- The background rows of layer `m` at the rate `L = (1/2) max K₀ K' (1 + junk) envU`. -/
theorem timeReg_bgTimeData_ring_s_tr_1_aux_A2iiiD (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) (n : ℕ)
    (hCg0 : ∀ β : ℝ, 0 < β → 0 ≤ Cg β) (hCrg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNg : ∀ l, 1 ≤ l → Real.log (T.pl.N l) ^ Cg (T.pl.P l).β ≤ T.pl.N l ^ ((T.pl.P l).β / 4))
    (Kn Xb cX Dn Θ : ℝ) (hKn : 1 ≤ Kn) (hXb : 0 ≤ Xb) (hcX : 1 ≤ cX) (hDn : 0 ≤ Dn) (hΘ : 1 ≤ Θ) :
    ∃ K' : ℝ, 1 ≤ K' ∧ 16 * Kn ≤ K' ∧ 2 ^ 8 * cX * Kn ≤ K' ∧ 4 * (1 + Dn) ≤ K' ∧ ∀ (m : ℕ), 1 ≤ m →
      (∀ l, 1 ≤ l → l < m → 0 ≤ T.pl.nu l ∧
        T.pl.nu l ≤ T.pl.N l * Real.sqrt (Real.log (T.pl.N l) ^ Cg (T.pl.P l).β)) →
      ∀ (C0 CSt CΓ : ℕ → ℝ), (∀ k, 0 ≤ C0 k ∧ 0 ≤ CSt k ∧ 0 ≤ CΓ k) → ∀ (B : ℝ), 1 ≤ B →
      B ≤ envU Cg T n m →
      (∀ j, j < n + Layer.kmaxβ (T.pl.P m).β + 3 → C0 j ≤ cX * B ∧ CSt j ≤ cX * B ∧ CΓ j ≤ cX * B) →
      κc ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) → 1 ≤ T.pl.Aflat4 m →
      T.pl.Aflat4 m ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) →
      ∀ (Y y S Λ : ℝ), 0 ≤ Y → Y * T.pl.N (m - 1) ≤ y → y ≤ Θ → Y * B ≤ Θ → 0 ≤ S → 1 ≤ Λ →
      Λ ≤ 2 * Kn * (envU Cg T n m + S) → (∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ Θ) →
      ∀ (K₀ : ℝ), 1 ≤ K₀ → ∀ (Lr : ℕ → ℝ),
        (∀ l, 1 ≤ l → l < m → 0 ≤ Lr l ∧ Lr l ≤ K₀ * envU Cg T n l) →
      let L := 1 / 2 * max K₀ K' * ((1 + JunkRatioR Cr Kop hK χ₀ hχ T n m) * envU Cg T n m)
      SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      ∀ (K₄P : ℝ), T.pl.N (m - 1) ≤ K₄P → 1 ≤ K₄P → K₄P ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) →
        K₄P ≤ L ∧ 4 * K₄P ^ 2 ≤ L ∧
        (∀ i, 1 ≤ i → i ≤ n →
          ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
          ((n : ℝ) + 3) ^ n *
            ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
              ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
                (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^
                  p) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
            (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
            ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
              (CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
                (i + k) * Lr l ^ i *
                  (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
                ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
                  CfR Cr Kop hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ
                    T l (p + (k + q)) * Lr l ^ p *
                    (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) *
                      (1 + Dn) ^ (i - p))) ≤
          K₄P ^ (k + 1) * L ^ i) ∧
        (∀ i, 1 ≤ i → i ≤ n →
          ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
          ((n : ℝ) + 3) ^ n *
            ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
              ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
              ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
                (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
                  ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q *
                Λ ^ (i - p)) * (max 1 Y) ^ i +
              (Xb + Y * Λ ^ i) +
            (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
            ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
              (CfR Cr Kop hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ T l
                (i + k) * Lr l ^ i *
                  T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
                ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
                  CfR Cr Kop hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr Kop hK χ₀ hχ
                    T l (p + (k + q)) * Lr l ^ p *
                    T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) *
                      (1 + Dn) ^ (i - p))) ≤
          K₄P ^ (k + 1) * L ^ i) := by
  obtain ⟨Knum, hKnum⟩ : ∃ Knum : ℝ, Knum = 2 ^ 12 * (((n : ℝ) + 3) ^ n * ((n : ℝ) + 3) ^ n) *
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) *
      (1 + Xb) ^ (n + 1) * 2 ^ n * cX * Kn * (1 + Dn) * Θ ^ (2 * n) := ⟨_, rfl⟩
  have hKf := timeReg_bgTimeData_ring_s_tr_1_aux_KnumDT n Xb cX Kn Dn Θ hKn hXb hcX hDn hΘ
  rw [← hKnum] at hKf
  obtain ⟨hK16n, hKcX, hK'D, hKbig⟩ := hKf
  clear hKnum
  have hK16 : 16 ≤ Knum := le_trans (by linarith) hK16n
  refine ⟨Knum, by linarith, hK16n, hKcX, hK'D, ?_⟩
  intro m hm hν C0 CSt CΓ hC B hB1 hBU hCB hκg hA1 hAg Y y S Λ hY0 hYy hy1 hYB hS0 hΛ1 hΛ hsupp
      K₀ hK₀ Lr hLr L
  obtain ⟨h100, _, hone, hlmono, _, _⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hNpos : ∀ l, 0 < T.pl.N l := fun l ↦ lt_of_lt_of_le one_pos (hone l)
  have hNeqm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hlgm1 : 1 ≤ Real.log (T.pl.N m) := le_trans (by norm_num) (h100.trans (hlmono 1 m le_rfl hm))
  have hβm := (T.pl.P m).β_pos
  have hCm0 : 0 ≤ Cg (T.pl.P m).β := hCg0 _ hβm
  have hEb : ∀ l, 1 ≤ l → l ≤ m → 1 ≤ EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ∧
      EregS7 Pr Cg n (T.pl.P l).β - 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P m).β -
        4 * Cg (T.pl.P m).β := by
    intro l hl hlm
    obtain ⟨hR1, h13, hmono, -⟩ :=
      timeReg_bgTimeData_ring_s_tr_1_aux_E NStar Cr Cg T hT n l m hl hlm
    exact ⟨by linarith, hmono⟩
  have h2C : 2 * Cg (T.pl.P m).β ≤ EregS7 Pr Cg n (T.pl.P m).β := by
    have := (hEb m hm le_rfl).1; linarith
  have hKreg1 : 1 ≤ Layer.Kreg n (T.pl.P m).β := by
    unfold Layer.Kreg
    have h2 : (0 : ℝ) ≤ (Layer.kmaxβ (T.pl.P m).β : ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have hCf0 : ∀ l j, 0 ≤ CfR Cr Kop hK χ₀ hχ T l j := fun l j ↦ by
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g Kop hK Pr (T.pl.P l).β
      (max (Cr (T.pl.P l).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hJ0 : 0 ≤ JunkRatioR Cr Kop hK χ₀ hχ T n m := by
    unfold JunkRatioR
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦
        Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hCf0 l j) (Real.rpow_nonneg (Real.log_nonneg (hone l)) _))) (Real.rpow_nonneg
        (hNpos _).le _)
  have hgJ : (T.pl.P m).gauge (Cg (T.pl.P m).β) = T.pl.gaugeJ Cg m := by
    unfold Layer.LayerParams.gauge Tower.TowerData.gaugeJ; rw [hNeqm]
  have hgmono : (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) := by
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le (by rw [← hNeqm]; exact hlgm1)
        (hCrg _ hβm (T.pl.P m).β_le)
  obtain ⟨hrate, hg4, hg2⟩ :=
    timeReg_bgTimeData_ring_s_pot_3_aux_rate_gauge Cg T n m (EregS7 Pr Cg n (T.pl.P m).β)
    (JunkRatioR Cr Kop hK χ₀ hχ T n m) K₀ Knum hlgm1 h2C hT.kpos.le
      (by unfold Layer.LayerParams.gauge at hκg; rw [hNeqm]; exact hκg) hA1
    (by unfold Layer.LayerParams.gauge at hAg; rw [hNeqm]; exact hAg) (hone _) hKreg1 hJ0 hK16
  have hLdef : L = 1 / 2 * max K₀ Knum * ((1 + JunkRatioR Cr Kop hK χ₀ hχ T n m) *
      (Layer.Kreg n (T.pl.P m).β * Real.log (T.pl.N m) ^
        EregS7 Pr Cg n (T.pl.P m).β * T.pl.N (m - 1) ^ 3)) := rfl
  have hLenv : L = 1 / 2 * max K₀ Knum *
      ((1 + JunkRatioR Cr Kop hK χ₀ hχ T n m) * envU Cg T n m) := rfl
  refine ⟨by rw [hLdef]; exact hrate, fun K₄P hPlo hP1 hPhi ↦ ?_⟩
  have hPg : K₄P ≤ T.pl.gaugeJ Cg m := by rw [← hgJ]; exact hPhi.trans hgmono
  have hP0 : 0 ≤ K₄P := by linarith
  have hkmax := (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT m m hm le_rfl).2.2.2.2.2.2.2
  have hU1 : 1 ≤ envU Cg T n m := hB1.trans hBU
  have hM : Knum ≤ max K₀ Knum := le_max_right _ _
  have hLU : 1 / 2 * Knum * envU Cg T n m ≤ L := by
    rw [hLenv]
    have hU0 : 0 ≤ envU Cg T n m := by linarith
    have h1 : envU Cg T n m ≤ (1 + JunkRatioR Cr Kop hK χ₀ hχ T n m) * envU Cg T n m :=
      le_mul_of_one_le_left hU0 (by linarith [hJ0])
    calc 1 / 2 * Knum * envU Cg T n m ≤ 1 / 2 * max K₀ Knum * envU Cg T n m := by gcongr
      _ ≤ 1 / 2 * max K₀ Knum * ((1 + JunkRatioR Cr Kop hK χ₀ hχ T n m) * envU Cg T n m) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have hYy' : Y ≤ y := (le_mul_of_one_le_right hY0 (hone (m - 1))).trans hYy
  refine ⟨by rw [hLdef]; linarith [hg4], by rw [hLdef]; nlinarith [hg2, hPg, hP0],
      fun i hi hin k hk ↦ ?_, fun i hi hin k hk ↦ ?_⟩
  · have hkβ : k ≤ Layer.kmaxβ (T.pl.P m).β := by rw [← hkmax]; exact hk
    obtain ⟨hconst, -⟩ := timeReg_bgTimeData_ring_s_tr_1_aux_constWT n
        (Layer.kmaxβ (T.pl.P m).β) k i
        (envU Cg T n m) S Kn Y y Λ L Knum Xb B cX K₄P Θ
      C0 CSt CΓ hi hin hkβ hC hcX hCB hB1 hBU hU1 hKn hS0 hΛ1 hΛ hY0 hYy' hΘ hy1 hsupp hYB
        hXb hLU hKbig hP1
    have hold := timeReg_bgTimeData_ring_s_tr_1_aux_olderHalfD Kop hK χ₀ hχ NStar Cr Cg T hT n m hm
        hCg0 (fun l hl _ ↦ hNg l hl) hEb K₀ Knum hK₀
      Lr (fun _ ↦ 1) hLr
      (fun l hl _ ↦ ⟨zero_le_one, by
        have h2 : 1 ≤ Real.sqrt (Real.log (T.pl.N l) ^ Cg (T.pl.P l).β) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (Real.one_le_rpow
              (le_trans (by norm_num) (h100.trans (hlmono 1 l le_rfl hl)))
              (hCg0 _ (T.pl.P l).β_pos))
        exact one_le_mul_of_one_le_of_one_le (hone l) h2⟩)
      Dn hDn hK'D K₄P hPlo i k hi hin hkβ
    rw [← hLenv] at hold
    simp only [mul_one] at hold
    have hsum := add_le_add hconst hold
    have hX : 1 / 2 * (K₄P ^ (k + 1) * L ^ i) + 1 / 2 * (K₄P ^ (k + 1) * L ^ i) =
        K₄P ^ (k + 1) * L ^ i := by ring
    rw [hX] at hsum
    simpa only [add_assoc] using hsum
  · have hkβ : k ≤ Layer.kmaxβ (T.pl.P m).β := by rw [← hkmax]; exact hk
    obtain ⟨-, hconst⟩ := timeReg_bgTimeData_ring_s_tr_1_aux_constWT n
        (Layer.kmaxβ (T.pl.P m).β) k i
        (envU Cg T n m) S Kn Y y Λ L Knum Xb B cX K₄P Θ
      C0 CSt CΓ hi hin hkβ hC hcX hCB hB1 hBU hU1 hKn hS0 hΛ1 hΛ hY0 hYy' hΘ hy1 hsupp hYB
        hXb hLU hKbig hP1
    have hold := timeReg_bgTimeData_ring_s_tr_1_aux_olderHalfD Kop hK χ₀ hχ NStar Cr Cg T hT n m hm
        hCg0 (fun l hl _ ↦ hNg l hl) hEb K₀ Knum hK₀
      Lr (fun l ↦ T.pl.nu l) hLr hν Dn hDn hK'D K₄P hPlo i k hi hin hkβ
    rw [← hLenv] at hold
    have hsum := add_le_add hconst hold
    have hX : 1 / 2 * (K₄P ^ (k + 1) * L ^ i) + 1 / 2 * (K₄P ^ (k + 1) * L ^ i) =
        K₄P ^ (k + 1) * L ^ i := by ring
    rw [hX] at hsum
    simpa only [add_assoc] using hsum

/-- The node offsets are at most `2 N^(-2+2β) P`. -/
theorem siteRows_of_nodeRows_ring_s_asm_5_aux_dist {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {NStar Cr Cg : ℝ → ℝ}
    {T : Tower.TowerData g κc Pr} (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar →
    T.pl.tIn l ≤ u →
      ‖T.nodeRel l u‖ ≤ 2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) := by
  intro k hk l hlk u hu _ hin
  have huI : u ∈ T.pl.I k := ⟨hu.1, hu.2.le⟩
  rcases Nat.eq_zero_or_pos l with hl0 | hl1
  · subst hl0
    have h0 : (0 : ℝ) ≤ u := by
      have : T.pl.tIn 0 = T.pl.t 0 := rfl
      rw [this, (hT.state k hk).1.t_zero] at hin
      exact hin
    have h := (hT.base_node k u huI).1.dist u ⟨h0, le_rfl⟩
    simpa [mul_assoc] using h
  · rw [max_eq_left hl1]
    have h : ‖T.nodeRel l u‖ ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l := by
      rcases Nat.lt_or_ge l (k + 1) with hlt | hge
      · exact (hT.older k hk u huI l hl1 (by omega)).1.Lnode.dist u ⟨hin, le_rfl⟩
      · have hl : l = k + 1 := le_antisymm hlk hge
        subst hl
        have hmono := (hT.state (k + 2) (by omega)).1.t_mono
        have ht12 : T.pl.t (k + 1) ≤ T.pl.t (k + 2) :=
          hmono.monotoneOn (show k + 1 ∈ {i | i ≤ k + 2} by simp) (show k + 2 ∈
            {i | i ≤ k + 2} by simp) (by omega)
        have hI : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, ht12⟩
        exact (hT.older (k + 1) (by omega) _ hI (k + 1) (by omega) le_rfl).1.Lnode.dist
            u ⟨hin, hu.2.le⟩
    have h0 : 0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l := (norm_nonneg _).trans h
    linarith

/-- Each coefficient `CfR i j` with `j ≤ k` at a site `i` below `l`, times `log (N i)` to its own
power, is at most a constant times `N l ^ (1 / 5)`. -/
theorem exists_cfR_mul_log_rpow_le_N_rpow_one_fifth (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (k : ℕ) :
    ∃ Jc : ℝ, 0 ≤ Jc ∧ ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → ∀ j ≤ k,
      CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j ≤
        Jc * T.pl.N l ^ (1 / 5 : ℝ) := by
  have hroomJ := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : ∀ l, 1 ≤ T.pl.N l := by
    intro l
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; have := (hroomJ 1 le_rfl).2.1; simpa using this
    · exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) (hroomJ l hpos).1
  have hNprev : ∀ l, 1 ≤ l → T.pl.N (l - 1) ≤ T.pl.N l := by
    intro l hl
    obtain ⟨hNe, -, -, -, hlad, -⟩ := hroomJ l hl
    have hNl1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    refine hlad.trans ?_
    calc T.pl.N l ^ ((T.pl.P l).β / 4) ≤ T.pl.N l ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNl1 (by linarith [(T.pl.P l).β_le, (T.pl.P l).β_pos])
      _ = T.pl.N l := Real.rpow_one _
  obtain ⟨m₂, hm₂⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hNregR T hT k
  have hJ0 : ∀ m, 0 ≤ JunkRatioR Cr K hK χ₀ hχ T k m := fun m ↦
    junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT k m
  set Jc : ℝ := 1 + ∑ m ∈ Finset.range m₂, JunkRatioR Cr K hK χ₀ hχ T k m with hJcdef
  have hS0 : 0 ≤ ∑ m ∈ Finset.range m₂, JunkRatioR Cr K hK χ₀ hχ T k m :=
    Finset.sum_nonneg fun m _ ↦ hJ0 m
  have hJl : ∀ l, JunkRatioR Cr K hK χ₀ hχ T k l ≤ Jc := by
    intro l
    rcases Nat.lt_or_ge l m₂ with hlt | hge
    · have := Finset.single_le_sum (f := fun m ↦ JunkRatioR Cr K hK χ₀ hχ T k m) (fun m _ ↦ hJ0 m)
        (Finset.mem_range.mpr hlt)
      rw [hJcdef]; linarith
    · rw [hJcdef]; linarith [hm₂ l hge]
  refine ⟨Jc, by rw [hJcdef]; linarith, fun l hl i hi hil j hj ↦ ?_⟩
  have hCf0 : ∀ l' j', 0 ≤ CfR Cr K hK χ₀ hχ T l' j' * Real.log (T.pl.N l') ^ CfR Cr K hK χ₀ hχ T l'
      j' := fun l' j' ↦ by
    have hc0 : 0 ≤ CfR Cr K hK χ₀ hχ T l' j' := by
      unfold CfR
      exact ((Classical.choose_spec
          (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P l').β (max (Cr (T.pl.P l').β) 0)
        (le_max_right _ _) χ₀ hχ)).choose_spec.1 _).1
    exact mul_nonneg hc0 (Real.rpow_nonneg (Real.log_nonneg (hN1 l')) _)
  have hNl1 : 0 < T.pl.N (l - 1) := by linarith [hN1 (l - 1)]
  have hX0 : 0 < T.pl.N (l - 1) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hNl1 _
  have hsum : CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j ≤
      ∑ l' ∈ Finset.Ico 1 l, ∑ j' ∈ Finset.range (k + Layer.kmaxβ (T.pl.P l).β + 2),
        CfR Cr K hK χ₀ hχ T l' j' * Real.log (T.pl.N l') ^ CfR Cr K hK χ₀ hχ T l' j' := by
    have h1 : CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j ≤
        ∑ j' ∈ Finset.range (k + Layer.kmaxβ (T.pl.P l).β + 2),
          CfR Cr K hK χ₀ hχ T i j' * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j' :=
      Finset.single_le_sum (f := fun j' ↦
        CfR Cr K hK χ₀ hχ T i j' * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j')
        (fun j' _ ↦ hCf0 i j') (Finset.mem_range.mpr (by omega))
    exact h1.trans (Finset.single_le_sum (f := fun l' ↦
        ∑ j' ∈ Finset.range (k + Layer.kmaxβ (T.pl.P l).β + 2),
        CfR Cr K hK χ₀ hχ T l' j' * Real.log (T.pl.N l') ^ CfR Cr K hK χ₀ hχ T l' j')
      (fun l' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCf0 l' j') (Finset.mem_Ico.mpr ⟨hi, hil⟩))
  have hcn1 : (1 : ℝ) ≤ ((k : ℝ) + 3) ^ k * ((k : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 3) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have hS0' : 0 ≤ ∑ l' ∈ Finset.Ico 1 l, ∑ j' ∈ Finset.range (k + Layer.kmaxβ (T.pl.P l).β + 2),
        CfR Cr K hK χ₀ hχ T l' j' * Real.log (T.pl.N l') ^ CfR Cr K hK χ₀ hχ T l' j' :=
    Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCf0 l' j'
  have hJge : ∑ l' ∈ Finset.Ico 1 l, ∑ j' ∈ Finset.range (k + Layer.kmaxβ (T.pl.P l).β + 2),
        CfR Cr K hK χ₀ hχ T l' j' * Real.log (T.pl.N l') ^ CfR Cr K hK χ₀ hχ T l' j' ≤
      JunkRatioR Cr K hK χ₀ hχ T k l * T.pl.N (l - 1) ^ (1 / 5 : ℝ) := by
    unfold JunkRatioR; rw [div_mul_cancel₀ _ hX0.ne']
    all_goals exact le_mul_of_one_le_left hS0' hcn1
  have hNle : T.pl.N (l - 1) ^ (1 / 5 : ℝ) ≤ T.pl.N l ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow hNl1.le (hNprev l hl) (by norm_num)
  calc CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j
      ≤ JunkRatioR Cr K hK χ₀ hχ T k l * T.pl.N (l - 1) ^ (1 / 5 : ℝ) := hsum.trans hJge
    _ ≤ Jc * T.pl.N l ^ (1 / 5 : ℝ) := mul_le_mul (hJl l) hNle hX0.le (by rw [hJcdef]; linarith)

end SolutionConstruction
end Ring
end EulerBlowup
