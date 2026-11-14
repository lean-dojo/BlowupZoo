/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.ScheduleSizes

public import EulerBlowup.SolutionConstruction.LayerRows.AmpRows
import CAS.CEGA
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.DisplacedSite

/-!
# Estimates for the site rows

Helpers for `siteRows_of_nodeRows_ring`: the velocity difference bound for one stage
(`siteRows_of_nodeRows_ring_s_pot_12_aux_hDcell2`), the bootstrap for `y' = D - V` that produces
the bound sequence of the displacement (`siteRows_of_nodeRows_ring_s_pot_12_aux_recursionT`), and
the powers of the generator row base against the fan weights `Ufan`
(`siteRows_of_nodeRows_ring_s_cyl_6_auxv_LsU`, `siteRows_of_nodeRows_ring_s_cyl_6_auxv_rowUnify`).
The amplitude `|Θ_m|` stays above `e^(-2) thetaPark > 0` on every stage `k ≥ m`
(`siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaLower`), and the relative node position is smooth on
`[tIn l, Tstar)` (`siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth`).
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

/-- The velocity difference bound for one stage: if `y` has weighted bound `δ`, then
`gS(xc + y) - gS(xc) + ∑ y · gH_i(y)` has weighted bound a constant times `δ`. -/
theorem siteRows_of_nodeRows_ring_s_pot_12_aux_hDcell2 (n : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {a b : ℝ}, a < b → ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ l, 1 ≤ W l) →
    ∀ (Wmax : ℝ), (∀ l ≤ n, W l ≤ Wmax) →
    ∀ (r0 : ℝ), 0 < r0 →
    ∀ (gS : Fin 2 → ℝ → R2 → ℝ),
      (∀ c, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gS c z.1 z.2) (Icc a b ×ˢ univ)) →
    ∀ (AS : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ AS p k) →
    (∀ c c' : Fin 2, ∀ p ≤ n, ∀ k ≤ n, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (gS c s) x) (Icc a b) t) ≤
        ENNReal.ofReal (AS p k)) →
    ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (Np : ℝ), 0 ≤ Np → (∀ l, 1 ≤ l → l ≤ n →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l xc (Icc a b) s‖ ≤ Np) →
    ∀ (m : ℕ) (gH : ℕ → Fin 2 → Fin 2 → ℝ → R2 → ℝ),
    (∀ i ∈ Finset.range m, ∀ c' c,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gH i c' c z.1 z.2)
      (Icc a b ×ˢ Metric.ball (0 : R2) (r0 / 2))) →
    ∀ (AH : ℕ → ℕ → ℕ → ℝ), (∀ i p k, 0 ≤ AH i p k) →
    (∀ i ∈ Finset.range m, ∀ c' c c'' : Fin 2, ∀ p ≤ n, ∀ k ≤ n, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (r0 / 2)) k
        (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c''] (gH i c' c s) x) (Icc a b) t) ≤
          ENNReal.ofReal (AH i p k)) →
    ∀ (Gb : ℕ → ℝ), (∀ i ∈ Finset.range m, ∀ c' c,
      Kit.Weight.Bdd (Gb i) W n (fun s ↦ gH i c' c s 0) (Icc a b)) →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → (∀ s ∈ Icc a b, ‖y s‖ ≤ r0 / 16) →
    ∀ j ≤ n, ∀ δ : ℝ, 0 < δ →
      (∀ c' : Fin 2, Kit.Weight.Bdd δ W j (fun s ↦ y s c') (Icc a b)) →
      ∀ c : Fin 2, Kit.Weight.Bdd
        ((Cr * (1 + Np + 2 * δ * Wmax) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), AS p q) +
          ∑ i ∈ Finset.range m, 2 * (2 ^ n * Kw *
            (Gb i + Cr * (1 + 2 * δ * Wmax) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1), AH i p q) * δ))) * δ)
        W j (fun s ↦ (gS c s (xc s + y s) - gS c s (xc s)) +
          ∑ i ∈ Finset.range m, ∑ c' : Fin 2, y s c' * gH i c' c s (y s)) (Icc a b) := by
  have hSj := fun j : ℕ ↦ siteRows_of_nodeRows_ring_s_pot_3_aux_steerDisp j
  have hOj := fun j : ℕ ↦ siteRows_of_nodeRows_ring_s_pot_3_aux_steerDispOn j
  choose CS hCS0 hS using hSj
  choose CO hCO0 hO using hOj
  set Cr : ℝ := ∑ j ∈ Finset.range (n + 1), (CS j + CO j)
  have hCr0 : 0 ≤ Cr := Finset.sum_nonneg fun j _ ↦ add_nonneg (hCS0 j) (hCO0 j)
  have hCSle : ∀ j ≤ n, CS j ≤ Cr := fun j hj ↦
    le_trans (le_add_of_nonneg_right (hCO0 j))
      (Finset.single_le_sum (f := fun j ↦ CS j + CO j) (fun j _ ↦ add_nonneg (hCS0 j) (hCO0 j))
        (Finset.mem_range.2 (by omega)))
  have hCOle : ∀ j ≤ n, CO j ≤ Cr := fun j hj ↦
    le_trans (le_add_of_nonneg_left (hCS0 j))
      (Finset.single_le_sum (f := fun j ↦ CS j + CO j) (fun j _ ↦ add_nonneg (hCS0 j) (hCO0 j))
        (Finset.mem_range.2 (by omega)))
  refine ⟨Cr, hCr0, ?_⟩
  intro a b hab Kw W hW hKw hW1 Wmax hWmax r0 hr0 gS hgS AS hAS0 hAS xc hxc Np hNp hxcb m gH hgH AH
      hAH0 hAH Gb hGb y hy hy0
    j hj δ hδ hyB c
  have hle : ∀ q : ℕ, ((q : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun q ↦ by
    exact_mod_cast le_top
  have hKw0 : 0 ≤ Kw := zero_le_one.trans hKw
  have hWmax1 : 1 ≤ Wmax := (hW1 0).trans (hWmax 0 (Nat.zero_le _))
  set My : ℝ := 2 * δ * Wmax with hMy
  have hMy0 : 0 ≤ My := by positivity
  have hybox : ∀ l', 1 ≤ l' → l' ≤ j →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l' y (Icc a b) s‖ ≤ My := by
    intro l' _ hl' s hs
    refine (time_rates_site_grad_disp_ring_s_pot_12_aux_coord_norm hab hy l' hs).1.trans ?_
    have h0 := hyB 0 l' hl' s hs
    have h1 := hyB 1 l' hl' s hs
    have hWl : W l' ≤ Wmax := hWmax l' (hl'.trans hj)
    have : δ * W l' ≤ δ * Wmax := mul_le_mul_of_nonneg_left hWl hδ.le
    rw [hMy]; linarith
  have hxcbj : ∀ l', 1 ≤ l' → l' ≤ j →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l' xc (Icc a b) s‖ ≤ Np :=
    fun l' h1 hl' s hs ↦ hxcb l' h1 (hl'.trans hj) s hs
  have hst := hS j hab hW hKw hW1 gS hgS AS hAS0 (fun c c' p hp k hk t ht ↦
      hAS c c' p (hp.trans hj) k (hk.trans hj) t ht)
    xc y hxc hy Np hNp hxcbj My hMy0 hybox j le_rfl δ hδ hyB c
  have hseg : ∀ s ∈ Icc a b, ∀ σ : ℝ, |σ| ≤ 4 → ∀ x ∈ Metric.ball (0 : R2) (r0 / 8),
      x + ((fun _ : ℝ ↦ (0 : R2)) s + σ • y s) ∈ Metric.ball (0 : R2) (r0 / 2) := by
    intro s hs σ hσ x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    simp only [zero_add]
    calc ‖x + σ • y s‖ ≤ ‖x‖ + ‖σ • y s‖ := norm_add_le _ _
      _ = ‖x‖ + |σ| * ‖y s‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < r0 / 8 + 4 * (r0 / 16) := by
          have := mul_le_mul hσ (hy0 s hs) (norm_nonneg _) (by norm_num)
          linarith
      _ < r0 / 2 := by linarith
  have hzero_sm : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : R2)) (Icc a b) := contDiffOn_const
  have hzero_box : ∀ l', 1 ≤ l' → l' ≤ j →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin l' (fun _ : ℝ ↦ (0 : R2)) (Icc a b) s‖ ≤ 0 := by
    norm_num
  have hdispH : ∀ i ∈ Finset.range m, ∀ c' : Fin 2, Kit.Weight.Bdd
      (CO j * (1 + 0 + My) ^ j * Kw * (∑ p ∈ Finset.range (j + 1),
        ∑ q ∈ Finset.range (j + 1), AH i p q) * δ) W j
      (fun s ↦ gH i c' c s ((fun _ : ℝ ↦ (0 : R2)) s + y s) -
        gH i c' c s ((fun _ : ℝ ↦ (0 : R2)) s))
        (Icc a b) := by
    intro i hi c'
    exact hO j hab hW hKw hW1 (Metric.ball (0 : R2) (r0 / 2)) (r0 / 8) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity)) (by positivity) (gH i c') (hgH i hi c') (AH i) (hAH0 i)
      (fun c c'' p hp k hk t ht ↦ hAH i hi c' c c'' p (hp.trans hj) k (hk.trans hj) t ht)
      (fun _ ↦ 0) y hzero_sm hy hseg 0 le_rfl hzero_box My hMy0 hybox j le_rfl δ hδ hyB c
  have hyin : ∀ s ∈ Icc a b, y s ∈ Metric.ball (0 : R2) (r0 / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hy0 s hs]
  have hyc : ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ y s c') (Icc a b) :=
    fun c' ↦ (EuclideanSpace.proj (𝕜 := ℝ) c').contDiff.comp_contDiffOn hy
  have hHy : ∀ i ∈ Finset.range m, ∀ c', ContDiffOn ℝ ∞ (fun s ↦ gH i c' c s (y s)) (Icc a b) :=
    fun i hi c' ↦ (hgH i hi c' c).comp (contDiffOn_id.prodMk hy) (fun s hs ↦ ⟨hs, hyin s hs⟩)
  have hH0 : ∀ i ∈ Finset.range m, ∀ c', ContDiffOn ℝ ∞ (fun s ↦ gH i c' c s 0) (Icc a b) :=
    fun i hi c' ↦ (hgH i hi c' c).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun s hs ↦ ⟨hs, Metric.mem_ball_self (by positivity)⟩)
  have hSsm : ContDiffOn ℝ ∞ (fun s ↦ gS c s (xc s + y s) - gS c s (xc s)) (Icc a b) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ gS c s (xc s + y s)) (Icc a b) :=
      (hgS c).comp (contDiffOn_id.prodMk (hxc.add hy)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have h2 : ContDiffOn ℝ ∞ (fun s ↦ gS c s (xc s)) (Icc a b) :=
      (hgS c).comp (contDiffOn_id.prodMk hxc) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    exact h1.sub h2
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
  have hbS : (1 + Np + My) ^ j ≤ (1 + Np + My) ^ n := pow_le_pow_right₀ (by linarith) hj
  have hbO : ((1 : ℝ) + 0 + My) ^ j ≤ (1 + My) ^ n := by
    rw [add_zero]; exact pow_le_pow_right₀ (by linarith) hj
  have hSumS : ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), AS p q ≤
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AS p q := by
    refine le_trans (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show j + 1 ≤ n + 1 by omega)) (fun q _ _ ↦ hAS0 p q)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show j + 1 ≤ n + 1 by omega))
      (fun p _ _ ↦ Finset.sum_nonneg fun q _ ↦ hAS0 p q)
  have hSumH : ∀ i, ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), AH i p q ≤
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AH i p q := by
    intro i
    refine le_trans (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show j + 1 ≤ n + 1 by omega)) (fun q _ _ ↦ hAH0 i p q)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show j + 1 ≤ n + 1 by omega))
      (fun p _ _ ↦ Finset.sum_nonneg fun q _ ↦ hAH0 i p q)
  have hst' :
      Kit.Weight.Bdd (Cr * (1 + Np + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AS p q) * δ) W j
      (fun s ↦ gS c s (xc s + y s) - gS c s (xc s)) (Icc a b) := by
    refine Kit.Weight.Bdd.mono hst le_rfl ?_ hW
    have h0 : 0 ≤ ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), AS p q :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAS0 p q
    apply mul_le_mul_of_nonneg_right _ hδ.le
    exact mul_le_mul (mul_le_mul (mul_le_mul (hCSle j hj) hbS (by positivity) hCr0) le_rfl
        hKw0 (by positivity))
      hSumS h0 (by positivity)
  have hterm : ∀ i ∈ Finset.range m, ∀ c' : Fin 2, Kit.Weight.Bdd
      (2 ^ n * Kw * (Gb i + Cr * (1 + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AH i p q) * δ) * δ)
      W j (fun s ↦ y s c' * gH i c' c s (y s)) (Icc a b) := by
    intro i hi c'
    have hd := hdispH i hi c'
    simp only [zero_add] at hd
    have hGbj : Kit.Weight.Bdd (Gb i) W j (fun s ↦ gH i c' c s 0) (Icc a b) :=
      fun q hq x hx ↦ hGb i hi c' c q (hq.trans hj) x hx
    have hsum := Kit.Weight.Bdd.add hab ((hH0 i hi c').of_le (hle j))
        (((hHy i hi c').sub (hH0 i hi c')).of_le (hle j)) hGbj hd
    have hsum' : Kit.Weight.Bdd
        (Gb i + Cr * (1 + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), AH i p q) * δ) W j
        (fun s ↦ gH i c' c s (y s)) (Icc a b) := by
      have heq : (fun s ↦ gH i c' c s 0 + (gH i c' c s (y s) - gH i c' c s 0)) = fun s ↦
          gH i c' c s (y s) := by
        norm_num
      rw [heq] at hsum
      refine Kit.Weight.Bdd.mono hsum le_rfl ?_ hW
      have h0 : 0 ≤ ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), AH i p q :=
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAH0 i p q
      refine add_le_add le_rfl ?_
      apply mul_le_mul_of_nonneg_right _ hδ.le
      exact mul_le_mul (mul_le_mul (mul_le_mul (hCOle j hj) hbO (by positivity) hCr0) le_rfl
          hKw0 (by positivity))
        (hSumH i) h0 (by positivity)
    have hprod := Kit.Weight.Bdd.mul hab hW ((hyc c').of_le (hle j))
        ((hHy i hi c').of_le (hle j)) (hyB c') hsum'
    refine Kit.Weight.Bdd.mono hprod le_rfl ?_ hW
    set G : ℝ := Gb i + Cr * (1 + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
        ∑ q ∈ Finset.range (n + 1), AH i p q) * δ with hGdef
    have : (2 : ℝ) ^ j * Kw * δ * G ≤ 2 ^ n * Kw * G * δ := by
      have hG0 : 0 ≤ G := by
        rw [hGdef]
        have := hGbj 0 (Nat.zero_le _) a (left_mem_Icc.2 hab.le)
        have hW00 : 0 < W 0 := lt_of_lt_of_le zero_lt_one (hW1 0)
        have hGb0 : 0 ≤ Gb i := by
          nlinarith [abs_nonneg (iteratedDerivWithin 0 (fun s ↦ gH i c' c s 0) (Icc a b) a)]
        have : 0 ≤ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AH i p q :=
          Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAH0 i p q
        positivity
      calc (2 : ℝ) ^ j * Kw * δ * G = 2 ^ j * (Kw * G * δ) := by ring
        _ ≤ 2 ^ n * (Kw * G * δ) := mul_le_mul_of_nonneg_right h2j (by positivity)
        _ = 2 ^ n * Kw * G * δ := by ring
    exact this
  set O : ℕ → ℝ := fun i ↦ 2 ^ n * Kw *
    (Gb i + Cr * (1 + My) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (n + 1), AH i p q) * δ)
  have hinner : ∀ i ∈ Finset.range m, Kit.Weight.Bdd (2 * O i * δ) W j
      (fun s ↦ ∑ c' : Fin 2, y s c' * gH i c' c s (y s)) (Icc a b) := by
    intro i hi
    have h := timeReg_layer_ampRows_ring_s_for_2_aux_bdd_sum hab j (Finset.univ : Finset (Fin 2))
      (fun c' s ↦ y s c' * gH i c' c s (y s)) (fun _ ↦ O i * δ)
      (fun c' _ ↦ ((hyc c').mul (hHy i hi c')).of_le (hle j)) (fun c' _ ↦ hterm i hi c')
    refine Kit.Weight.Bdd.mono h le_rfl (le_of_eq ?_) hW
    rw [Fin.sum_univ_two]; ring
  have hOsm : ∀ i ∈ Finset.range m,
      ContDiffOn ℝ ∞ (fun s ↦ ∑ c' : Fin 2, y s c' * gH i c' c s (y s)) (Icc a b) :=
    fun i hi ↦ ContDiffOn.sum fun c' _ ↦ (hyc c').mul (hHy i hi c')
  have houter := timeReg_layer_ampRows_ring_s_for_2_aux_bdd_sum hab j (Finset.range m)
    (fun i s ↦ ∑ c' : Fin 2, y s c' * gH i c' c s (y s)) (fun i ↦ 2 * O i * δ)
    (fun i hi ↦ (hOsm i hi).of_le (hle j)) hinner
  have houter' : Kit.Weight.Bdd ((∑ i ∈ Finset.range m, 2 * O i) * δ) W j
      (fun s ↦ ∑ i ∈ Finset.range m, ∑ c' : Fin 2, y s c' * gH i c' c s (y s)) (Icc a b) :=
    Kit.Weight.Bdd.mono houter le_rfl (le_of_eq (Finset.sum_mul _ _ _).symm) hW
  have hsumS : ContDiffOn ℝ j (fun s ↦ ∑ i ∈ Finset.range m, ∑ c' : Fin 2,
      y s c' * gH i c' c s (y s)) (Icc a b) :=
    ContDiffOn.sum fun i hi ↦ (hOsm i hi).of_le (hle j)
  have hall := Kit.Weight.Bdd.add hab (hSsm.of_le (hle j)) hsumS hst' houter'
  exact Kit.Weight.Bdd.mono hall le_rfl (le_of_eq (add_mul _ _ _).symm) hW

/-- Powers of the generator row base satisfy `Ls^a ≤ Cθ N^(β/8) Ufan a`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_LsU (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ a ≤ n + 1, ∀ Ls : ℝ, 0 ≤ Ls →
      Ls ≤ Kc * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) →
        Ls ^ a ≤ Cθ * T.pl.N l ^ ((T.pl.P l).β / 8) * T.pl.Ufan l k a := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  set W : ℝ := max 1 ((T.pl.varpiS 0)⁻¹ ^ (n + 1))
  have hW1 : 1 ≤ W := le_max_left _ _
  refine ⟨Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)), by positivity,
      fun k _ l hl hlk a ha Ls hLs0 hLs ↦ ?_⟩
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hψpos : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  have hϖpos : 0 < T.pl.varpiS l := (hFS.pos l).2
  have hϖmono : T.pl.varpiS 0 ≤ T.pl.varpiS l := by
    obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
    have hstep : ∀ j, T.pl.varpiS j ≤ T.pl.varpiS (j + 1) := fun j ↦
      (hlad j).trans (by nlinarith [(hFS.pos (j + 1)).2])
    have : ∀ j, T.pl.varpiS 0 ≤ T.pl.varpiS j := fun j ↦ by
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (hstep j)
    exact this l
  have hσ0 : 0 ≤ T.pl.sigmaFlat l := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hψσϖ : T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤ B * T.pl.varpiS l := by
    calc T.pl.psi0 (l + 1) * T.pl.sigmaFlat l = T.pl.sigmaFlat l * T.pl.psi0 (l + 1) := mul_comm _ _
      _ ≤ C₁ * T.pl.varpiS l := (hC₁ l).1
      _ ≤ B * T.pl.varpiS l := mul_le_mul_of_nonneg_right (le_max_right _ _) hϖpos.le
  have hun0 : 0 ≤ envU Cg T n l := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P l).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _)) (pow_nonneg (by
      have := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl).2.1
      linarith) 3)
  have hψσ0 : 0 ≤ T.pl.psi0 (l + 1) * T.pl.sigmaFlat l := mul_nonneg hψpos.le hσ0
  have hunj : envU Cg T n l ^ a ≤ U * N ^ (β / 8) := hU l hl a ha
  have hWj : (T.pl.varpiS 0)⁻¹ ^ a ≤ W := by
    rcases le_or_gt 1 ((T.pl.varpiS 0)⁻¹) with h1 | h1
    · exact (pow_le_pow_right₀ h1 (by omega)).trans (le_max_right _ _)
    · exact (pow_le_one₀ (by positivity) h1.le).trans hW1
  have hun_cur : envU Cg T n l ^ a ≤ U * W * N ^ (β / 8) * T.pl.varpiS l ^ a := by
    have hratio : 1 ≤ (T.pl.varpiS 0)⁻¹ ^ a * T.pl.varpiS l ^ a := by
      rw [← mul_pow]
      apply one_le_pow₀
      rw [inv_mul_eq_div]
      exact (one_le_div hϖ0).mpr hϖmono
    have hX8 : 0 ≤ U * N ^ (β / 8) := mul_nonneg (by linarith) (Real.rpow_nonneg hNpos.le _)
    calc envU Cg T n l ^ a ≤ U * N ^ (β / 8) * 1 := by rw [mul_one]; exact hunj
      _ ≤ U * N ^ (β / 8) * ((T.pl.varpiS 0)⁻¹ ^ a * T.pl.varpiS l ^ a) :=
        mul_le_mul_of_nonneg_left hratio hX8
      _ ≤ U * N ^ (β / 8) * (W * T.pl.varpiS l ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWj (pow_nonneg hϖpos.le _)) hX8
      _ = U * W * N ^ (β / 8) * T.pl.varpiS l ^ a := by ring
  have hψσj : (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a ≤ B ^ (n + 1) * T.pl.varpiS l ^ a := by
    calc (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a ≤
          (B * T.pl.varpiS l) ^ a := pow_le_pow_left₀ hψσ0 hψσϖ a
      _ = B ^ a * T.pl.varpiS l ^ a := mul_pow _ _ _
      _ ≤ B ^ (n + 1) * T.pl.varpiS l ^ a :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hϖpos.le _)
  have hN8 : 1 ≤ N ^ (β / 8) := Real.one_le_rpow hN1 (by positivity)
  have hUi : T.pl.varpiS l ^ a ≤ T.pl.Ufan l k a := hFS.U_own l k a hlk
  have hsum : envU Cg T n l ^ a + (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a ≤
      (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.Ufan l k a := by
    have hB' : B ^ (n + 1) * T.pl.varpiS l ^ a ≤ B ^ (n + 1) * N ^ (β / 8) * T.pl.Ufan l k a := by
      calc B ^ (n + 1) * T.pl.varpiS l ^ a = B ^ (n + 1) * 1 * T.pl.varpiS l ^ a := by ring
        _ ≤ B ^ (n + 1) * N ^ (β / 8) * T.pl.Ufan l k a :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN8 (by positivity)) hUi (pow_nonneg hϖpos.le _)
              (by positivity)
    have hA' : U * W * N ^ (β / 8) * T.pl.varpiS l ^ a ≤ U * W * N ^ (β / 8) * T.pl.Ufan l k a :=
      mul_le_mul_of_nonneg_left hUi (by positivity)
    calc envU Cg T n l ^ a + (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a
        ≤ U * W * N ^ (β / 8) * T.pl.Ufan l k a + B ^ (n + 1) * N ^ (β / 8) * T.pl.Ufan l k a :=
          add_le_add (hun_cur.trans hA') (hψσj.trans hB')
      _ = (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.Ufan l k a := by ring
  have hs0 : 0 ≤ envU Cg T n l ^ a + (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a :=
    add_nonneg (pow_nonneg hun0 _) (pow_nonneg hψσ0 _)
  have hK : Kc ^ a ≤ Kc ^ (n + 1) := pow_le_pow_right₀ hKc (by omega)
  have h2 : (2 : ℝ) ^ a ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc Ls ^ a ≤ (Kc * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) ^
        a := pow_le_pow_left₀ hLs0 hLs a
    _ = Kc ^ a * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a := mul_pow _ _ _
    _ ≤ Kc ^ a * (2 ^ a * (envU Cg T n l ^ a + (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ^ a)) :=
        mul_le_mul_of_nonneg_left (fan_err_rows_aux_add_pow _ _ hun0 hψσ0 a)
          (pow_nonneg (by linarith) _)
    _ ≤ Kc ^ (n + 1) * (2 ^ (n + 1) * ((U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.Ufan l k a)) :=
        mul_le_mul hK (mul_le_mul h2 hsum hs0 (by positivity)) (by positivity) (by positivity)
    _ = Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * T.pl.N l ^ ((T.pl.P l).β / 8) *
        T.pl.Ufan l k a := by
        linarith

/-- `varpiS l Ufan (a - 1) ≤ Ufan a` and `1 ≤ Ufan 0`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_Ushift (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (l k : ℕ) (hlk : l ≤ k) (a : ℕ) (ha : 1 ≤ a) :
    T.pl.varpiS l * T.pl.Ufan l k (a - 1) ≤ T.pl.Ufan l k a ∧ 1 ≤ T.pl.Ufan l k 0 := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  have hstep : ∀ j, T.pl.varpiS j ≤ T.pl.varpiS (j + 1) :=
    fun j ↦ (hlad j).trans (by nlinarith [(hFS.pos (j + 1)).2])
  have hϖmono : ∀ j d, T.pl.varpiS j ≤ T.pl.varpiS (j + d) := fun j d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
        exact ih.trans (by rw [show j + (d + 1) = j + d + 1 by omega]; exact hstep (j + d))
  have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  refine ⟨?_, by simpa using hFS.U_own l k 0 hlk⟩
  unfold TowerData.Ufan
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hlm : l ≤ m := (Finset.mem_Icc.mp hm).1
  have hϖlm : T.pl.varpiS l ≤ T.pl.varpiS m := by
    have := hϖmono l (m - l); rwa [show l + (m - l) = m by omega] at this
  have hψm : 0 ≤ T.pl.psi0 (m + 1) := (hFS.pos m).1.le
  have hϖm : 0 ≤ T.pl.varpiS m := (hFS.pos m).2.le
  calc T.pl.varpiS l * (T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (a - 1))
      ≤ T.pl.varpiS m * (T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (a - 1)) :=
        mul_le_mul_of_nonneg_right hϖlm (mul_nonneg hψm (pow_nonneg hϖm _))
    _ = T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a := by
        rw [show a = a - 1 + 1 by omega, pow_succ]; simp; ring

/-- Rows with value `C N^(-2+2β) P` and derivatives `C σ_flat N^(-2+17β/8) P Ufan (a - 1)` are all
at most `Cu C N^(-2+4β) P Ufan a`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_rowUnify (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) :
    ∃ Cu : ℝ, 1 ≤ Cu ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ (C : ℝ), 0 ≤ C → ∀ (n : ℕ) (r : ℕ → ℝ),
      r 0 ≤ C * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) →
      (∀ a, 1 ≤ a → a ≤ n + 1 →
        r a ≤ C * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) *
          (T.pl.P l).gauge (Cg (T.pl.P l).β)) *
          T.pl.Ufan l k (a - 1)) →
      ∀ a ≤ n + 1, r a ≤
        (Cu * C * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))) *
        T.pl.Ufan l k a := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hκ := hT.kpos
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B * Cs, by nlinarith, ?_⟩
  intro k _ l hl hlk C hC0 n r h0 ha a han
  obtain ⟨hNe, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  set P : ℝ := (T.pl.P l).gauge (Cg (T.pl.P l).β) with hPdef
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    unfold LayerParams.gauge
    rw [← hNleq]
    exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
  have hU0 : ∀ a, 0 < T.pl.Ufan l k a := fun a ↦ hFS.U_pos l k a hlk
  obtain ⟨-, hU1⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_Ushift NStar Cr Cg K hK χ₀ hχ η T hT
      l k hlk 1 le_rfl
  have hA1 := SolutionConstruction.fan_err_rows_aux_Aflat_ge NStar T.pl hT.toCore l
  have hψle1 : T.pl.psi0 (l + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (l + 1) (hT.state (l + 1) (by omega))).1 (l + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hσψ : T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ B * T.pl.varpiS l :=
    (hC₁ l).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hϖ.le)
  have hNψ : N ^ (-(3 / 2 * β)) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := by
    have hs := hsize l hl
    have h1 : 1 ≤ Real.sqrt (T.pl.Aflat l) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA1
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat l) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN0.le _)
      _ ≤ Cs * T.pl.psi0 (l + 1) ^ 2 := hs
  have hσ0 : 0 ≤ T.pl.sigmaFlat l := Real.sqrt_nonneg _
  have hσN : T.pl.sigmaFlat l * N ^ (-(3 / 2 * β)) ≤ B * Cs * T.pl.varpiS l := by
    calc T.pl.sigmaFlat l * N ^ (-(3 / 2 * β)) ≤ T.pl.sigmaFlat l * (Cs * T.pl.psi0 (l + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hNψ hσ0
      _ = Cs * T.pl.psi0 (l + 1) * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) := by ring
      _ ≤ Cs * T.pl.psi0 (l + 1) * (B * T.pl.varpiS l) :=
        mul_le_mul_of_nonneg_left hσψ (by positivity)
      _ ≤ Cs * 1 * (B * T.pl.varpiS l) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψle1 (by linarith))
              (by positivity)
      _ = B * Cs * T.pl.varpiS l := by ring
  have hsplit : N ^ (-2 + 17 / 8 * β) = N ^ (-2 + 29 / 8 * β) * N ^ (-(3 / 2 * β)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h29 : N ^ (-2 + 29 / 8 * β) ≤ N ^ (-2 + 4 * β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have h2β : N ^ (-2 + 2 * β) ≤ N ^ (-2 + 4 * β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hX4 : 0 ≤ N ^ (-2 + 4 * β) := Real.rpow_nonneg hN0.le _
  have hBCs1 : 1 ≤ B * Cs := by nlinarith
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · subst ha0
    refine h0.trans ?_
    calc C * (N ^ (-2 + 2 * β) * P) ≤ C * (N ^ (-2 + 4 * β) * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2β hP0) hC0
      _ = 1 * C * (N ^ (-2 + 4 * β) * P) * 1 := by ring
      _ ≤ (B * Cs) * C * (N ^ (-2 + 4 * β) * P) * T.pl.Ufan l k 0 := by
          apply mul_le_mul _ hU1 zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBCs1 hC0)
              (mul_nonneg hX4 hP0)
  · obtain ⟨hshift, -⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_Ushift NStar Cr Cg K hK χ₀ hχ η T
        hT l k hlk a hapos
    refine (ha a hapos han).trans ?_
    have hUa1 : 0 ≤ T.pl.Ufan l k (a - 1) := (hU0 _).le
    have hkey : T.pl.sigmaFlat l * N ^ (-2 + 17 / 8 * β) ≤
        N ^ (-2 + 4 * β) * (B * Cs * T.pl.varpiS l) := by
      rw [hsplit, show T.pl.sigmaFlat l * (N ^ (-2 + 29 / 8 * β) * N ^ (-(3 / 2 * β))) =
        N ^ (-2 + 29 / 8 * β) * (T.pl.sigmaFlat l * N ^ (-(3 / 2 * β))) by ring]
      exact mul_le_mul h29 hσN (mul_nonneg hσ0 (Real.rpow_nonneg hN0.le _)) hX4
    calc C * (T.pl.sigmaFlat l * N ^ (-2 + 17 / 8 * β) * P) * T.pl.Ufan l k (a - 1)
        = C * P * T.pl.Ufan l k (a - 1) * (T.pl.sigmaFlat l * N ^ (-2 + 17 / 8 * β)) := by ring
      _ ≤ C * P * T.pl.Ufan l k (a - 1) * (N ^ (-2 + 4 * β) * (B * Cs * T.pl.varpiS l)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = (B * Cs) * C * (N ^ (-2 + 4 * β) * P) * (T.pl.varpiS l * T.pl.Ufan l k (a - 1)) := by ring
      _ ≤ (B * Cs) * C * (N ^ (-2 + 4 * β) * P) * T.pl.Ufan l k a :=
          mul_le_mul_of_nonneg_left hshift (by positivity)

/-- `N^(-2+4β) P Ufan a` is bounded uniformly. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_deltaW_le (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → n ≤ Tower.m0β (T.pl.P l).β → ∀ a ≤ n + 1,
      (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) *
        T.pl.Ufan l k a ≤ M := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hκ := hT.kpos
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hUv := hFS.U_varpi
  choose Cu hCu using hUv
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  set G : ℝ := max 1 (B * Real.sqrt κc * Cs)
  have hG1 : 1 ≤ G := le_max_left _ _
  set M : ℝ := 1 + (∑ a ∈ Finset.range (n + 2), |Cu a|) * G ^ (n + 1) with hMdef
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (n + 2), |Cu a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨M, by rw [hMdef]; nlinarith [pow_nonneg (zero_le_one.trans hG1) (n + 1)], ?_⟩
  intro k _ l hl hlk hguard a ha
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  set N : ℝ := T.pl.N l
  set β : ℝ := (T.pl.P l).β
  have hβ : 0 < β := (T.pl.P l).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P l).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
  have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
  have hψle1 : T.pl.psi0 (l + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (l + 1) (hT.state (l + 1) (by omega))).1 (l + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hσle : T.pl.sigmaFlat l ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
    have hs := hsize l hl
    have hX : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
    have hsqA : Real.sqrt (T.pl.Aflat l) ≤ Cs * T.pl.psi0 (l + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hX.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (l + 1) ^ 2 ≤ 1 := by nlinarith
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat l) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (l + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
      _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
  have hϖle : T.pl.varpiS l ≤ G * N ^ (3 / 2 * β) := by
    have h := (hC₁ l).2
    calc T.pl.varpiS l ≤ C₁ * T.pl.sigmaFlat l * T.pl.psi0 (l + 1) := h
      _ ≤ B * T.pl.sigmaFlat l * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
              hψle1 hψ.le
          exact mul_nonneg (zero_le_one.trans hB1) (Real.sqrt_nonneg _)
      _ ≤ B * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) * 1 := by nlinarith
      _ = (B * Real.sqrt κc * Cs) * N ^ (3 / 2 * β) := by ring
      _ ≤ G * N ^ (3 / 2 * β) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN0.le _)
  have hϖa : T.pl.varpiS l ^ a ≤ G ^ (n + 1) * N ^ (3 / 2 * β * a) := by
    calc T.pl.varpiS l ^ a ≤ (G * N ^ (3 / 2 * β)) ^ a := pow_le_pow_left₀ hϖ.le hϖle a
      _ = G ^ a * N ^ (3 / 2 * β * a) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 2 * β)) a, ← Real.rpow_mul hN0.le]
      _ ≤ G ^ (n + 1) * N ^ (3 / 2 * β * a) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG1 ha) (Real.rpow_nonneg hN0.le _)
  have hUa : T.pl.Ufan l k a ≤ |Cu a| * T.pl.varpiS l ^ a :=
    (hCu a l k hlk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hϖ.le _))
  have hCua : |Cu a| ≤ ∑ a' ∈ Finset.range (n + 2), |Cu a'| :=
    Finset.single_le_sum (f := fun a' ↦ |Cu a'|) (fun a' _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
  have haR : (a : ℝ) ≤ (Tower.m0β β : ℝ) + 1 := by
    have : a ≤ Tower.m0β β + 1 := ha.trans (by omega)
    exact_mod_cast this
  have hexp : -2 + 4 * β + β / 4 + 3 / 2 * β * a ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left haR (show (0 : ℝ) ≤ 3 / 2 * β by positivity)]
  have hNpow : N ^ (-2 + 4 * β) * N ^ (β / 4) * N ^ (3 / 2 * β * a) ≤ 1 := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp
  calc (N ^ (-2 + 4 * β) * (T.pl.P l).gauge (Cg β)) * T.pl.Ufan l k a
      ≤ (N ^ (-2 + 4 * β) * N ^ (β / 4)) * (|Cu a| * (G ^ (n + 1) * N ^ (3 / 2 * β * a))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hN0.le _))
          (hUa.trans (mul_le_mul_of_nonneg_left hϖa (abs_nonneg _))) (hFS.U_pos l k a hlk).le
            (by positivity)
    _ = |Cu a| * G ^ (n + 1) * (N ^ (-2 + 4 * β) * N ^ (β / 4) * N ^ (3 / 2 * β * a)) := by ring
    _ ≤ |Cu a| * G ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hNpow (by positivity)
    _ ≤ (∑ a' ∈ Finset.range (n + 2), |Cu a'|) * G ^ (n + 1) :=
        by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCua (by positivity)
    _ ≤ M := by rw [hMdef]; linarith

/-- The parked amplitude `thetaPark` of layer `m` is at most `|Θ_m(t_m)|`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaPark (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ)
    (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) :
    (T.pl.P m).thetaPark ≤ |T.pl.Theta m (T.pl.t m)| := by
  have hSR : T.StateRed Cg k := (hT.state k hk).1
  obtain ⟨tv, -, -, -, -, -, -, hgrow⟩ := (hT.state k hk).2.birth m hm hmk
  have hgrow' : Real.exp (T.pl.P m).Λ ≤ T.pl.growth m (T.pl.t m) := by linarith
  have hramp_end := hSR.ramp_end m hm hmk
  have hNprev : 0 < T.pl.N (m - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (m - 1)
  have hramp : T.pl.ramp m (T.pl.t m) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have h : (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m - T.pl.tIn m := by linarith
    calc (1 : ℝ) = T.pl.N (m - 1) * (T.pl.N (m - 1))⁻¹ := by field_simp
      _ ≤ T.pl.N (m - 1) * (T.pl.t m - T.pl.tIn m) := mul_le_mul_of_nonneg_left h hNprev.le
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hden : 0 < ((T.pl.P m).m0 : ℝ) + (T.pl.P m).β := by
    have := (T.pl.P m).β_pos; positivity
  have hG : (T.pl.P m).N ^ (((T.pl.P m).m0 : ℝ) + (T.pl.P m).β) ≤ T.pl.growth m (T.pl.t m) := by
    refine le_trans (le_of_eq ?_) hgrow'
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  have hG0 : 0 ≤ T.pl.growth m (T.pl.t m) := le_trans (Real.rpow_nonneg hNpos.le _) hG
  unfold TowerData.Theta
  rw [ite_eq_right (show m ≠ 0 by omega), hramp]
  unfold LayerParams.thetaSeed LayerParams.thetaPark Tower.TowerData.sgnAmp
  rw [abs_mul, abs_neg, abs_one, one_mul, one_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) hG0)]
  have hseed : 0 ≤ (T.pl.P m).N ^ (-(1 : ℝ) - (T.pl.P m).m0) := Real.rpow_nonneg hNpos.le _
  calc (T.pl.P m).N ^ (-1 + (T.pl.P m).β)
      = (T.pl.P m).N ^ (-(1 : ℝ) - (T.pl.P m).m0) * (T.pl.P m).N ^
        (((T.pl.P m).m0 : ℝ) + (T.pl.P m).β) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
    _ ≤ (T.pl.P m).N ^ (-(1 : ℝ) - (T.pl.P m).m0) * T.pl.growth m (T.pl.t m) :=
      mul_le_mul_of_nonneg_left hG hseed

/-- The amplitude `|Θ_m|` stays above `e^(-2) thetaPark > 0` on every stage `k ≥ m`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaLower (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (k : ℕ) (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (u : ℝ) (hu : u ∈ T.pl.I k) :
    Real.exp (-2) * (T.pl.P m).thetaPark ≤ |T.pl.Theta m u| ∧ 0 < (T.pl.P m).thetaPark := by
  have hk : 1 ≤ k := by omega
  have hSR1 : T.StateRed Cg (k + 1) := (hT.state (k + 1) (by omega)).1
  have hSRk : T.StateRed Cg k := (hT.state k hk).1
  have hpark := siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaPark NStar Cr Cg K hK χ₀ hχ η T
      hT k hk m hm hmk
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hθP : 0 < (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos
  have htm : T.pl.t m ≤ T.pl.t k := hSRk.t_mono.monotoneOn (by simpa using hmk) (by simp) hmk
  have huI : u ∈ Icc (T.pl.t m) (T.pl.t (k + 1)) := ⟨htm.trans hu.1, hu.2⟩
  obtain ⟨hlo, -⟩ := hSR1.S5_amp m (by omega) u huI
  rw [ite_eq_right (show m ≠ 0 by omega)] at hlo
  have hβ := (T.pl.P m).β_pos
  have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m :=
    (hNreg _ hβ).trans (hT.thresholds m hm)
  obtain ⟨-, hgauge⟩ := SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) hβ hthr
  have hN1 : 1 ≤ T.pl.N m := by
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older m hm (T.pl.t m) ⟨le_rfl,
          ((staircase_facts_ring NStar Cr Cg T hT).t_strictMono (Nat.lt_succ_self _)).le⟩ m
          hm le_rfl
    obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
    have hNe : Real.exp 1 ≤ T.pl.N m := by rw [hNm]; exact hH.gauge.N_ge
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N m := by linarith
  have hslot : T.pl.N m ^ (-(1 : ℝ)) * T.gaugeL Cg m ≤ 1 := by
    have hP : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
      unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm]; exact hgauge
    have hP1 : T.gaugeL Cg m ≤ T.pl.N m ^ (1 : ℝ) :=
      hP.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P m).β_le]))
    calc T.pl.N m ^ (-(1 : ℝ)) * T.gaugeL Cg m ≤ T.pl.N m ^ (-(1 : ℝ)) * T.pl.N m ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hP1 (Real.rpow_nonneg hN0.le _)
      _ = 1 := by rw [← Real.rpow_add hN0]; norm_num
  have hexp : Real.exp (-2) ≤
      Real.exp (-(1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.gaugeL Cg m)) := by
    apply Real.exp_le_exp.2
    have hc : (1e-8 : ℝ) * (1 + 1.1e-5) ≤ 1 := by norm_num
    linarith [hslot, hc]
  have hΘ0 : 0 < |T.pl.Theta m (T.pl.t m)| := lt_of_lt_of_le hθP hpark
  refine ⟨?_, hθP⟩
  have h := (hexp.trans hlo)
  rw [le_div_iff₀ hΘ0] at h
  calc Real.exp (-2) * (T.pl.P m).thetaPark ≤ Real.exp (-2) * |T.pl.Theta m (T.pl.t m)| :=
        mul_le_mul_of_nonneg_left hpark (Real.exp_pos _).le
    _ ≤ |T.pl.Theta m u| := h

/-- Bootstrap for `y' = D - V`: the bound sequence `B` with `B (j + 1) ≥ (A_j(B_j) B_j + Vb) / ϖ`
gives weighted rows of `y` and of `D - V`. -/
theorem siteRows_of_nodeRows_ring_s_pot_12_aux_recursionT {Kw : ℝ} {W : ℕ → ℝ}
    (hW : Kit.Weight.SubMult Kw W)
    (hW0 : 1 ≤ W 0) (ϖ : ℝ) (hϖ : 0 < ϖ) (hshift : ∀ m, ϖ * W m ≤ W (m + 1)) {a b : ℝ} (hab : a < b)
    (n : ℕ) (y : ℝ → R2) (D V : Fin 2 → ℝ → ℝ)
    (hy' : ∀ c : Fin 2, ∀ s ∈ Icc a b, HasDerivWithinAt (fun s ↦ y s c) (D c s - V c s) (Icc a b) s)
    (δ0 : ℝ) (hδ0 : 0 < δ0) (hy0 : ∀ c : Fin 2, ∀ s ∈ Icc a b, |y s c| ≤ δ0)
    (hDC : ∀ c, ContDiffOn ℝ ∞ (D c) (Icc a b)) (hVC : ∀ c, ContDiffOn ℝ ∞ (V c) (Icc a b))
    (Vb : ℝ) (hV : ∀ c, Kit.Weight.Bdd Vb W n (V c) (Icc a b))
    (A : ℕ → ℝ → ℝ)
    (hD : ∀ j ≤ n, ∀ δ : ℝ, 0 < δ → (∀ c, Kit.Weight.Bdd δ W j (fun s ↦ y s c) (Icc a b)) →
      ∀ c, Kit.Weight.Bdd (A j δ * δ) W j (D c) (Icc a b))
    (B : ℕ → ℝ) (hB0 : δ0 ≤ B 0)
    (hBstep : ∀ j ≤ n, (A j (B j) * B j + Vb) / ϖ ≤ B (j + 1) ∧ δ0 ≤ B (j + 1)) :
    (∀ j ≤ n + 1, ∀ c, Kit.Weight.Bdd (B j) W j (fun s ↦ y s c) (Icc a b)) ∧
    (∀ c, Kit.Weight.Bdd (A n (B n) * B n + Vb) W n (fun s ↦ D c s - V c s) (Icc a b)) := by
  have hWpos : ∀ m, 0 < W m := hW.pos
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hWpos m).le
  have hBge : ∀ j, j ≤ n + 1 → δ0 ≤ B j := by
    intro j hj
    rcases j with _ | j
    · exact hB0
    · exact (hBstep j (by omega)).2
  have hBpos : ∀ j, j ≤ n + 1 → 0 < B j := fun j hj ↦ hδ0.trans_le (hBge j hj)
  have top : ∀ {f : ℝ → ℝ} (j : ℕ), ContDiffOn ℝ ∞ f (Icc a b) →
      ContDiffOn ℝ (j : ℕ∞) f (Icc a b) :=
    fun j h ↦ h.of_le (by exact_mod_cast le_top)
  have hDV : ∀ j ≤ n, ∀ c, (∀ c, Kit.Weight.Bdd (B j) W j (fun s ↦ y s c) (Icc a b)) →
      Kit.Weight.Bdd (A j (B j) * B j + Vb) W j (fun s ↦ D c s - V c s) (Icc a b) := by
    intro j hjn c hy
    have hDj := hD j hjn (B j) (hBpos j (by omega)) hy c
    have hVj : Kit.Weight.Bdd Vb W j (V c) (Icc a b) := fun m hm x hx ↦ hV c m (hm.trans hjn) x hx
    have hneg : Kit.Weight.Bdd Vb W j (fun s ↦ (-1) * V c s) (Icc a b) := by
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top j (hVC c)) hVj
      simp only [abs_neg, abs_one, one_mul] at h
      exact h
    have h :=
      Kit.Weight.Bdd.add hab (top j (hDC c))
          (top j ((hVC c).const_smul (-1 : ℝ)) |>.congr (fun x _ ↦ by simp [smul_eq_mul]))
      hDj hneg
    refine fun m hm x hx ↦ (le_of_eq ?_).trans (h m hm x hx)
    congr 2
    funext s; ring
  have key : ∀ j, j ≤ n + 1 → ∀ c, Kit.Weight.Bdd (B j) W j (fun s ↦ y s c) (Icc a b) := by
    intro j
    induction j with
    | zero =>
      intro _ c m hm x hx
      have hm0 : m = 0 := by omega
      subst hm0
      rw [iteratedDerivWithin_zero]
      calc |y x c| ≤ δ0 := hy0 c x hx
        _ ≤ B 0 * 1 := by rw [mul_one]; exact hB0
        _ ≤ B 0 * W 0 := mul_le_mul_of_nonneg_left hW0 (hBpos 0 (Nat.zero_le _)).le
    | succ j ih =>
      intro hj c
      have hjn : j ≤ n := by omega
      have hy := ih (by omega)
      have hp := hDV j hjn c hy
      have hst := (hBstep j hjn).1
      exact Kit.Weight.Bdd.of_deriv hab (hy' c)
        (fun m hm x hx ↦ (hp m hm x hx).trans (by
          have h1 : (A j (B j) * B j + Vb) * W m = ((A j (B j) * B j + Vb) / ϖ) * (ϖ * W m) := by
            grind
          rw [h1]
          exact mul_le_mul hst (hshift m) (mul_nonneg hϖ.le (hWnn m))
              (hBpos (j + 1) (by omega)).le))
        (fun x hx ↦ (hy0 c x hx).trans (by
          have h1 : δ0 ≤ B (j + 1) := hBge (j + 1) (by omega)
          have := mul_le_mul h1 hW0 zero_le_one (hBpos (j + 1) (by omega)).le
          linarith))
  exact ⟨key, fun c ↦ hDV n le_rfl c (key n (by omega))⟩

/-- Iterated derivatives within `[a₀, ∞)` and within `[0, ∞)` agree at points `s > a₀ ≥ 0`. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_IciCongr {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : ℝ → V) {a₀ s : ℝ}
    (h0 : 0 ≤ a₀) (hs : a₀ < s) (l : ℕ) : iteratedDerivWithin l f (Ici a₀) s =
      iteratedDerivWithin l f (Ici 0) s := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Ioi_mem_nhds hs] with x hx
  show (x ∈ Ici a₀) = (x ∈ Ici (0 : ℝ))
  simp only [mem_Ici]
  exact propext ⟨fun _ ↦ le_trans h0 (le_of_lt hx), fun _ ↦ le_of_lt hx⟩

/-- The stage times increase and stay below `Tstar`. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_stage (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    (∀ k, T.pl.t (k + 1) < T.pl.Tstar) ∧ (∀ k, T.pl.t k < T.pl.t (k + 1)) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  exact ⟨fun k ↦ hSF.t_lt (k + 1), fun k ↦ hSF.t_strictMono (Nat.lt_succ_self k)⟩

/-- The relative node position is smooth on `[tIn l, Tstar)`. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (l : ℕ) (h0 : 0 ≤ T.pl.tIn l) :
    ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := by
  have h1 := hΘ.node l
  have h2 : ContDiffOn ℝ ∞ T.xc (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := hΘ.xc.mono fun s hs ↦
      ⟨h0.trans hs.1, hs.2⟩
  exact (h1.sub h2).congr fun s _ ↦ rfl

end SolutionConstruction
end Ring
end EulerBlowup
