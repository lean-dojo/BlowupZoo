/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Evolution.Tower.Layers
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.TimeRates.MovingNode
import EulerBlowup.Layer.TimeRates.Transport.Smoothness

import EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets
import CAS.CEGA
public import EulerBlowup.SolutionConstruction.FanRing.LogA.Riccati
public import EulerBlowup.Layer.TimeRates.ShearDecomp.TimeRows
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# Taylor remainders and entry bounds along a moving point

Time derivatives of a function read along a moving point, minus its Taylor polynomial, are bounded
by the Taylor terms and the remainder (`iteratedDerivWithin_sub_taylorTrunc_le_ring`,
`taylorTrunc_sub_weightBdd_ring`). We bound the entries of iterated derivatives of a matrix path
and the rows of the displacement differences of the entries of a site gradient
(`time_rates_site_grad_disp_ring_s_asm_4_aux_entryBound`), with the order budgets they need.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Time derivatives commute with the spatial Taylor truncation. -/
private theorem time_rates_site_grad_disp_ring_s_asm_2_aux_dt_taylorTrunc {a b : ℝ} (hab : a < b)
    (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) (K p : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) (x : R2) :
    iteratedDerivWithin p (fun s ↦ Analysis.taylorTrunc K (F s) x) (Icc a b) t =
      Analysis.taylorTrunc K (fun y ↦ iteratedDerivWithin p (fun s ↦ F s y) (Icc a b) t) x := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hjet : ∀ (w : List (Fin 2)),
      ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (F s) 0) (Icc a b) := by
    intro w
    have h := (Kit.iterPartial_slice_contDiffOn F a b hF w).1
    exact h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hcomm : ∀ (w : List (Fin 2)),
      iteratedDerivWithin p (fun s ↦ iteratedPartialDeriv w (F s) 0) (Icc a b) t =
      iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin p (fun s ↦ F s y) (Icc a b) t) 0 :=
    fun w ↦ Layer.timeRows_Xt_aux_comm hab w F hF p t ht 0
  have hterm : ∀ (c : ℝ) (w : List (Fin 2)),
      ContDiffWithinAt ℝ ∞ (fun s ↦ c * iteratedPartialDeriv w (F s) 0) (Icc a b) t :=
    fun c w ↦ contDiffWithinAt_const.mul ((hjet w).contDiffWithinAt ht)
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  rw [iteratedDerivWithin_fun_sum ht hU (fun i _ ↦ ContDiffWithinAt.sum fun j _ ↦
      (hterm _ _).of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDerivWithin_fun_sum ht hU (fun j _ ↦ (hterm _ _).of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_const_mul ht hU _
      (((hjet _).contDiffWithinAt ht).of_le (by exact_mod_cast le_top)), hcomm]

/-- Rows of the Taylor remainder `F(s, y(s)) - taylorTrunc K F(s)(y(s))` along a small path. -/
private theorem time_rates_site_grad_disp_ring_s_asm_2_aux_remRows (K j : ℕ) (hKj : j ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (ρ : ℝ), 0 < ρ → 4 * ρ ≤ 1 →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → ∀ (δ : ℝ), 0 < δ → δ ≤ ρ →
    (∀ s ∈ Icc a b, ‖y s‖ ≤ δ) → ∀ (My : ℝ), 1 ≤ My →
    (∀ l, 1 ≤ l → l ≤ j → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ (B : ℕ → ℝ), (∀ p, 0 ≤ B p) →
    (∀ p ≤ j, ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (B p)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ F s (y s) - Analysis.taylorTrunc K (F s) (y s)) (Icc a b) t| ≤
        C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * (ρ⁻¹) ^ (K + 1) * δ ^
          (K + 1 - j) := by
  obtain ⟨CT, hCT0, hT⟩ := Layer.time_rates_force_good_transport_ring_s_asm_1_aux_taylorBall K
  obtain ⟨CR, hCR0, hR⟩ := rowTransportOn_ring j 0
  refine ⟨CR * ((j : ℝ) + 1) * (CT * 4 ^ (K + 1) * 3 ^ (K + 1)), by positivity, ?_⟩
  intro a b hab F hF ρ hρ hρ1 y hy δ hδ hδρ hy0 My hMy1 hy1 B hB0 hB i hi t ht
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hδ1 : 3 * δ ≤ 1 := by linarith
  have hρ1' : 4 * ρ ≤ 1 := hρ1
  set G : ℝ → R2 → ℝ := fun s x ↦ F s x - Analysis.taylorTrunc K (F s) x
  have hTj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc K (F z.1) z.2)
      (Icc a b ×ˢ univ) :=
    Layer.pjw_s_pot_6_aux2_taylor_local isOpen_univ (mem_univ _) hF K
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ) := hF.sub hTj
  set V : Set R2 := Metric.ball (0 : R2) (3 * δ) with hVdef
  set W : Set R2 := Metric.ball (0 : R2) δ with hWdef
  have hW : ∀ s ∈ Icc a b, ∀ x ∈ W, x + y s ∈ V := by
    intro s hs x hx
    rw [hWdef, Metric.mem_ball, dist_zero_right] at hx
    rw [hVdef, Metric.mem_ball, dist_zero_right]
    calc ‖x + y s‖ ≤ ‖x‖ + ‖y s‖ := norm_add_le _ _
      _ < δ + δ := by linarith [hy0 s hs]
      _ ≤ 3 * δ := by linarith
  have hGV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ V) :=
    hG.mono (Set.prod_mono le_rfl (Set.subset_univ _))
  set AG : ℕ → ℕ → ℝ := fun p q ↦ CT * B p * ((4 * ρ)⁻¹) ^ (K + 1) * (3 * δ) ^ (K + 1 - q) with hAG
  have hAG0 : ∀ p q, 0 ≤ AG p q := fun p q ↦ by rw [hAG]; have := hB0 p; positivity
  have hGrows : ∀ p ≤ j, ∀ q ≤ 0 + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V q (fun x ↦ iteratedDerivWithin p (fun s ↦ G s x) (Icc a b) t) ≤
        ENNReal.ofReal (AG p q) := by
    intro p hp q hq t' ht'
    set fp : R2 → ℝ := fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t'
    have hfps : ContDiff ℝ ∞ fp := Layer.timeRows_mul_fun_aux_xsmooth hab F hF p t' ht'
    have hid : (fun x ↦ iteratedDerivWithin p (fun s ↦ G s x) (Icc a b) t') = fun x ↦
        fp x - Analysis.taylorTrunc K fp x := by
      funext x
      have h1 : ContDiffWithinAt ℝ p (fun s ↦ F s x) (Icc a b) t' :=
        ((Layer.timeRows_mul_fun_aux_tslice hab F hF x).contDiffWithinAt ht').of_le
          (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ p (fun s ↦ Analysis.taylorTrunc K (F s) x) (Icc a b) t' :=
        ((Layer.timeRows_mul_fun_aux_tslice hab (fun s x ↦
          Analysis.taylorTrunc K (F s) x) hTj x).contDiffWithinAt ht').of_le
          (by exact_mod_cast le_top)
      change iteratedDerivWithin p (fun s ↦ F s x - Analysis.taylorTrunc K (F s) x) (Icc a b) t' = _
      rw [show (fun s ↦ F s x - Analysis.taylorTrunc K (F s) x) =
          (fun s ↦ F s x) - (fun s ↦ Analysis.taylorTrunc K (F s) x) from rfl,
        iteratedDerivWithin_sub ht' hU h1 h2,
          time_rates_site_grad_disp_ring_s_asm_2_aux_dt_taylorTrunc hab F hF K p ht' x]
    rw [hid]
    refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    have hx' : ‖x‖ ≤ 3 * δ := by
      rw [hVdef, Metric.mem_ball, dist_zero_right] at hx; exact hx.le
    have h4 : ‖x‖ ≤ 4 * ρ := by linarith
    have hTe := hT (4 * ρ) (by positivity) hρ1' fp (B p) (hB0 p) hfps
      (fun k hk ↦ by grind)
      w (by omega) x h4
    refine hTe.trans ?_
    rw [hAG]
    have hpow : ‖x‖ ^ (K + 1 - w.length) ≤ (3 * δ) ^ (K + 1 - q) := by
      calc ‖x‖ ^ (K + 1 - w.length) ≤ (3 * δ) ^ (K + 1 - w.length) :=
            pow_le_pow_left₀ (norm_nonneg _) hx' _
        _ ≤ (3 * δ) ^ (K + 1 - q) := pow_le_pow_of_le_one (by positivity) hδ1 (by omega)
    have h0 : 0 ≤ CT * B p * ((4 * ρ)⁻¹) ^ (K + 1) := by have := hB0 p; positivity
    exact mul_le_mul_of_nonneg_left hpow h0
  have htr := hR hab (fun s x ↦ G s x) y V W Metric.isOpen_ball Metric.isOpen_ball hW hGV hy
      AG hAG0 hGrows My
    (zero_le_one.trans hMy1) hy1 i hi 0 le_rfl t ht
  have hsum0 : 0 ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), AG p (0 + q) :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAG0 p _
  have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) htr
      ([] : List (Fin 2)) (by simp)
      (0 : R2) (Metric.mem_ball_self hδ)
  simp only [iteratedPartialDeriv_word, zero_add] at hpt
  refine hpt.trans ?_
  set Cst : ℝ := CT * 4 ^ (K + 1) * 3 ^ (K + 1) with hCst
  set X : ℝ := (ρ⁻¹) ^ (K + 1) * δ ^ (K + 1 - j) with hX
  have hAGle : ∀ p ∈ Finset.range (i + 1), ∀ q ∈ Finset.range (i + 1),
      AG p q ≤ Cst * B p * X := by
    intro p _ q hq
    have hq' : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [hAG, hCst, hX]
    have e1 : ((4 * ρ)⁻¹) ^ (K + 1) = (4⁻¹) ^ (K + 1) * (ρ⁻¹) ^ (K + 1) := by rw [mul_inv, mul_pow]
    have h41 : (4⁻¹ : ℝ) ^ (K + 1) ≤ 4 ^ (K + 1) := by
      calc (4⁻¹ : ℝ) ^ (K + 1) ≤ 1 ^ (K + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 4 ^ (K + 1) := by rw [one_pow]; exact one_le_pow₀ (by norm_num)
    have h3 : (3 * δ) ^ (K + 1 - q) ≤ 3 ^ (K + 1) * δ ^ (K + 1 - j) := by
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ?_ (by positivity)
          (by positivity)
      exact pow_le_pow_of_le_one hδ.le (by linarith) (by omega)
    have hBp := hB0 p
    calc CT * B p * (4 * ρ)⁻¹ ^ (K + 1) * (3 * δ) ^ (K + 1 - q)
        = CT * B p * ((4⁻¹) ^ (K + 1) * (ρ⁻¹) ^ (K + 1)) * (3 * δ) ^ (K + 1 - q) := by rw [e1]
      _ ≤ CT * B p * (4 ^ (K + 1) * (ρ⁻¹) ^ (K + 1)) * (3 ^ (K + 1) * δ ^ (K + 1 - j)) := by
          gcongr
      _ = CT * 4 ^ (K + 1) * 3 ^ (K + 1) * B p * ((ρ⁻¹) ^ (K + 1) * δ ^ (K + 1 - j)) := by ring
  have hSB : 0 ≤ ∑ p ∈ Finset.range (j + 1), B p := Finset.sum_nonneg fun p _ ↦ hB0 p
  have hSBi : ∑ p ∈ Finset.range (i + 1), B p ≤ ∑ p ∈ Finset.range (j + 1), B p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun p _ _ ↦ hB0 p
  have hsum : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), AG p q ≤
      ((j : ℝ) + 1) * Cst * X * ∑ p ∈ Finset.range (j + 1), B p := by
    have h1 : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), AG p q ≤
        ∑ p ∈ Finset.range (i + 1), ∑ _ ∈ Finset.range (i + 1), Cst * B p * X := by
      refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
      exact hAGle p hp q hq
    have h2 : ∑ p ∈ Finset.range (i + 1), ∑ _ ∈ Finset.range (i + 1), Cst * B p * X =
        ((i : ℝ) + 1) * Cst * X * ∑ p ∈ Finset.range (i + 1), B p := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h2] at h1
    refine h1.trans ?_
    have hij : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
    have hSBi0 : 0 ≤ ∑ p ∈ Finset.range (i + 1), B p := Finset.sum_nonneg fun p _ ↦ hB0 p
    gcongr
  have h2i : (1 + My) ^ i ≤ (1 + My) ^ j := pow_le_pow_right₀ (by linarith) hi
  calc CR * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), AG p q) * (1 + My) ^ i
      ≤ CR * (((j : ℝ) + 1) * Cst * X * ∑ p ∈ Finset.range (j + 1), B p) * (1 + My) ^ j := by gcongr
    _ = CR * ((j : ℝ) + 1) * (CT * 4 ^ (K + 1) * 3 ^ (K + 1)) * (1 + My) ^ j *
        (∑ p ∈ Finset.range (j + 1), B p) *
          ρ⁻¹ ^ (K + 1) * δ ^ (K + 1 - j) := by rw [hCst, hX]; ring

/-- Weighted bounds of powers: `f^p` has bound `(2^n Kw)^p δ^p` when `f` has bound `δ`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_2_aux_f2_bdd_pow {a b : ℝ} (hab : a < b)
    {Kw : ℝ} {W : ℕ → ℝ}
    (hW : Kit.Weight.SubMult Kw W) (hW0 : 1 ≤ W 0) (n : ℕ) {f : ℝ → ℝ} {δ : ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hF : Kit.Weight.Bdd δ W n f (Icc a b)) :
    ∀ p : ℕ, Kit.Weight.Bdd ((2 ^ n * Kw) ^ p * δ ^ p) W n (fun x ↦ f x ^ p) (Icc a b) := by
  intro p
  induction p with
  | zero =>
    simpa using fan_step_slow_ring_s_unq_4_aux_one_rows hW hW0 n (Icc a b)
  | succ p ih =>
    have hfp : ContDiffOn ℝ n (fun x ↦ f x ^ p) (Icc a b) := hf.pow p
    have h := Kit.Weight.Bdd.mul hab hW hfp hf ih hF
    have heq : (fun x ↦ f x ^ p * f x) = fun x ↦ f x ^ (p + 1) := by funext x; rw [pow_succ]
    rw [heq] at h
    refine h.mono le_rfl (le_of_eq ?_) hW
    ring

/-- The Taylor terms of `F s` at `y s` of orders `r + 1` to `K` obey a weighted time bound. -/
private theorem taylorTrunc_sub_weightBdd_ring {a b : ℝ} (hab : a < b) {Kw : ℝ} {W : ℕ → ℝ}
    (hW : Kit.Weight.SubMult Kw W) (hW0 : 1 ≤ W 0)
    (K j r : ℕ) (hr : r ≤ K) (F : ℝ → R2 → ℝ) (y : ℝ → R2) (A : ℕ → ℝ) (δ : ℝ)
    (hjetS : ∀ p q : ℕ, r + 1 ≤ p + q → p + q ≤ K →
      ContDiffOn ℝ j (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b))
    (hjet : ∀ p q : ℕ, r + 1 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (A (p + q)) W j (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b))
    (hyS : ∀ c : Fin 2, ContDiffOn ℝ j (fun s ↦ y s c) (Icc a b))
    (hy : ∀ c : Fin 2, Kit.Weight.Bdd δ W j (fun s ↦ y s c) (Icc a b)) :
    Kit.Weight.Bdd ((K + 1) * ∑ m ∈ Finset.Icc (r + 1) K, (2 ^ j * Kw) ^ (m + 2) * A m * δ ^ m) W j
      (fun s ↦ Analysis.taylorTrunc K (F s) (y s) - Analysis.taylorTrunc r (F s) (y s))
        (Icc a b) := by
  classical
  have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab.le
  have hKw := hW.K_pos
  have hδ0 : 0 ≤ δ := (hy 0).nonneg hW hne
  have hA0 : ∀ i, r + 1 ≤ i → i ≤ K → 0 ≤ A i := fun i hi1 hiK ↦
    (hjet i 0 (by omega) (by omega)).nonneg hW hne
  set L : ℝ := 2 ^ j * Kw with hL
  set term : ℕ → ℕ → ℝ → ℝ := fun i jj s ↦
    (y s 0) ^ jj * (y s 1) ^ (i - jj) / ((Nat.factorial jj : ℝ) * (Nat.factorial (i - jj) : ℝ)) *
      Analysis.mixedPartial jj (i - jj) (F s) 0 with hterm
  have hform : ∀ s, Analysis.taylorTrunc K (F s) (y s) - Analysis.taylorTrunc r (F s) (y s) =
      ∑ i ∈ Finset.Ico (r + 1) (K + 1), ∑ jj ∈ Finset.range (i + 1), term i jj s := by
    intro s
    unfold Analysis.taylorTrunc
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ r + 1) (by omega : r + 1 ≤ K + 1)]
    simp only [hterm]; ring
  have hterm_smooth : ∀ i jj, r + 1 ≤ i → i ≤ K → jj ≤ i →
      ContDiffOn ℝ j (term i jj) (Icc a b) := by
    intro i jj hi1 hiK hjj
    have h1 : ContDiffOn ℝ j (fun s ↦ (y s 0) ^ jj * (y s 1) ^ (i - jj)) (Icc a b) :=
      ((hyS 0).pow jj).mul ((hyS 1).pow (i - jj))
    have h2 := hjetS jj (i - jj) (by omega) (by omega)
    exact (h1.div_const _).mul h2
  have hterm_bdd : ∀ i jj, r + 1 ≤ i → i ≤ K → jj ≤ i →
      Kit.Weight.Bdd (L ^ (i + 2) * A i * δ ^ i) W j (term i jj) (Icc a b) := by
    intro i jj hi1 hiK hjj
    have hp0 := time_rates_site_grad_disp_ring_s_asm_2_aux_f2_bdd_pow hab hW hW0 j (hyS 0) (hy 0) jj
    have hp1 := time_rates_site_grad_disp_ring_s_asm_2_aux_f2_bdd_pow hab hW hW0 j (hyS 1)
        (hy 1) (i - jj)
    have hprod := Kit.Weight.Bdd.mul hab hW ((hyS 0).pow jj) ((hyS 1).pow (i - jj)) hp0 hp1
    set c : ℝ := 1 / ((Nat.factorial jj : ℝ) * (Nat.factorial (i - jj) : ℝ)) with hc
    have hc1 : |c| ≤ 1 := by
      rw [hc, abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) ≤ (Nat.factorial jj : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (1 : ℝ) ≤ (Nat.factorial (i - jj) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hcm := Kit.Weight.Bdd.const_mul hab c (((hyS 0).pow jj).mul ((hyS 1).pow (i - jj))) hprod
    have hjetb := hjet jj (i - jj) (by omega) (by omega)
    have hA : A (jj + (i - jj)) = A i := by rw [show jj + (i - jj) = i by omega]
    rw [hA] at hjetb
    have hfin :=
      Kit.Weight.Bdd.mul hab hW ((((hyS 0).pow jj).mul ((hyS 1).pow (i - jj))).const_smul c |>.congr
          (fun x _ ↦ by simp [smul_eq_mul]))
      (hjetS jj (i - jj) (by omega) (by omega)) hcm hjetb
    have heq :
        (fun x ↦ c * ((y x 0) ^ jj * (y x 1) ^ (i - jj)) *
          Analysis.mixedPartial jj (i - jj) (F x) 0) =
        term i jj := by
      grind
    rw [heq] at hfin
    refine hfin.mono le_rfl ?_ hW
    have hLp : L ^ jj * L ^ (i - jj) = L ^ i := by rw [← pow_add, show jj + (i - jj) = i by omega]
    have hδq : δ ^ jj * δ ^ (i - jj) = δ ^ i := by rw [← pow_add, show jj + (i - jj) = i by omega]
    have hX : 0 ≤ (2 ^ j * Kw) * ((2 ^ j * Kw) ^ jj * δ ^ jj) *
        ((2 ^ j * Kw) ^ (i - jj) * δ ^ (i - jj)) := by positivity
    calc 2 ^ j * Kw *
          (|c| * (2 ^ j * Kw * ((2 ^ j * Kw) ^ jj * δ ^ jj) *
            ((2 ^ j * Kw) ^ (i - jj) * δ ^ (i - jj)))) * A i
        ≤ 2 ^ j * Kw *
          (1 * (2 ^ j * Kw * ((2 ^ j * Kw) ^ jj * δ ^ jj) *
            ((2 ^ j * Kw) ^ (i - jj) * δ ^ (i - jj)))) * A i := by
          apply mul_le_mul_of_nonneg_right _ (hA0 i hi1 hiK)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hX) (by positivity)
      _ = L ^ 2 * (L ^ jj * L ^ (i - jj)) * (δ ^ jj * δ ^ (i - jj)) * A i := by rw [hL]; ring
      _ = L ^ (i + 2) * A i * δ ^ i := by rw [hLp, hδq]; ring
  have hinner : ∀ i ∈ Finset.Ico (r + 1) (K + 1),
      Kit.Weight.Bdd ((K + 1) * (L ^ (i + 2) * A i * δ ^ i)) W j (fun s ↦
        ∑ jj ∈ Finset.range (i + 1), term i jj s) (Icc a b) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have h := timeReg_layer_ampRows_ring_s_for_2_aux_bdd_sum hab j (Finset.range (i + 1))
        (fun jj ↦ term i jj)
      (fun _ ↦ L ^ (i + 2) * A i * δ ^ i)
      (fun jj hjj ↦ hterm_smooth i jj hi'.1 (by omega) (by have := Finset.mem_range.mp hjj; omega))
      (fun jj hjj ↦ hterm_bdd i jj hi'.1 (by omega) (by have := Finset.mem_range.mp hjj; omega))
    refine h.mono le_rfl ?_ hW
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : 0 ≤ L ^ (i + 2) * A i * δ ^ i := by
      have := hA0 i hi'.1 (by omega); positivity
    have hiK : ((i + 1 : ℕ) : ℝ) ≤ (K + 1 : ℝ) := by
      have := hi'.2; exact_mod_cast (by omega : i + 1 ≤ K + 1)
    exact mul_le_mul_of_nonneg_right hiK h0
  have houter := timeReg_layer_ampRows_ring_s_for_2_aux_bdd_sum hab j (Finset.Ico (r + 1) (K + 1))
    (fun i s ↦ ∑ jj ∈ Finset.range (i + 1), term i jj s) (fun i ↦
      (K + 1) * (L ^ (i + 2) * A i * δ ^ i))
    (fun i hi ↦ ContDiffOn.sum fun jj hjj ↦
      hterm_smooth i jj (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
      (by have := Finset.mem_range.mp hjj; omega))
    hinner
  have heqf : (fun s ↦ ∑ i ∈ Finset.Ico (r + 1) (K + 1), ∑ jj ∈ Finset.range (i + 1), term i jj s) =
      fun s ↦ Analysis.taylorTrunc K (F s) (y s) - Analysis.taylorTrunc r (F s) (y s) := by
        funext s; rw [hform s]
  rw [heqf] at houter
  refine houter.mono le_rfl (le_of_eq ?_) hW
  have hIco : Finset.Ico (r + 1) (K + 1) = Finset.Icc (r + 1) K := by rfl
  rw [← Finset.mul_sum, hIco]

/-- Time derivatives of `F s (y s)` minus its Taylor polynomial of order `r`, bounded by the Taylor
terms up to order `K` plus the remainder. -/
theorem iteratedDerivWithin_sub_taylorTrunc_le_ring (K j r : ℕ) (hKj : j ≤ K) (hr : r ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → 1 ≤ W 0 →
    ∀ (ρ : ℝ), 0 < ρ → 4 * ρ ≤ 1 →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → ∀ (δ : ℝ), 0 < δ → δ ≤ ρ →
    (∀ s ∈ Icc a b, ‖y s‖ ≤ δ) → ∀ (My : ℝ), 1 ≤ My →
    (∀ l, 1 ≤ l → l ≤ j → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ (δ₁ : ℝ), δ ≤ δ₁ → (∀ c : Fin 2, Kit.Weight.Bdd δ₁ W j (fun s ↦ y s c) (Icc a b)) →
    ∀ (A : ℕ → ℝ), (∀ m, 0 ≤ A m) →
    (∀ p q : ℕ, r + 1 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (A (p + q)) W j (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b)) →
    ∀ (B : ℕ → ℝ), (∀ p, 0 ≤ B p) →
    (∀ p ≤ j, ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (B p)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ F s (y s) - Analysis.taylorTrunc r (F s) (y s)) (Icc a b) t| ≤
        ((K + 1) * ∑ m ∈ Finset.Icc (r + 1) K, (2 ^ j * Kw) ^ (m + 2) * A m * δ₁ ^ m) * W i +
        C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * (ρ⁻¹) ^ (K + 1) * δ₁ ^
          (K + 1 - j) := by
  obtain ⟨C, hC0, hE2⟩ := time_rates_site_grad_disp_ring_s_asm_2_aux_remRows K j hKj
  refine ⟨C, hC0, ?_⟩
  intro a b hab F hF Kw W hW _ hW0 ρ hρ hρ1 y hy δ hδ hδρ hy0 My hMy1 hy1 δ₁ hδδ₁ hyB A _ hjet
      B hB0 hB i hi t ht
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hjetS : ∀ p q : ℕ, r + 1 ≤ p + q → p + q ≤ K →
      ContDiffOn ℝ j (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b) := by
    intro p q _ _
    have h :=
      (Kit.iterPartial_slice_contDiffOn F a b hF (List.replicate p 0 ++ List.replicate q 1)).1
    exact (h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)).of_le
        (by exact_mod_cast le_top)
  have hyS : ∀ c : Fin 2, ContDiffOn ℝ j (fun s ↦ y s c) (Icc a b) := fun c ↦
    ((contDiff_euclidean.1 contDiff_id c).comp_contDiffOn hy).of_le (by exact_mod_cast le_top)
  have hE1 := taylorTrunc_sub_weightBdd_ring hab hW hW0 K j r hr F y A δ₁ hjetS hjet hyS hyB
  have hR := hE2 hab F hF ρ hρ hρ1 y hy δ hδ hδρ hy0 My hMy1 hy1 B hB0 hB i hi t ht
  have hTK : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc K (F z.1) z.2)
      (Icc a b ×ˢ univ) :=
    Layer.pjw_s_pot_6_aux2_taylor_local isOpen_univ (mem_univ _) hF K
  have hT1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc r (F z.1) z.2)
      (Icc a b ×ˢ univ) :=
    Layer.pjw_s_pot_6_aux2_taylor_local isOpen_univ (mem_univ _) hF r
  have hg : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, y s) : ℝ × R2)) (Icc a b) := contDiffOn_id.prodMk hy
  have hgm : Set.MapsTo (fun s : ℝ ↦ ((s, y s) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s hs ↦ Set.mk_mem_prod hs (Set.mem_univ _)
  have hcompF : ContDiffOn ℝ ∞ (fun s ↦ F s (y s)) (Icc a b) := hF.comp hg hgm
  have hcompT : ContDiffOn ℝ ∞ (fun s ↦ Analysis.taylorTrunc K (F s) (y s)) (Icc a b) := by
    have h := hTK.comp hg hgm
    refine h.congr fun s _ ↦ ?_
    simp only [Function.comp_apply]
  have hcomp1 : ContDiffOn ℝ ∞ (fun s ↦ Analysis.taylorTrunc r (F s) (y s)) (Icc a b) := by
    have h := hT1.comp hg hgm
    refine h.congr fun s _ ↦ ?_
    simp only [Function.comp_apply]
  have h1 : ContDiffWithinAt ℝ i (fun s ↦
      Analysis.taylorTrunc K (F s) (y s) - Analysis.taylorTrunc r (F s) (y s)) (Icc a b) t :=
    ((hcompT.sub hcomp1).contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffWithinAt ℝ i (fun s ↦
      F s (y s) - Analysis.taylorTrunc K (F s) (y s)) (Icc a b) t :=
    ((hcompF.sub hcompT).contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
  have hsplit : (fun s ↦ F s (y s) - Analysis.taylorTrunc r (F s) (y s)) =
      (fun s ↦ Analysis.taylorTrunc K (F s) (y s) - Analysis.taylorTrunc r (F s) (y s)) +
        (fun s ↦ F s (y s) - Analysis.taylorTrunc K (F s) (y s)) := by
    funext s; simp only [Pi.add_apply]; ring
  rw [hsplit, iteratedDerivWithin_add ht hU h1 h2]
  have hP := hE1 i hi t ht
  have hR' : C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * ρ⁻¹ ^ (K + 1) *
      δ ^ (K + 1 - j) ≤
      C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * ρ⁻¹ ^ (K + 1) * δ₁ ^ (K + 1 - j) := by
    have hB' : 0 ≤ ∑ p ∈ Finset.range (j + 1), B p := Finset.sum_nonneg fun p _ ↦ hB0 p
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδδ₁ _) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add hP (hR.trans hR'))

/-- Rows of `F(s, y(s)) - F(s, 0)` along a small path. -/
theorem time_rates_site_grad_disp_ring_s_asm_2_aux_siteRead (K j : ℕ) (hKj : j ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → 1 ≤ W 0 →
    ∀ (ρ : ℝ), 0 < ρ → 4 * ρ ≤ 1 →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → ∀ (δ : ℝ), 0 < δ → δ ≤ ρ →
    (∀ s ∈ Icc a b, ‖y s‖ ≤ δ) → ∀ (My : ℝ), 1 ≤ My →
    (∀ l, 1 ≤ l → l ≤ j → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ (δ₁ : ℝ), δ ≤ δ₁ → (∀ c : Fin 2, Kit.Weight.Bdd δ₁ W j (fun s ↦ y s c) (Icc a b)) →
    ∀ (A : ℕ → ℝ), (∀ m, 0 ≤ A m) →
    (∀ p q : ℕ, 1 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (A (p + q)) W j (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b)) →
    ∀ (B : ℕ → ℝ), (∀ p, 0 ≤ B p) →
    (∀ p ≤ j, ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (B p)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ F s (y s) - F s 0) (Icc a b) t| ≤
        ((K + 1) * ∑ m ∈ Finset.Icc 1 K, (2 ^ j * Kw) ^ (m + 2) * A m * δ₁ ^ m) * W i +
        C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * (ρ⁻¹) ^ (K + 1) * δ₁ ^
          (K + 1 - j) := by
  simpa only [zero_add,
      taylor_rem_ball_aux_taylor_zero] using iteratedDerivWithin_sub_taylorTrunc_le_ring K j
      0 hKj K.zero_le

/-- Entries of iterated derivatives of a matrix path are iterated derivatives of its entries. -/
private theorem time_rates_site_grad_disp_ring_s_asm_4_aux_iter_entry {a b : ℝ} (hab : a < b)
    {G : ℝ → (R2 →L[ℝ] R2)}
    (hG : ContDiffOn ℝ ∞ G (Icc a b)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (c c' : Fin 2) :
    (iteratedDerivWithin n G (Icc a b) t (e c)) c' =
      iteratedDerivWithin n (fun s ↦ (G s (e c)) c') (Icc a b) t := by
  set Lm : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c').comp (ContinuousLinearMap.apply ℝ R2 (e c))
  have hLm' : ∀ A : R2 →L[ℝ] R2, Lm A = (A (e c)) c' := fun A ↦ rfl
  have h := timeRows_Xt_aux_clm Lm (f := G) (n := n) ((hG t ht).of_le (by exact_mod_cast le_top))
    (uniqueDiffOn_Icc hab) ht
  simp only [hLm'] at h
  exact h.symm

/-- A `C^(k+1)` bound on `G` bounds its partials in `C^k`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_4_aux_cnormOn_pd {S : Set R2}
    {G : R2 → ℝ} {k : ℕ}
    {B : ℝ} (hB : 0 ≤ B)
    (h : Analysis.cnormOn S (k + 1) G ≤ ENNReal.ofReal B) (c : Fin 2) :
    Analysis.cnormOn S k (pd c G) ≤ ENNReal.ofReal B := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have hpd : pd c G = iteratedPartialDeriv [c] G := rfl
  rw [hpd, ← congrFun (Analysis.iterPartial_append w [c] G) x]
  exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB h (w ++ [c]) (by simp; omega) x hx

/-- A linear map of the plane as the sum of its entries times elementary maps. -/
private theorem time_rates_site_grad_disp_ring_s_asm_4_aux_clm_repr (A : R2 →L[ℝ] R2) :
    A = ∑ c : Fin 2, ∑ c' : Fin 2, ((A (e c)) c') •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).smulRight (e c') := by
  apply ContinuousLinearMap.ext; intro x
  have hx := eq_smul_e_add_smul_e x
  have hp : ∀ c : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) x = x c := fun c ↦ rfl
  simp only [Fin.sum_univ_two, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hp]
  have h0 := eq_smul_e_add_smul_e (A (e 0))
  have h1 := eq_smul_e_add_smul_e (A (e 1))
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h0, h1]
  simp only [smul_add, smul_smul]
  module

/-- A matrix path with smooth entries is smooth. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_clm_smooth {J : Set ℝ}
    {G : ℝ → (R2 →L[ℝ] R2)}
    (h : ∀ c c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ (G s (e c)) c') J) : ContDiffOn ℝ ∞ G J := by
  have hG : G = fun s ↦ ∑ c : Fin 2, ∑ c' : Fin 2, ((G s (e c)) c') •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).smulRight (e c') :=
    funext fun s ↦ time_rates_site_grad_disp_ring_s_asm_4_aux_clm_repr (G s)
  rw [hG]
  exact ContDiffOn.sum fun c _ ↦ ContDiffOn.sum fun c' _ ↦ (h c c').smul contDiffOn_const

/-- The norm of an iterated derivative of a matrix path is at most the sum over its entries. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_clm_rows {a b : ℝ} (hab : a < b)
    {G : ℝ → (R2 →L[ℝ] R2)}
    (hG : ContDiffOn ℝ ∞ G (Icc a b)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖iteratedDerivWithin n G (Icc a b) t‖ ≤
      ∑ c : Fin 2, ∑ c' : Fin 2, |iteratedDerivWithin n (fun s ↦ (G s (e c)) c') (Icc a b) t| := by
  refine (BoussinesqBlowup.Evolution.Tower.tower_layers_lip_aux_opNorm2 _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [time_rates_site_grad_disp_ring_s_asm_4_aux_iter_entry hab hG n ht c c']

/-- Arithmetic absorbing the displacement terms into `δ N^(1+γ)`. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_dispArith (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80)
    (γ : ℝ) (hγ : 0 < γ) (i : ℕ)
    (Ca Cb Cc Ce Cg ρ : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 1 ≤ Cc) (hCe : 0 ≤ Ce)
    (hCg : 0 ≤ Cg) (hρ : 0 < ρ) :
    ∃ Nthr Cd : ℝ, 0 ≤ Cd ∧ ∀ (N : ℝ), Nthr ≤ N → ∀ (i0 : ℕ), i0 ≤ i + 1 →
      ∀ (δ Cδ Kw Cθ L X Wi : ℝ), 0 ≤ δ → 0 ≤ Cδ →
      δ ≤ Cδ * N ^ (-(2 : ℝ) + 4 * β) * Real.log N ^ Cg →
      1 ≤ Kw → 1 ≤ Cθ → 1 ≤ L → 0 ≤ X → 0 ≤ Wi → L ^ i0 ≤ Cθ * Wi →
      ((((4 * i + 16 : ℕ) : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (4 * i + 16),
          (2 ^ i0 * Kw) ^ (m + 2) * (Ca * Real.log N ^ Ca * Cθ * X * (Cc * N) ^ m) * δ ^ m) * Wi +
        Ce * (Cb * Real.log N ^ Cb * L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)) *
          ρ⁻¹ ^ (4 * i + 16 + 1) * δ ^ (4 * i + 16 + 1 - i0) ≤
      Cd * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi := by
  set K : ℕ := 4 * i + 16 with hK
  obtain ⟨N1, hN1⟩ := Layer.polylog_absorb (Ca + 1) Ca γ hγ
  obtain ⟨N2, hN2⟩ := Layer.polylog_absorb 1 Cg (1 - 4 * β) (by linarith)
  obtain ⟨N3, hN3⟩ := Layer.polylog_absorb 1 (Cb + Cg * K) 9 (by norm_num)
  set C1 : ℝ := ((K : ℝ) + 1) * K * (2 : ℝ) ^ ((i + 1) * (K + 2)) * Cc ^ K with hC1
  set C2 : ℝ := Ce * Cb * ρ⁻¹ ^ (K + 1) with hC2
  refine ⟨max (max N1 N2) (max N3 (Real.exp 1)), C1 + C2, by positivity, ?_⟩
  intro N hN i0 hi0 δ Cδ Kw Cθ L X Wi hδ hCδ hδN hKw hCθ _ hX hWi hLW
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hN
  have hN3' : N3 ≤ N := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hN
  have hNe : Real.exp 1 ≤ N := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hN
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1le : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlg1 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlg0 : 0 ≤ Real.log N := by linarith
  set lg := Real.log N
  have hε1 : N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg ≤ 1 := by
    have h := hN2 N hN2'
    rw [one_mul] at h
    have : N ^ (-(1 : ℝ) + 4 * β) * N ^ (1 - 4 * β) = 1 := by cas
    calc N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg ≤ N ^ (-(1 : ℝ) + 4 * β) * N ^ (1 - 4 * β) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hNpos.le _)
      _ = 1 := this
  have hNδ : N * δ ≤ Cδ * (N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg) := by
    have h1 : N * (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) =
        Cδ * (N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg) := by
      have : N * N ^ (-(2 : ℝ) + 4 * β) = N ^ (-(1 : ℝ) + 4 * β) := by
        have h := Real.rpow_add hNpos 1 (-(2 : ℝ) + 4 * β)
        rw [Real.rpow_one] at h
        rw [← h]; congr 1; ring
      calc N * (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) =
            Cδ * (N * N ^ (-(2 : ℝ) + 4 * β)) * lg ^ Cg := by ring
        _ = _ := by rw [this]; ring
    calc N * δ ≤ N * (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) := mul_le_mul_of_nonneg_left hδN
          hNpos.le
      _ = _ := h1
  have hNδ' : N * δ ≤ 1 + Cδ := by
    calc N * δ ≤ Cδ * (N ^ (-(1 : ℝ) + 4 * β) * lg ^ Cg) := hNδ
      _ ≤ Cδ * 1 := mul_le_mul_of_nonneg_left hε1 hCδ
      _ ≤ 1 + Cδ := by linarith
  have hCδ1 : 1 ≤ 1 + Cδ := by linarith
  have hpow_m : ∀ m : ℕ, 1 ≤ m → m ≤ K → (Cc * N) ^ m * δ ^ m ≤
      Cc ^ K * (1 + Cδ) ^ K * (N * δ) := by
    intro m hm hmK
    have hCcK : Cc ^ m ≤ Cc ^ K := pow_le_pow_right₀ hCc hmK
    have h1 : (N * δ) ^ m ≤ (N * δ) * (1 + Cδ) ^ (m - 1) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNδ' m') (by positivity)
    have h2 : (1 + Cδ) ^ (m - 1) ≤ (1 + Cδ) ^ K := pow_le_pow_right₀ hCδ1 (by omega)
    calc (Cc * N) ^ m * δ ^ m = Cc ^ m * (N * δ) ^ m := by rw [mul_pow, mul_pow]; ring
      _ ≤ Cc ^ K * ((N * δ) * (1 + Cδ) ^ K) := by
          refine mul_le_mul hCcK (h1.trans ?_) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hKw2 : ∀ m : ℕ, m ≤ K → (2 ^ i0 * Kw) ^ (m + 2) ≤
      (2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) := by
    intro m hmK
    have h2i : (2 : ℝ) ^ i0 ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) hi0
    have h21 : (1 : ℝ) ≤ 2 ^ (i + 1) * Kw :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hKw
    calc (2 ^ i0 * Kw) ^ (m + 2) ≤ (2 ^ (i + 1) * Kw) ^ (m + 2) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2i (by linarith)) _
      _ ≤ (2 ^ (i + 1) * Kw) ^ (K + 2) := pow_le_pow_right₀ h21 (by omega)
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hsum : ∑ m ∈ Finset.Icc 1 K,
      (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ m) * δ ^ m ≤
      (K : ℝ) * ((2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
        (Cc ^ K * (1 + Cδ) ^ K * (N * δ))) := by
    have hterm : ∀ m ∈ Finset.Icc 1 K,
        (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ m) * δ ^ m ≤
        (2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
          (Cc ^ K * (1 + Cδ) ^ K * (N * δ)) := by
      intro m hm
      obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
      have hA0 : 0 ≤ Ca * lg ^ Ca * Cθ * X := by positivity
      calc (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ m) * δ ^ m
          = (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X) * ((Cc * N) ^ m * δ ^ m) := by ring
        _ ≤ (2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
            (Cc ^ K * (1 + Cδ) ^ K * (N * δ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hKw2 m hmK) hA0) (hpow_m m hm1 hmK)
                (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hlgβ : Ca * lg ^ Ca ≤ N ^ γ := by
    have h := hN1 N hN1'
    have : Ca * lg ^ Ca ≤ (Ca + 1) * lg ^ Ca :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact this.trans h
  have hmain : (((K : ℝ)) + 1) * (∑ m ∈ Finset.Icc 1 K,
      (2 ^ i0 * Kw) ^ (m + 2) * (Ca * lg ^ Ca * Cθ * X * (Cc * N) ^ m) * δ ^ m) * Wi
      ≤ C1 * (1 + Cδ) ^ (K + 1) * Cθ * Kw ^ (K + 2) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi := by
    refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) hWi).trans ?_
    have hNβ : N * N ^ γ = N ^ ((1 : ℝ) + γ) := by
      have h := Real.rpow_add hNpos 1 γ
      rw [Real.rpow_one] at h
      exact h.symm
    have hCδK : (1 + Cδ) ^ K ≤ (1 + Cδ) ^ (K + 1) := pow_le_pow_right₀ hCδ1 (by omega)
    have e1 : ((K : ℝ) + 1) *
        ((K : ℝ) * ((2 : ℝ) ^ ((i + 1) * (K + 2)) * Kw ^ (K + 2) * (Ca * lg ^ Ca * Cθ * X) *
        (Cc ^ K * (1 + Cδ) ^ K * (N * δ)))) * Wi =
        C1 * (1 + Cδ) ^ K * Cθ * Kw ^ (K + 2) * (δ * (N * (Ca * lg ^ Ca))) * X * Wi := by ring
    rw [e1]
    have h2 : δ * (N * (Ca * lg ^ Ca)) ≤ δ * N ^ ((1 : ℝ) + γ) := by
      rw [← hNβ]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlgβ hNpos.le) hδ
    calc C1 * (1 + Cδ) ^ K * Cθ * Kw ^ (K + 2) * (δ * (N * (Ca * lg ^ Ca))) * X * Wi
        ≤ C1 * (1 + Cδ) ^ K * Cθ * Kw ^ (K + 2) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi := by
          gcongr
      _ ≤ C1 * (1 + Cδ) ^ (K + 1) * Cθ * Kw ^ (K + 2) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi := by
          gcongr
  have hrem : Ce * (Cb * lg ^ Cb * L ^ i0 * X * N ^ (((i0 + K + 2 : ℕ)) : ℝ)) * ρ⁻¹ ^ (K + 1) *
      δ ^ (K + 1 - i0) ≤
      C2 * (1 + Cδ) ^ (K + 1) * Cθ * Kw ^ (K + 2) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi := by
    have hKi : K + 1 - i0 = (K - i0) + 1 := by omega
    rw [hKi, pow_succ]
    have hδK : δ ^ (K - i0) ≤
        (1 + Cδ) ^ K * lg ^ (Cg * K) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) := by
      have h1 : δ ^ (K - i0) ≤ (Cδ * N ^ (-(2 : ℝ) + 4 * β) * lg ^ Cg) ^ (K - i0) :=
        pow_le_pow_left₀ hδ hδN _
      refine h1.trans ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (N ^ (-(2 : ℝ) + 4 * β)), ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast (lg ^ Cg), ← Real.rpow_mul hlg0]
      have hA : Cδ ^ (K - i0) ≤ (1 + Cδ) ^ K :=
        (pow_le_pow_left₀ hCδ (by linarith) _).trans (pow_le_pow_right₀ hCδ1 (by omega))
      have hB : lg ^ (Cg * ((K - i0 : ℕ) : ℝ)) ≤ lg ^ (Cg * K) := by
        refine Real.rpow_le_rpow_of_exponent_le hlg1 (mul_le_mul_of_nonneg_left ?_ hCg)
        exact_mod_cast Nat.sub_le K i0
      calc Cδ ^ (K - i0) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) * lg ^
            (Cg * ((K - i0 : ℕ) : ℝ))
          ≤ (1 + Cδ) ^ K * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) * lg ^ (Cg * K) := by
            gcongr
        _ = _ := by ring
    have hexp : N ^ (((i0 + K + 2 : ℕ)) : ℝ) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)) ≤
        N ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      refine Real.rpow_le_rpow_of_exponent_le hN1le ?_
      have hKi0 : ((K - i0 : ℕ) : ℝ) = (K : ℝ) - i0 := by
        rw [Nat.cast_sub (by omega)]
      have hKr : (K : ℝ) = 4 * i + 16 := by rw [hK]; push_cast; ring
      have hi0r : (i0 : ℝ) ≤ i + 1 := by exact_mod_cast hi0
      have hKi0nn : (0 : ℝ) ≤ (K : ℝ) - i0 := by rw [hKr]; linarith
      have hb : (-(2 : ℝ) + 4 * β) * ((K : ℝ) - i0) ≤ (-(2 : ℝ) + 1 / 20) * ((K : ℝ) - i0) :=
        mul_le_mul_of_nonneg_right (by linarith) hKi0nn
      push_cast
      rw [hKi0]
      rw [hKr] at hb ⊢
      linarith
    have hlg9 : lg ^ (Cb + Cg * K) ≤ N ^ (9 : ℝ) := by have h := hN3 N hN3'; rwa [one_mul] at h
    calc Ce * (Cb * lg ^ Cb * L ^ i0 * X * N ^ (((i0 + K + 2 : ℕ)) : ℝ)) * ρ⁻¹ ^ (K + 1) *
          (δ ^ (K - i0) * δ)
        = (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (L ^ i0) *
          (lg ^ Cb * (N ^ (((i0 + K + 2 : ℕ)) : ℝ) * δ ^ (K - i0))) * δ := by ring
      _ ≤ (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (Cθ * Wi) *
            (lg ^ Cb * (N ^ (((i0 + K + 2 : ℕ)) : ℝ) *
              ((1 + Cδ) ^ K * lg ^ (Cg * K) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ))))) *
              δ := by
          gcongr
      _ = (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (Cθ * Wi) * ((1 + Cδ) ^ K * (lg ^ Cb * lg ^ (Cg * K)) *
            (N ^ (((i0 + K + 2 : ℕ)) : ℝ) * N ^ ((-(2 : ℝ) + 4 * β) * ((K - i0 : ℕ) : ℝ)))) *
              δ := by ring
      _ ≤ (Ce * Cb * ρ⁻¹ ^ (K + 1) * X) * (Cθ * Wi) *
          ((1 + Cδ) ^ K * N ^ (9 : ℝ) * N ^ (-(8 : ℝ))) * δ := by
          rw [← Real.rpow_add (by linarith : 0 < lg)]
          gcongr
      _ = C2 * (1 + Cδ) ^ K * Cθ * 1 * (δ * (N ^ (9 : ℝ) * N ^ (-(8 : ℝ)))) * X * Wi := by
        rw [hC2]; ring
      _ ≤ C2 * (1 + Cδ) ^ (K + 1) * Cθ * Kw ^ (K + 2) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi := by
          have hN9 : N ^ (9 : ℝ) * N ^ (-(8 : ℝ)) ≤ N ^ ((1 : ℝ) + γ) := by
            rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1le (by linarith)
          have hKw1 : (1 : ℝ) ≤ Kw ^ (K + 2) := one_le_pow₀ hKw
          have hCδK : (1 + Cδ) ^ K ≤ (1 + Cδ) ^ (K + 1) := pow_le_pow_right₀ hCδ1 (by omega)
          gcongr
  have hK2 : K + 2 = 4 * i + 18 := by omega
  have hK1 : K + 1 = 4 * i + 17 := by omega
  rw [hK2, hK1] at hmain hrem
  calc _ ≤ C1 * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) *
        (δ * N ^ ((1 : ℝ) + γ)) * X * Wi +
        C2 * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) * (δ * N ^ ((1 : ℝ) + γ)) * X * Wi :=
          add_le_add hmain hrem
    _ = (C1 + C2) * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) * (δ * N ^ ((1 : ℝ) + γ)) *
        X * Wi := by ring

/-- Rows of the displacement difference of a partial `∂_c u(s, y(s)) - ∂_c u(s, 0)`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_4_aux_entryDisp (K j0 : ℕ) (hj : j0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (U : Set R2), IsOpen U → ∀ (ρ : ℝ), 0 < ρ → 4 * ρ ≤ 1 →
    Metric.closedBall (0 : R2) (9 * ρ) ⊆ U →
    ∀ (u : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2) (Icc a b ×ˢ U) → ∀ (c : Fin 2),
    ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → 1 ≤ W 0 →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → ∀ (δ : ℝ), 0 < δ → δ ≤ ρ →
    (∀ s ∈ Icc a b, ‖y s‖ ≤ δ) → ∀ (My : ℝ), 1 ≤ My →
    (∀ l, 1 ≤ l → l ≤ j0 → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ (δ₁ : ℝ), δ ≤ δ₁ →
    (∀ c₁ : Fin 2, Kit.Weight.Bdd δ₁ W j0 (fun s ↦ y s c₁) (Icc a b)) →
    ∀ (A : ℕ → ℝ), (∀ m, 0 ≤ A m) →
    (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ K →
      Kit.Weight.Bdd (A w.length) W j0 (fun s ↦
        iteratedPartialDeriv (w ++ [c]) (u s) 0) (Icc a b)) →
    ∀ (Bc : ℕ → ℝ), (∀ p, 0 ≤ Bc p) →
    (∀ p ≤ j0, ∀ k ≤ K + 2, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ u s x) (Icc a b) t) ≤
        ENNReal.ofReal (Bc p)) →
    (ContDiffOn ℝ ∞ (fun s ↦ pd c (u s) (y s)) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun s ↦ pd c (u s) 0) (Icc a b)) ∧
    ∀ i0 ≤ j0, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i0 (fun s ↦ pd c (u s) (y s) - pd c (u s) 0) (Icc a b) t| ≤
        ((K + 1) * ∑ m ∈ Finset.Icc 1 K, (2 ^ j0 * Kw) ^ (m + 2) * A m * δ₁ ^ m) * W i0 +
        C * (1 + My) ^ j0 * (∑ p ∈ Finset.range (j0 + 1), Bc p) * (ρ⁻¹) ^ (K + 1) * δ₁ ^
          (K + 1 - j0) := by
  obtain ⟨C, hC0, hE⟩ := time_rates_site_grad_disp_ring_s_asm_2_aux_siteRead K j0 hj
  refine ⟨C, hC0, ?_⟩
  intro a b hab U hU ρ hρ hρ1 hballU u hu c Kw W hW hKw hW0 y hy δ hδ hδρ hy0 My hMy hy1 δ₁ hδ₁ hyB
      A hA0 hjet Bc hB0 hB
  obtain ⟨Ut, hUt, hUeq, hUjet, hUrows⟩ :=
    timeReg_layer_ampRows_ring_s_asm_2_aux_globalise U hU ρ hρ hballU u hu
  set F : ℝ → R2 → ℝ := fun s x ↦ pd c (Ut s) x
  have hFs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) :=
    (Kit.iterPartial_slice_contDiffOn Ut a b hUt [c]).1
  have hballsub : ∀ s ∈ Icc a b, y s ∈ Metric.ball (0 : R2) (17 * ρ / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hy0 s hs]
  have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) (17 * ρ / 2) := Metric.mem_ball_self (by linarith)
  have hloc : ∀ s, ∀ z ∈ Metric.ball (0 : R2) (17 * ρ / 2), pd c (Ut s) z = pd c (u s) z := by
    intro s z hz
    have hev : Ut s =ᶠ[nhds z] u s :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun x hx ↦ hUeq s x hx
    exact (Filter.EventuallyEq.iteratedPartialDeriv hev [c]).self_of_nhds
  have hFy : ∀ s ∈ Icc a b, F s (y s) = pd c (u s) (y s) := fun s hs ↦ hloc s _ (hballsub s hs)
  have hF0 : ∀ s, F s 0 = pd c (u s) 0 := fun s ↦ hloc s 0 h0ball
  have hFjet : ∀ p q : ℕ, 1 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (A (p + q)) W j0 (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b) := by
    intro p q hpq1 hpqK
    have hw := hjet (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)) (by simp; omega)
        (by simp; omega)
    have hlen : (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)).length =
        p + q := by simp
    rw [hlen] at hw
    intro m hm s hs
    have heq : (fun s ↦ Analysis.mixedPartial p q (F s) 0) =
        fun s ↦ iteratedPartialDeriv (List.replicate p (0 : Fin 2) ++
          List.replicate q (1 : Fin 2) ++ [c]) (Ut s) 0 := by
      funext s
      change iteratedPartialDeriv _ (pd c (Ut s)) 0 = _
      have : pd c (Ut s) = iteratedPartialDeriv [c] (Ut s) := rfl
      rw [this, ← congrFun (Analysis.iterPartial_append _ [c] (Ut s)) 0]
    have heq2 : ∀ s ∈ Icc a b,
        iteratedPartialDeriv (List.replicate p (0 : Fin 2) ++
          List.replicate q (1 : Fin 2) ++ [c]) (Ut s) 0 =
        iteratedPartialDeriv (List.replicate p (0 : Fin 2) ++
          List.replicate q (1 : Fin 2) ++ [c]) (u s) 0 :=
      fun s hs ↦ hUjet s hs _
    rw [heq, iteratedDerivWithin_congr (fun s hs ↦ heq2 s hs) hs]
    exact hw m hm s hs
  have hFrows : ∀ p ≤ j0, ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (Bc p) := by
    intro p hp k hk t ht
    have hrow := hUrows p (k + 1) t (Bc p) (hB0 p) ht (hB p hp (k + 1) (by omega) t ht)
    have hcomm : (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) =
        pd c (fun x ↦ iteratedDerivWithin p (fun s ↦ Ut s x) (Icc a b) t) := by
      funext x
      have h := Layer.KN_movingNode_jets_rows_aux_commW hab Ut hUt [c] p t ht x
      exact h.symm
    rw [hcomm]
    exact time_rates_site_grad_disp_ring_s_asm_4_aux_cnormOn_pd (hB0 p) hrow c
  have hmain := hE hab F hFs hW hKw hW0 ρ hρ hρ1 y hy δ hδ hδρ hy0 My hMy hy1 δ₁ hδ₁ hyB A hA0
      hFjet Bc hB0 hFrows
  have hg : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, y s) : ℝ × R2)) (Icc a b) := contDiffOn_id.prodMk hy
  have hg0 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a b) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hcy : ContDiffOn ℝ ∞ (fun s ↦ F s (y s)) (Icc a b) := hFs.comp hg fun s hs ↦
      Set.mk_mem_prod hs (Set.mem_univ _)
  have hc0 : ContDiffOn ℝ ∞ (fun s ↦ F s 0) (Icc a b) := hFs.comp hg0 fun s hs ↦
      Set.mk_mem_prod hs (Set.mem_univ _)
  refine ⟨⟨hcy.congr fun s hs ↦ (hFy s hs).symm, hc0.congr fun s _ ↦ (hF0 s).symm⟩, ?_⟩
  intro i0 hi0 t ht
  have hEq : EqOn (fun s ↦ pd c (u s) (y s) - pd c (u s) 0) (fun s ↦ F s (y s) - F s 0) (Icc a b) :=
    fun s hs ↦ by simp only [hFy s hs, hF0 s]
  rw [iteratedDerivWithin_congr hEq ht]
  exact hmain i0 hi0 t ht

/-- Order budget: `4i + 3 (4 (⌊1/(8β)⌋ - 10) + 17) + 21 ≤ 2 ⌈1/β²⌉ + 3`. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_budget {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80) {i : ℕ}
    (hi : i ≤ Nat.floor (1 / (8 * β)) - 10) :
    4 * i + 3 * (4 * (Nat.floor (1 / (8 * β)) - 10) + 17) + 21 ≤ 2 * Nat.ceil (1 / β ^ 2) + 3 := by
  set m := Nat.floor (1 / (8 * β)) - 10 with hm
  have hmr : (m : ℝ) ≤ 1 / (8 * β) := by
    have h1 : ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
    have h2 : (m : ℝ) ≤ ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) := by
      rw [hm]; exact_mod_cast Nat.sub_le _ _
    linarith
  have hir : (i : ℝ) ≤ 1 / (8 * β) := le_trans (by exact_mod_cast hi) hmr
  have hc : 1 / β ^ 2 ≤ ((Nat.ceil (1 / β ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
  have hβinv : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have key : (16 : ℝ) * (1 / (8 * β)) + 72 ≤ 2 * (1 / β ^ 2) := by
    have h1 : 1 / β ^ 2 = (1 / β) * (1 / β) := by rw [one_div, one_div, ← mul_inv, sq]
    have h2 : 1 / (8 * β) = (1 / β) / 8 := by rw [div_div, mul_comm]
    rw [h1, h2]
    nlinarith
  have : ((4 * i + 3 * (4 * m + 17) + 21 : ℕ) : ℝ) ≤ ((2 * Nat.ceil (1 / β ^ 2) + 3 : ℕ) : ℝ) := by
    grind
  exact_mod_cast this

/-- Order budget: `(4 (⌊1/(8β)⌋ - 10) + 18) 2β ≤ 1 - 2β`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_4_aux_budget2 {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80) :
    ((((4 * (Nat.floor (1 / (8 * β)) - 10) + 17 : ℕ)) : ℝ) + 1) * (2 * β) ≤ 1 - 2 * β := by
  set m := Nat.floor (1 / (8 * β)) - 10 with hm
  by_cases h10 : 10 ≤ Nat.floor (1 / (8 * β))
  · have hm10 : (m : ℝ) + 10 ≤ 1 / (8 * β) := by
      have h1 : ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
      have h2 : ((m : ℕ) : ℝ) + 10 = ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) := by
        rw [hm]; exact_mod_cast Nat.sub_add_cancel h10
      linarith
    have h8 : ((m : ℝ) + 10) * (8 * β) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hm10 (by positivity : (0 : ℝ) ≤ 8 * β)
      rwa [div_mul_cancel₀ _ (by positivity : (8 : ℝ) * β ≠ 0)] at this
    push_cast
    nlinarith
  · have hm0 : m = 0 := by rw [hm]; omega
    rw [hm0]; push_cast; nlinarith

/-- `(L + (b + C lg L) σ)^m ≤ (1 + C lg G)^m (L + b σ)^m` for `σ ≤ G`. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_ratePoly {L bbar σ G Cbm lg : ℝ} (hL : 0 ≤ L)
    (hb : 0 ≤ bbar)
    (hσ : 0 ≤ σ) (hσG : σ ≤ G) (hCbm : 0 ≤ Cbm) (hlg : 0 ≤ lg) (m : ℕ) :
    (L + (bbar + Cbm * lg * L) * σ) ^ m ≤ (1 + Cbm * lg * G) ^ m * (L + bbar * σ) ^ m := by
  have hG : 0 ≤ G := by linarith
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have h1 : Cbm * lg * L * σ ≤ Cbm * lg * G * L := by
    have : 0 ≤ Cbm * lg * L := by positivity
    nlinarith
  have h2 : 0 ≤ Cbm * lg * G * (bbar * σ) := by positivity
  nlinarith

/-- Logarithmic power bookkeeping. -/
private theorem time_rates_site_grad_disp_ring_s_asm_4_aux_caPoly {Cu Cbm Cg lg : ℝ} {i m0 : ℕ}
    (hCu : 1 ≤ Cu) (hCbm : 1 ≤ Cbm)
    (hCg : 0 ≤ Cg) (hlg : 1 ≤ lg) (hi : i ≤ m0) :
    Cu * lg ^ Cu * (1 + Cbm * lg ^ Cbm * lg ^ Cg) ^ (i + 1) ≤
      (Cu * (1 + Cbm) ^ (m0 + 1) + Cu + (Cbm + Cg) * (m0 + 1)) *
        lg ^ (Cu * (1 + Cbm) ^ (m0 + 1) + Cu + (Cbm + Cg) * (m0 + 1)) := by
  set Ca : ℝ := Cu * (1 + Cbm) ^ (m0 + 1) + Cu + (Cbm + Cg) * (m0 + 1) with hCa
  have hlg0 : 0 ≤ lg := by linarith
  have hPfle : 1 + Cbm * lg ^ Cbm * lg ^ Cg ≤ (1 + Cbm) * lg ^ (Cbm + Cg) := by
    rw [Real.rpow_add (by linarith)]
    have h1 : 1 ≤ lg ^ Cbm * lg ^ Cg :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hlg (by linarith)) (Real.one_le_rpow hlg hCg)
    nlinarith
  have hPf1 : 0 ≤ 1 + Cbm * lg ^ Cbm * lg ^ Cg := by positivity
  have hPfpow : (1 + Cbm * lg ^ Cbm * lg ^ Cg) ^ (i + 1) ≤
      (1 + Cbm) ^ (m0 + 1) * lg ^ ((Cbm + Cg) * (m0 + 1)) := by
    have hb1 : 1 ≤ (1 + Cbm) * lg ^ (Cbm + Cg) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hlg (by linarith))
    calc (1 + Cbm * lg ^ Cbm * lg ^ Cg) ^ (i + 1) ≤
          ((1 + Cbm) * lg ^ (Cbm + Cg)) ^ (i + 1) := pow_le_pow_left₀ hPf1 hPfle _
      _ ≤ ((1 + Cbm) * lg ^ (Cbm + Cg)) ^ (m0 + 1) := pow_le_pow_right₀ hb1 (by omega)
      _ = (1 + Cbm) ^ (m0 + 1) * lg ^ ((Cbm + Cg) * (m0 + 1)) := by
          rw [mul_pow, ← Real.rpow_natCast (lg ^ (Cbm + Cg)), ← Real.rpow_mul hlg0]; push_cast; ring
  have hexp : lg ^ Cu * lg ^ ((Cbm + Cg) * (m0 + 1)) ≤ lg ^ Ca := by
    rw [← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hlg ?_
    rw [hCa]; have : 0 ≤ Cu * (1 + Cbm) ^ (m0 + 1) := by positivity
    linarith
  have hcoef : Cu * (1 + Cbm) ^ (m0 + 1) ≤ Ca := by nlinarith
  calc Cu * lg ^ Cu * (1 + Cbm * lg ^ Cbm * lg ^ Cg) ^ (i + 1)
      ≤ Cu * lg ^ Cu * ((1 + Cbm) ^ (m0 + 1) * lg ^ ((Cbm + Cg) * (m0 + 1))) :=
        mul_le_mul_of_nonneg_left hPfpow (by positivity)
    _ = (Cu * (1 + Cbm) ^ (m0 + 1)) * (lg ^ Cu * lg ^ ((Cbm + Cg) * (m0 + 1))) := by ring
    _ ≤ Ca * lg ^ Ca := mul_le_mul hcoef hexp (by positivity) (by rw [hCa]; positivity)

/-- Rows of the displacement differences of the entries of the layer velocity gradient. -/
theorem time_rates_site_grad_disp_ring_s_asm_4_aux_entryBound (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg)
    (hCg' : 0 ≤ Cg') :
    ∃ Cd1 : ℝ, 0 ≤ Cd1 ∧ ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (d : ℝ → R2) (δ Kw : ℝ) (W : ℕ → ℝ), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) → 0 ≤ δ → δ ≤ g.R₀ / 8 →
      δ ≤ min (1 / 8) (g.R₀ / 16) →
      (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) →
      ∀ (δ₁ : ℝ), 0 ≤ δ₁ → δ ≤ δ₁ →
      (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * W a) →
      Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ a, 0 ≤ W a) → 1 ≤ W 0 →
      ∀ (Cδ : ℝ), 0 ≤ Cδ → δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' →
      ∀ (M : ℝ), 1 ≤ M → (∀ a ≤ i + 1, δ₁ * W a ≤ M) →
      ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ Cθ * W a) →
      ∀ (c c' : Fin 2),
        (ContDiffOn ℝ ∞ (fun s ↦ pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (d s))
          (Icc t₁ B.τ) ∧
          ContDiffOn ℝ ∞ (fun s ↦ pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0)
            (Icc t₁ B.τ)) ∧
        ∀ i0 ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin i0 (fun s ↦
              pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (d s) -
              pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0) (Icc t₁ B.τ) t| ≤
            Cd1 * (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
              (δ₁ * p.N ^ ((1 : ℝ) + p.β / 2)) *
              (B.nu κ p.N * p.thetaPark) * W i0 := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, le_rfl, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kx : ℕ := 4 * m0β + 17 with hKx
  set ρ0 : ℝ := min (1 / 8) (g.R₀ / 16) with hρ0
  have hρ0pos : 0 < ρ0 := lt_min (by norm_num) (by have := g.R₀_pos; positivity)
  have hρ04 : 4 * ρ0 ≤ 1 := by
    have := min_le_left (1 / 8 : ℝ) (g.R₀ / 16); rw [← hρ0] at this; linarith
  obtain ⟨Cs, _, Ns, _⟩ := h β Cg hCg
  set CsS : ℝ := ∑ n ∈ Finset.range (m0β + 2), (Cs n + 1)
  obtain ⟨Nab, _⟩ := Layer.polylog_absorb CsS CsS (β / 8) (by positivity)
  obtain ⟨Cu, hCu1, Nu, hU⟩ :=
    time_rates_site_grad_disp_ring_s_pot_1_aux_Ucell g Kop hK Pr β Cg hCg χ₀ hχ Kx
  obtain ⟨Nv, Cv, hCv0, hV⟩ := Layer.time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Nj, hJ⟩ := Layer.layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨Cx1, Cb1, hCxb, hCbmono, Nk, hkin⟩ := Layer.timeRows_kin_ring g β Cg hCg
  obtain ⟨cA, _, NA, _⟩ := Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  choose Ce hCe0 hEnt using fun ij : ℕ × ℕ ↦
    time_rates_site_grad_disp_ring_s_asm_4_aux_entryDisp (4 * ij.1 + 16) (min ij.2 (4 * ij.1 + 16))
      (min_le_right _ _)
  set Cbm : ℝ := Cb1 m0β
  have hCbm1 : 1 ≤ Cbm := (hCxb m0β).2
  set Ca : ℝ := Cu * (1 + Cbm) ^ (m0β + 1) + Cu + (Cbm + Cg) * (m0β + 1) with hCa
  set CvM : ℝ := ∑ n ∈ Finset.range (5 * m0β + 40), Cv n
  have hCvM : ∀ n, n < 5 * m0β + 40 → Cv n ≤ CvM := fun n hn ↦
    Finset.single_le_sum (f := Cv) (fun k _ ↦ hCv0 k) (Finset.mem_range.2 hn)
  have hCvM0 : 0 ≤ CvM := Finset.sum_nonneg fun k _ ↦ hCv0 k
  set Cbk : ℝ := ((m0β : ℝ) + 2) * (CvM + 1) with hCbk
  have hCbk0 : 0 ≤ Cbk := by rw [hCbk]; positivity
  set CeM : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 2), Ce (i, j)
  have hCeM0 : ∀ i, 0 ≤ CeM i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hCe0 _
  have hCeM : ∀ i j, j ≤ i + 1 → Ce (i, j) ≤ CeM i := fun i j hj ↦
    Finset.single_le_sum (f := fun j ↦ Ce (i, j)) (fun k _ ↦ hCe0 _) (Finset.mem_range.2 (by omega))
  choose Nd Cd0 hCd0 hDA using fun i : ℕ ↦
      time_rates_site_grad_disp_ring_s_asm_4_aux_dispArith β hβ0 hβ1 (β / 2) (by linarith) i
    Ca Cbk Cu (CeM i) Cg' ρ0 (by positivity) (by positivity) hCu1 (hCeM0 i) hCg' hρ0pos
  set CdS : ℝ := ∑ i ∈ Finset.range (m0β + 1), Cd0 i
  have hCdS : ∀ i ≤ m0β, Cd0 i ≤ CdS := fun i hi ↦
    Finset.single_le_sum (f := Cd0) (fun k _ ↦ hCd0 k) (Finset.mem_range.2 (by omega))
  set NdS : ℝ := ∑ i ∈ Finset.range (m0β + 1), |Nd i|
  have hNdS : ∀ i ≤ m0β, Nd i ≤ NdS := fun i hi ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |Nd i|) (fun k _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hCdS0 : 0 ≤ CdS := Finset.sum_nonneg fun k _ ↦ hCd0 k
  refine ⟨CdS, hCdS0,
    max (max (max Ns Nab) (max Nu Nv)) (max (max Nj Nk) (max NA (max NdS (Real.exp 1)))), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hd hδ0 _ hδρ
      hdsup δ₁ hδ₁0 hδδ₁ hdrows
    hW hKw hW0 hW1 Cδ hCδ hδN Mn hMn hδW Cθ hCθ hΘW
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNs, hNab'⟩, hNu, hNv⟩, ⟨hNj, hNk⟩, hNA, hNdS', hNe⟩ := hpN
  have hG := hH.gauge
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have him : i ≤ m0β := hm0 ▸ hi
  set J := Icc B.tIn B.τ
  set J' := Icc t₁ B.τ
  have hNprev1 : 1 ≤ Nprev := hG.Nprev.1
  have ht₁0 : B.tIn ≤ t₁ := by have := inv_pos.2 (lt_of_lt_of_le one_pos hNprev1); linarith
  have hJ'J : J' ⊆ J := Icc_subset_Icc ht₁0 le_rfl
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := hNprev1.trans hNL
  have hPL : K.P ≤ L := hBg.planar.P_le
  set N := p.N
  have hNpos : 0 < N := Real.exp_pos _
  have hN1 : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hG.N_ge
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hnu : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hθP0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hνθ : 0 ≤ B.nu κ N * p.thetaPark := mul_nonneg hnu hθP0
  set Θ : ℝ := L + bbar * B.sigma κ
  obtain ⟨-, -, hampEra⟩ := hkin p hpβ hNk R K Nprev hH hA i L hBg
  set bbarE : ℝ := Cbm * Real.log N ^ Cbm * L
  have hbbarE0 : 0 ≤ bbarE := by positivity
  have hampE : ∀ a ≤ i, ∀ s ∈ J,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) J s‖ ≤
      bbarE * L ^ a := by
    intro a ha s hs
    refine (hampEra a ha s hs).trans ?_
    have h1 : Cb1 a ≤ Cbm := hCbmono a m0β (ha.trans him)
    have h2 : Real.log N ^ Cb1 a ≤ Real.log N ^ Cbm := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ Cb1 a := by linarith [(hCxb a).2]
    calc Cb1 a * Real.log N ^ Cb1 a * L ^ (a + 1) =
          (Cb1 a * Real.log N ^ Cb1 a * L) * L ^ a := by ring
      _ ≤ (Cbm * Real.log N ^ Cbm * L) * L ^ a := by gcongr
  have hbud : 4 * p.m0 + 3 * Kx + 21 ≤ 2 * p.M + 3 := by
    rw [hM, hMβ, hKx, hm0, hm0β]
    exact time_rates_site_grad_disp_ring_s_asm_4_aux_budget hβ0 hβ1 le_rfl
  have hbud2 : ((Kx : ℝ) + 1) * (2 * p.β) ≤ 1 - 2 * p.β := by
    rw [hpβ, hKx]
    exact time_rates_site_grad_disp_ring_s_asm_4_aux_budget2 hβ0 hβ1
  have hUc := hU p hpβ hNu R K Nprev hH hA i L hBg hPL hi hNL hbud hbud2 t₁ bbar ht₁ ht₁τ hamp
      bbarE hbbarE0 hampE
  set Pf : ℝ := 1 + Cbm * Real.log N ^ Cbm * p.gauge Cg with hPf
  have hgauge : p.gauge Cg = Real.log N ^ Cg := rfl
  have hPf1 : 1 ≤ Pf := by
    have : 0 ≤ Cbm * Real.log N ^ Cbm * p.gauge Cg := by rw [hgauge]; positivity
    rw [hPf]; linarith
  have hσg : B.sigma κ ≤ p.gauge Cg := by
    have hk := hG.kappa; have hAf := hG.Aflat
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk.2.1 hAf.2 (by linarith [hAf.1]) (by linarith [hk.1]))
      _ = p.gauge Cg := Real.sqrt_mul_self (by linarith [hk.1, hk.2.1])
  have hΘ'pow : ∀ m : ℕ, m ≤ i + 1 → (L + (bbar + bbarE) * B.sigma κ) ^ m ≤
      Pf ^ (i + 1) * (Cθ * W m) := by
    intro m hm
    have h1 := time_rates_site_grad_disp_ring_s_asm_4_aux_ratePoly (lg := Real.log N ^ Cbm)
        (G := p.gauge Cg)
      (zero_le_one.trans hL1) hbbar0 hσ0 hσg (zero_le_one.trans hCbm1)
        (by positivity) m
    calc (L + (bbar + bbarE) * B.sigma κ) ^ m ≤ Pf ^ m * Θ ^ m := h1
      _ ≤ Pf ^ (i + 1) * (Cθ * W m) :=
        mul_le_mul (pow_le_pow_right₀ hPf1 hm) (hΘW m hm) (by positivity) (by positivity)
  have hCaabs : Cu * Real.log N ^ Cu * Pf ^ (i + 1) ≤ Ca * Real.log N ^ Ca := by
    rw [hPf, hgauge, hCa]
    exact time_rates_site_grad_disp_ring_s_asm_4_aux_caPoly hCu1 hCbm1 hCg hlog1 him
  set X : ℝ := B.nu κ N * p.thetaPark with hX
  set DISP : ℕ → ℝ := fun i0 ↦ Cd0 i * (1 + Cδ) ^ (4 * i + 17) * (1 + Mn) ^ (i + 1) * Cθ * Kw ^
      (4 * i + 18) * (δ₁ * N ^ ((1 : ℝ) + β / 2)) * X * W i0
  set Uo : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4) with hUo
  have hUopen : IsOpen Uo := by
    rw [hUo]; unfold Ring3D.halfPlane
    exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hballU : Metric.closedBall (0 : R2) (9 * ρ0) ⊆ Uo := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ρ0 ≤ g.R₀ / 16 := min_le_right _ _
    have h3 := g.R₀_le
    have h4 := g.r₀_pos
    change -(3 * g.r₀ / 4) < x 1
    have := neg_abs_le (x 1)
    linarith
  obtain ⟨-, -, hJv, -⟩ := hJ p hpβ hNj R K Nprev hH hA
  have hu : ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.vLayer Kop Pr p R Nprev χ₀ z.1 z.2 c') (J' ×ˢ Uo) :=
    fun c' ↦ (hJv c').mono (Set.prod_mono hJ'J subset_rfl)
  have hδρ0 : δ ≤ ρ0 := hδρ
  have hy1 : ∀ i0 ≤ i + 1, ∀ l, 1 ≤ l → l ≤ i0 → ∀ s ∈ J', ‖iteratedDerivWithin l d J' s‖ ≤ Mn :=
    fun i0 hi0 l _ hl s hs ↦ (hdrows l (by omega) s hs).trans (hδW l (by omega))
  have hyB : ∀ i0 ≤ i + 1, ∀ c₁ : Fin 2, Kit.Weight.Bdd δ₁ W i0 (fun s ↦ d s c₁) J' := by
    intro i0 hi0 c₁ m hm s hs
    have hc := timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c₁) (f := d) (n := m)
      ((hd s hs).of_le (by exact_mod_cast le_top)) hU' hs
    have : (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c₁) (d y)) = fun s ↦ d s c₁ := rfl
    rw [this] at hc
    rw [hc]
    exact (abs_apply_le_norm _ c₁).trans (hdrows m (by omega) s hs)
  set A : ℕ → ℝ := fun m ↦ Ca * Real.log N ^ Ca * Cθ * X * (Cu * N) ^ m with hAdef
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ by simp only [hAdef]; positivity
  have hjet : ∀ i0 ≤ i + 1, ∀ (c c' : Fin 2) (w : List (Fin 2)), 1 ≤ w.length →
      w.length ≤ 4 * i + 16 →
      Kit.Weight.Bdd (A w.length) W i0 (fun s ↦
        iteratedPartialDeriv (w ++ [c]) (fun x ↦
          Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0) J' := by
    intro i0 hi0 c c' w hw1 hwK m hm s hs
    have hwKx : w.length ≤ Kx := by rw [hKx]; omega
    have h := (hUc c c' w hw1 hwKx).2 m (by omega) s hs
    refine h.trans ?_
    have h1 := hΘ'pow m (by omega)
    have h2 : 0 ≤ (Cu * N) ^ w.length * X := by positivity
    calc Cu * Real.log N ^ Cu * (L + (bbar + bbarE) * B.sigma κ) ^ m * (Cu * N) ^ w.length * X
        ≤ Cu * Real.log N ^ Cu * (Pf ^ (i + 1) * (Cθ * W m)) * (Cu * N) ^ w.length * X := by gcongr
      _ = (Cu * Real.log N ^ Cu * Pf ^ (i + 1)) * (Cθ * X * (Cu * N) ^ w.length * W m) := by ring
      _ ≤ (Ca * Real.log N ^ Ca) * (Cθ * X * (Cu * N) ^ w.length * W m) :=
          mul_le_mul_of_nonneg_right hCaabs (by have := hW0 m; positivity)
      _ = A w.length * W m := by simp only [hAdef]; ring
  set Bc : ℕ → ℕ → ℝ := fun i0 _ ↦
      CvM * Real.log N ^ CvM * L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ) with hBc
  have hBc0 : ∀ i0 p', 0 ≤ Bc i0 p' := fun i0 p' ↦ by simp only [hBc]; positivity
  have hBrows : ∀ i0 ≤ i + 1, ∀ c' : Fin 2, ∀ p' ≤ i0, ∀ k ≤ 4 * i + 16 + 2, ∀ t' ∈ J',
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ0)) k
        (fun x ↦ iteratedDerivWithin p' (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') J' t') ≤
          ENNReal.ofReal (Bc i0 p') := by
    intro i0 hi0 c' p' hp' k hk t' ht'
    have hv := hV p hpβ hNv R K Nprev hH hA i L hBg hNL p' (by omega) k t' (hJ'J ht') c'
    have hball : Metric.ball (0 : R2) (8 * ρ0) ⊆ Uo := fun x hx ↦ hballU (by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx; linarith)
    have hv' : Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ0)) k
        (fun x ↦ iteratedDerivWithin p' (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') J t') ≤
        ENNReal.ofReal (Bc i0 p') := by
      refine ((Analysis.cnormOn_mono_set hball k _).trans hv).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : Cv (p' + k) ≤ CvM := hCvM _ (by omega)
      have h2 : Real.log N ^ Cv (p' + k) ≤ Real.log N ^ CvM :=
        Real.rpow_le_rpow_of_exponent_le hlog1 h1
      have h3 : L ^ p' ≤ L ^ i0 := pow_le_pow_right₀ hL1 hp'
      have h4 : N ^ (((p' + k : ℕ)) : ℝ) ≤ N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1
          (by exact_mod_cast (by omega : p' + k ≤ i0 + (4 * i + 16) + 2))
      have h0 := hCv0 (p' + k)
      simp only [hBc, hX]
      calc Cv (p' + k) * Real.log N ^ Cv (p' + k) * L ^ p' * B.nu κ N * p.thetaPark * N ^
            (((p' + k : ℕ)) : ℝ)
          = Cv (p' + k) * Real.log N ^ Cv (p' + k) * L ^ p' * (B.nu κ N * p.thetaPark) * N ^
            (((p' + k : ℕ)) : ℝ) := by ring
        _ ≤ CvM * Real.log N ^ CvM * L ^ i0 * (B.nu κ N * p.thetaPark) * N ^
            (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ) := by
            have hl0 : 0 ≤ Real.log N := zero_le_one.trans hlog1
            have hlg0 : 0 ≤ Real.log N ^ Cv (p' + k) := Real.rpow_nonneg hl0 _
            have hlgM : 0 ≤ Real.log N ^ CvM := Real.rpow_nonneg hl0 _
            have hLp : 0 ≤ L ^ p' := pow_nonneg (zero_le_one.trans hL1) _
            have hLi : 0 ≤ L ^ i0 := pow_nonneg (zero_le_one.trans hL1) _
            have hA1 : Cv (p' + k) * Real.log N ^ Cv (p' + k) ≤ CvM * Real.log N ^ CvM :=
              mul_le_mul h1 h2 hlg0 hCvM0
            have hA2 : Cv (p' + k) * Real.log N ^ Cv (p' + k) * L ^ p' ≤
                CvM * Real.log N ^ CvM * L ^ i0 :=
              mul_le_mul hA1 h3 hLp (mul_nonneg hCvM0 hlgM)
            have hA3 : Cv (p' + k) * Real.log N ^ Cv (p' + k) * L ^ p' * (B.nu κ N * p.thetaPark) ≤
                CvM * Real.log N ^ CvM * L ^ i0 * (B.nu κ N * p.thetaPark) :=
              mul_le_mul_of_nonneg_right hA2 hνθ
            exact mul_le_mul hA3 h4 (Real.rpow_nonneg hNpos.le _)
              (mul_nonneg (mul_nonneg (mul_nonneg hCvM0 hlgM) hLi) hνθ)
    refine timeReg_layer_ampRows_ring_s_asm_2_aux_cnormOn_congr Metric.isOpen_ball (fun x hx ↦ ?_)
        (hBc0 i0 p') hv'
    have hg0 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, x) : ℝ × R2)) J :=
      contDiffOn_id.prodMk contDiffOn_const
    have hsl0 := (hJv c').comp hg0 (fun s hs ↦ Set.mk_mem_prod hs (hball hx))
    have hsl : ContDiffOn ℝ ∞ (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') J := by fun_prop
    exact ((Layer.funTimeRows_restrict ht₁τ ht₁0 le_rfl (fun s ↦
        Layer.vLayer Kop Pr p R Nprev χ₀ s x c') hsl).2.1 p' t' ht')
  have hKle : ∀ i0 ≤ i + 1, i0 ≤ 4 * i + 16 := fun i0 h ↦ by omega
  intro c c'
  by_cases hδz : δ = 0
  · have hd0 : ∀ s ∈ J', d s = 0 := fun s hs ↦ by
      have := hdsup s hs; rw [hδz] at this; exact norm_le_zero_iff.1 this
    have hsm0 :=
      ((hEnt (i, 0)) ht₁τ Uo hUopen ρ0 hρ0pos hρ04 hballU (fun s x ↦
          Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (hu c') c hW hKw hW1 (fun _ ↦ 0) contDiffOn_const
          ρ0 hρ0pos le_rfl
      (fun s _ ↦ by simp only [norm_zero]; exact hρ0pos.le) 1 le_rfl
        (fun l hl hl0 ↦ by simp at hl0; omega) ρ0 le_rfl
        ?_ A hA0 (hjet 0 (by omega) c c') (Bc 0) (hBc0 0)
      (hBrows 0 (by omega) c')).1
    swap
    · intro c₁ m _ s _
      have h0 : (fun s : ℝ ↦ ((fun _ : ℝ ↦ (0 : R2)) s) c₁) = fun _ ↦ (0 : ℝ) := by funext _; simp
      rw [h0, iteratedDerivWithin_const]
      have := mul_nonneg hρ0pos.le (hW0 m)
      split_ifs <;> simp [this]
    have heq0 : ∀ s ∈ J', pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (d s) =
        pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0 := fun s hs ↦ by rw [hd0 s hs]
    refine ⟨⟨hsm0.2.congr fun s hs ↦ heq0 s hs, hsm0.2⟩, fun i0 _ t ht ↦ ?_⟩
    have hz : EqOn (fun s ↦ pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (d s) -
        pd c (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0) (fun _ ↦
          (0 : ℝ)) J' := fun s hs ↦ by
      cas
    rw [iteratedDerivWithin_congr hz ht, iteratedDerivWithin_const]
    have : 0 ≤ CdS * (1 + Cδ) ^ (4 * i + 17) * (1 + Mn) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ₁ * N ^ ((1 : ℝ) + p.β / 2)) * X * W i0 := by
      have := hW0 i0; positivity
    split_ifs <;> simpa using this
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
  have hE0 := (hEnt (i, 0)) ht₁τ Uo hUopen ρ0 hρ0pos hρ04 hballU (fun s x ↦
      Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (hu c') c hW hKw hW1 d hd δ hδpos hδρ0 hdsup Mn hMn
    (fun l hl hl0 ↦ by simp at hl0; omega) δ₁ hδδ₁ (hyB 0 (by omega)) A hA0 (hjet 0 (by omega) c c')
      (Bc 0) (hBc0 0) (hBrows 0 (by omega) c')
  refine ⟨hE0.1, fun i0 hi0 t ht ↦ ?_⟩
  have hmin : min i0 (4 * i + 16) = i0 := min_eq_left (hKle i0 hi0)
  have hE := (hEnt (i, i0)) ht₁τ Uo hUopen ρ0 hρ0pos hρ04 hballU (fun s x ↦
      Layer.vLayer Kop Pr p R Nprev χ₀ s x c') (hu c') c hW hKw hW1 d hd δ hδpos hδρ0 hdsup Mn hMn
  simp only [hmin] at hE
  have hE2 :=
    (hE (hy1 i0 hi0) δ₁ hδδ₁ (hyB i0 hi0) A hA0 (hjet i0 hi0 c c') (Bc i0)
        (hBc0 i0) (hBrows i0 hi0 c')).2 i0 le_rfl t ht
  refine hE2.trans ?_
  have hNd : Nd i ≤ N := (hNdS i him).trans hNdS'
  have hΘW' : L ^ i0 ≤ Cθ * W i0 := by
    have h1 : L ^ i0 ≤ Θ ^ i0 :=
      pow_le_pow_left₀ (zero_le_one.trans hL1) (le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)) i0
    exact h1.trans (hΘW i0 hi0)
  have hδN' : δ₁ ≤ Cδ * N ^ (-(2 : ℝ) + 4 * β) * Real.log N ^ Cg' := by rw [← hpβ]; exact hδN
  have hDA' := hDA i N hNd i0 hi0 δ₁ Cδ Kw Cθ L X (W i0) hδ₁0 hCδ hδN' hKw hCθ hL1 hνθ (hW0 i0) hΘW'
  have hM1 : 1 ≤ (1 + Mn) ^ (i + 1) := one_le_pow₀ (by linarith)
  have hMi0 : (1 + Mn) ^ i0 ≤ (1 + Mn) ^ (i + 1) := pow_le_pow_right₀ (by linarith) hi0
  have hlast : (1 + Mn) ^ (i + 1) * (Cd0 i * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) *
      (δ₁ * N ^ ((1 : ℝ) + β / 2)) * X * W i0) ≤
      CdS * (1 + Cδ) ^ (4 * i + 17) * (1 + Mn) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ₁ * N ^ ((1 : ℝ) + p.β / 2)) * X * W i0 := by
    rw [hpβ]
    have h0 : 0 ≤ (1 + Mn) ^ (i + 1) *
        ((1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) *
          (δ₁ * N ^ ((1 : ℝ) + β / 2)) * X * W i0) := by
      have := hW0 i0; positivity
    have := mul_le_mul_of_nonneg_right (hCdS i him) h0
    calc _ =
          Cd0 i * ((1 + Mn) ^ (i + 1) *
            ((1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) *
              (δ₁ * N ^ ((1 : ℝ) + β / 2)) * X * W i0)) := by ring
      _ ≤ CdS * ((1 + Mn) ^ (i + 1) *
          ((1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * N ^ ((1 : ℝ) + β / 2)) * X * W i0)) := this
      _ = _ := by ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hDA' (by positivity)).trans hlast)
  have hsumB : ∑ p' ∈ Finset.range (i0 + 1), Bc i0 p' ≤
      Cbk * Real.log N ^ Cbk * L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hl0 : 0 ≤ Real.log N := zero_le_one.trans hlog1
    have h1 : ((i0 + 1 : ℕ) : ℝ) * CvM ≤ Cbk := by
      rw [hCbk]; push_cast
      have : (i0 : ℝ) + 1 ≤ (m0β : ℝ) + 2 := by
        have : (i0 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hi0
        have : (i : ℝ) ≤ m0β := by exact_mod_cast him
        linarith
      nlinarith only [this, hCvM0]
    have h2 : Real.log N ^ CvM ≤ Real.log N ^ Cbk := by
      refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
      rw [hCbk]; have : (0 : ℝ) ≤ m0β := Nat.cast_nonneg _; nlinarith only [this, hCvM0]
    have hrest : 0 ≤ L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ) := by
      have := pow_nonneg (zero_le_one.trans hL1) i0; have :=
        Real.rpow_nonneg hNpos.le (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)
      positivity
    calc ((i0 + 1 : ℕ) : ℝ) * (CvM * Real.log N ^ CvM * L ^ i0 * X * N ^
        (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ))
        = (((i0 + 1 : ℕ) : ℝ) * CvM) * Real.log N ^ CvM *
          (L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)) := by ring
      _ ≤ Cbk * Real.log N ^ Cbk * (L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)) :=
          mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hl0 _) hCbk0) le_rfl hrest
            (mul_nonneg hCbk0 (Real.rpow_nonneg hl0 _))
      _ = _ := by ring
  have hmainEq : ((4 * i + 16 : ℕ) + 1 : ℝ) * ∑ m ∈ Finset.Icc 1 (4 * i + 16),
      (2 ^ i0 * Kw) ^ (m + 2) * A m * δ₁ ^ m =
      ((((4 * i + 16 : ℕ) : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (4 * i + 16),
          (2 ^ i0 * Kw) ^ (m + 2) * (Ca * Real.log N ^ Ca * Cθ * X * (Cu * N) ^ m) * δ₁ ^ m) := by
    rfl
  have hmain0 : 0 ≤ ((((4 * i + 16 : ℕ) : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (4 * i + 16),
          (2 ^ i0 * Kw) ^ (m + 2) * (Ca * Real.log N ^ Ca * Cθ * X * (Cu * N) ^ m) * δ₁ ^
            m) * W i0 := by
    have := hW0 i0
    refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)) this
    have : 0 ≤ Real.log N ^ Ca := Real.rpow_nonneg (zero_le_one.trans hlog1) _
    positivity
  have hrem : Ce (i, i0) * (1 + Mn) ^ i0 * (∑ p' ∈ Finset.range (i0 + 1), Bc i0 p') * ρ0⁻¹ ^
      (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - i0) ≤
      (1 + Mn) ^ (i + 1) * (CeM i *
        (Cbk * Real.log N ^ Cbk * L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)) *
        ρ0⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - i0)) := by
    have h1 := hCeM i i0 hi0
    have h2 : 0 ≤ ∑ p' ∈ Finset.range (i0 + 1), Bc i0 p' := Finset.sum_nonneg fun k _ ↦ hBc0 i0 k
    have h3 : 0 ≤ ρ0⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - i0) := by positivity
    have h12 : Ce (i, i0) * (∑ p' ∈ Finset.range (i0 + 1), Bc i0 p') ≤
        CeM i * (Cbk * Real.log N ^ Cbk * L ^ i0 * X * N ^ (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ)) :=
      mul_le_mul h1 hsumB h2 (hCeM0 i)
    calc Ce (i, i0) * (1 + Mn) ^ i0 * (∑ p' ∈ Finset.range (i0 + 1), Bc i0 p') * ρ0⁻¹ ^
          (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - i0)
        = (1 + Mn) ^ i0 * ((Ce (i, i0) * ∑ p' ∈ Finset.range (i0 + 1), Bc i0 p') *
            (ρ0⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - i0))) := by ring
      _ ≤ (1 + Mn) ^ (i + 1) *
          ((CeM i * (Cbk * Real.log N ^ Cbk * L ^ i0 * X * N ^
            (((i0 + (4 * i + 16) + 2 : ℕ)) : ℝ))) *
            (ρ0⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - i0))) :=
          mul_le_mul hMi0 (mul_le_mul_of_nonneg_right h12 h3)
            (mul_nonneg (mul_nonneg (hCe0 _) h2) h3) (by positivity)
      _ = _ := by ring
  rw [hmainEq, mul_add]
  refine add_le_add ?_ hrem
  exact le_mul_of_one_le_left hmain0 hM1

end SolutionConstruction
end Ring
end EulerBlowup
