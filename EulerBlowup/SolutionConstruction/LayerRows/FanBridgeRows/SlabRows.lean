/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.MixedBounds
import EulerBlowup.Layer.TimeRates.RXEnds
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.SolutionConstruction.LayerRows.NodeNormal
import CAS.CEGA
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# Slab rows of a switched-on field

For a field `f` switched on at time `t₀` and jointly smooth on `Icc a₀ b₀ ×ˢ V` with time rows `B`,
each spatial partial `pd q (f s)` agrees on a ball with a jointly smooth field whose rows are
bounded by `C * B p (k + 1)` (`exists_pd_extension_cnorm_le_of_cutoff`). Weighted rows transport
along a moving point with the factor `Y^q` (`fanBridge_E_rows_s_for_3_aux_rowTransportW`). A mean
value bound gives the rows of `f(s, x) - f(s, 0)` on a ball and of `f(s, d(s)) - f(s, 0)` along a
small displacement `d` (`fanBridge_E_rows_s_asm_3_aux_gRows`, `fanBridge_E_rows_s_asm_3_aux_E1p`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.SolutionConstruction EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Iterated derivatives within `[a, b]` and within `[0, ∞)` agree for a function smooth at every
point of `[a, b]`. -/
theorem fanBridge_E_rows_s_asm_6_aux_IciIcc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ)
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ g t) (p : ℕ) :
    ∀ t ∈ Icc a b, iteratedDerivWithin p g (Icc a b) t = iteratedDerivWithin p g (Ici 0) t := by
  intro t ht
  have h1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      ((hg t ht).of_le (by exact_mod_cast le_top)) ht (n := p)
  have h2 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((hg t ht).of_le (by exact_mod_cast le_top))
    (show t ∈ Ici (0 : ℝ) from ha.trans ht.1) (n := p)
  rw [h1, h2]

/-- A cut-off extension of a partial derivative with slab rows `C B p (k + 1)`. -/
private theorem fanBridge_E_rows_s_asm_6_aux_slabRows (n kTop : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ {V : Set R2}, IsOpen V → Metric.closedBall (0 : R2) (3 * r) ⊆ V →
    ∀ (G : ℝ → R2 → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ V) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n, ∀ k ≤ kTop + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ G s x) (Icc a b) t) ≤
        ENNReal.ofReal (B p k)) →
    ∀ (q : Fin 2),
    ∃ F : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) ∧
      (∀ s ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) r, F s y = pd q (G s) y) ∧
      ∀ p ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
          ENNReal.ofReal (C * B p (k + 1)) := by
  let χb : ContDiffBump (0 : R2) := ⟨r, 2 * r, hr, by linarith⟩
  let χb' : ContDiffBump (0 : R2) := ⟨5 * r / 2, 3 * r, by linarith, by linarith⟩
  set χ : R2 → ℝ := fun y ↦ χb y
  set χ' : R2 → ℝ := fun y ↦ χb' y
  have hχs : ContDiff ℝ ∞ χ := χb.contDiff
  have hχ's : ContDiff ℝ ∞ χ' := χb'.contDiff
  have hχ1 : ∀ y ∈ Metric.closedBall (0 : R2) r, χ y = 1 := fun y hy ↦ χb.one_of_mem_closedBall hy
  have hχ'1 : ∀ y ∈ Metric.closedBall (0 : R2) (5 * r / 2), χ' y = 1 :=
    fun y hy ↦ χb'.one_of_mem_closedBall hy
  have hχsupp : tsupport χ = Metric.closedBall 0 (2 * r) := χb.tsupport_eq
  have hχ'supp : tsupport χ' = Metric.closedBall 0 (3 * r) := χb'.tsupport_eq
  have hχ0 : ∀ y, y ∉ Metric.closedBall (0 : R2) (2 * r) → χ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (by rwa [hχsupp])
  have hχ'0 : ∀ y, y ∉ Metric.closedBall (0 : R2) (3 * r) → χ' y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (by rwa [hχ'supp])
  set S : Set R2 := Metric.ball 0 (5 * r / 2)
  have hSo : IsOpen S := Metric.isOpen_ball
  have hχtop : Analysis.cnorm (kTop + 1) χ < ⊤ :=
    Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) χb.hasCompactSupport
  set Cχ : ℝ := (Analysis.cnorm (kTop + 1) χ).toReal
  have hCχ0 : 0 ≤ Cχ := ENNReal.toReal_nonneg
  have hχrow : ∀ k ≤ kTop + 1, Analysis.cnormOn S k χ ≤ ENNReal.ofReal Cχ := fun k hk ↦
    calc Analysis.cnormOn S k χ ≤
          Analysis.cnormOn univ k χ := Analysis.cnormOn_mono_set (subset_univ _) k χ
      _ = Analysis.cnorm k χ := Analysis.cnormOn_univ k χ
      _ ≤ Analysis.cnorm (kTop + 1) χ := by
          rw [← Analysis.cnormOn_univ, ← Analysis.cnormOn_univ];
              exact Evolution.cnormOn_mono_order hk χ
      _ = ENNReal.ofReal Cχ := (ENNReal.ofReal_toReal hχtop.ne).symm
  refine ⟨2 ^ (kTop + 1) * Cχ, by positivity, ?_⟩
  intro a b hab V hV hrV G hG B hB0 hrows q
  have hSV : S ⊆ V :=
    (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hrV
  set G' : ℝ × R2 → ℝ := fun z ↦ χ' z.2 * G z.1 z.2
  have hG'V : ContDiffOn ℝ ∞ G' (Icc a b ×ˢ V) := (hχ's.comp contDiff_snd).contDiffOn.mul hG
  have hG' : ContDiffOn ℝ ∞ G' (Icc a b ×ˢ univ) :=
    Layer.time_rates_force_good_RX_ring_s_cyl_0_aux_jglue hV Metric.isClosed_closedBall hrV hG'V
      (fun z hz ↦ by change χ' z.2 * G z.1 z.2 = 0; rw [hχ'0 z.2 hz, zero_mul])
  set H : ℝ × R2 → ℝ := fun z ↦ χ z.2 * G' z
  have hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ) := (hχs.comp contDiff_snd).contDiffOn.mul hG'
  refine ⟨fun s y ↦ pd q (fun y ↦ H (s, y)) y, ?_, ?_, ?_⟩
  · exact fanBridge_base_jointSmooth_aux_pd_slice (fun s y ↦ H (s, y)) a b hH q
  · intro s _ y hy
    have hev : (fun y ↦ H (s, y)) =ᶠ[nhds y] G s := by
      have hball : Metric.ball (0 : R2) r ∈ nhds y := Metric.isOpen_ball.mem_nhds hy
      filter_upwards [hball] with z hz
      have hz1 : z ∈ Metric.closedBall (0 : R2) r := Metric.ball_subset_closedBall hz
      have hz2 : z ∈ Metric.closedBall (0 : R2) (5 * r / 2) :=
        Metric.closedBall_subset_closedBall (by linarith) hz1
      change χ z * (χ' z * G s z) = G s z
      rw [hχ1 z hz1, hχ'1 z hz2]; ring
    change fderiv ℝ (fun y ↦ H (s, y)) y (e q) = fderiv ℝ (G s) y (e q)
    rw [hev.fderiv_eq]
  · intro p hp k hk t ht
    set Φ : R2 → ℝ := fun x ↦ iteratedDerivWithin p (fun s ↦ G s x) (Icc a b) t
    set Φ' : R2 → ℝ := fun x ↦ iteratedDerivWithin p (fun s ↦ G' (s, x)) (Icc a b) t
    set Ψ : R2 → ℝ := fun x ↦ iteratedDerivWithin p (fun s ↦ H (s, x)) (Icc a b) t
    have hU := uniqueDiffOn_Icc hab
    have hK' := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab G' hG' p
    have hΦ's : ContDiff ℝ ∞ Φ' := by
      have h := hK'.comp_contDiff (contDiff_prodMk_right t) (fun x ↦ ⟨ht, mem_univ x⟩)
      exact h
    have hΨeq : Ψ = fun x ↦ χ x * Φ' x := by
      funext x
      have hsl : ContDiffOn ℝ ∞ (fun s ↦ G' (s, x)) (Icc a b) :=
        hG'.comp ((contDiffOn_id).prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ x⟩)
      change iteratedDerivWithin p (fun s ↦ χ x * G' (s, x)) (Icc a b) t =
          χ x * iteratedDerivWithin p (fun s ↦ G' (s, x)) (Icc a b) t
      exact iteratedDerivWithin_const_mul ht hU (χ x) ((hsl.of_le (by exact_mod_cast le_top)) t ht)
    have hΦeq : EqOn Φ' Φ S := by
      intro x hx
      have hx1 : x ∈ Metric.closedBall (0 : R2) (5 * r / 2) := Metric.ball_subset_closedBall hx
      change iteratedDerivWithin p (fun s ↦ χ' x * G s x) (Icc a b) t =
          iteratedDerivWithin p (fun s ↦ G s x) (Icc a b) t
      rw [hχ'1 x hx1]; simp
    have hΦs : ContDiffOn ℝ ∞ Φ S := hΦ's.contDiffOn.congr fun x hx ↦ (hΦeq hx).symm
    have hΦrow : Analysis.cnormOn S (k + 1) Φ ≤ ENNReal.ofReal (B p (k + 1)) :=
      (Analysis.cnormOn_mono_set hSV _ _).trans (hrows p hp (k + 1) (by omega) t ht)
    have hΨsupp : tsupport Ψ ⊆ S := by
      have h1 : Function.support Ψ ⊆ Metric.closedBall 0 (2 * r) := by
        intro x hx
        by_contra hx'
        apply hx
        rw [hΨeq]; change χ x * Φ' x = 0
        rw [hχ0 x hx', zero_mul]
      exact (closure_mono h1).trans (by
        rw [Metric.isClosed_closedBall.closure_eq]
        exact Metric.closedBall_subset_ball (show (2 : ℝ) * r < 5 * r / 2 by linarith))
    have hcomm : (fun x ↦ iteratedDerivWithin p (fun s ↦ pd q (fun y ↦ H (s, y)) x) (Icc a b) t) =
        ∂[q] Ψ := by
      funext x
      exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm a b hab H hH q p t ht x
    rw [hcomm]
    calc Analysis.cnorm k (∂[q] Ψ)
        = Analysis.cnormOn univ k (∂[q] Ψ) := (Analysis.cnormOn_univ _ _).symm
      _ ≤ Analysis.cnormOn univ (k + 1) Ψ := Evolution.cnormOn_partialDeriv_le k Ψ q
      _ = Analysis.cnorm (k + 1) Ψ := Analysis.cnormOn_univ _ _
      _ = Analysis.cnormOn S (k + 1) Ψ :=
          (Analysis.cnormOn_eq_cnorm_of_tsupport_subset hΨsupp).symm
      _ = Analysis.cnormOn S (k + 1) (fun x ↦ χ x * Φ x) := by
          refine Evolution.cnormOn_congr hSo (fun x hx ↦ ?_) _
          rw [hΨeq]; change χ x * Φ' x = χ x * Φ x; rw [hΦeq hx]
      _ ≤ ENNReal.ofReal (2 ^ (k + 1) * Cχ * B p (k + 1)) :=
          Evolution.cnormOn_mul_le hSo hχs.contDiffOn hΦs hCχ0 (hB0 _ _)
            (hχrow (k + 1) (by omega)) hΦrow
      _ ≤ ENNReal.ofReal (2 ^ (kTop + 1) * Cχ * B p (k + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (kTop + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCχ0) (hB0 p (k + 1))

/-- For a field `f` switched on at time `t₀` and jointly smooth on `Icc a₀ b₀ ×ˢ V`, with time rows
`B` on sets `W t ⊇ V`, each spatial partial `pd q (f s)` agrees on `ball 0 r` with a jointly smooth
`F` whose rows are bounded by `C * B p (k + 1)`. -/
theorem exists_pd_extension_cnorm_le_of_cutoff (n kTop : ℕ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t₀ : ℝ) (f : ℝ → R2 → ℝ) (V : Set R2) (W : ℝ → Set R2) (q : Fin 2) {a₀ b₀ a' b' : ℝ},
    0 ≤ a₀ → a₀ < a' → a' < b' → b' < b₀ → t₀ ≤ a₀ → IsOpen V → Metric.closedBall 0 (3 * r) ⊆ V →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if t₀ ≤ z.1 then f z.1 z.2 else 0) (Icc a₀ b₀ ×ˢ V) →
    (∀ t ∈ Icc a' b', V ⊆ W t) → ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n, ∀ k ≤ kTop + 1, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (W t) k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if t₀ ≤ τ then f τ y else 0) t) ≤
        ENNReal.ofReal (B p k)) →
    ∃ F : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a' b' ×ˢ univ) ∧
      (∀ s ∈ Icc a' b', ∀ y ∈ Metric.ball (0 : R2) r, F s y = pd q (f s) y) ∧
      ∀ p ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a' b',
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a' b') t) ≤
          ENNReal.ofReal (C * B p (k + 1)) := by
  obtain ⟨C, hC0, hSR⟩ := fanBridge_E_rows_s_asm_6_aux_slabRows n kTop hr
  refine ⟨C, hC0, ?_⟩
  intro t₀ f V W q a₀ b₀ a' b' h₀ ha hab hb htIn hVopen hrV hjs hW B hB0 hrows
  set Fcut : ℝ → R2 → ℝ := fun τ y ↦ if t₀ ≤ τ then f τ y else 0
  have hcut_eq : ∀ s, a' ≤ s → ∀ y, Fcut s y = f s y := fun s hs y ↦ by grind
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a' b' ×ˢ V) :=
    (hjs.mono (Set.prod_mono (Icc_subset_Icc ha.le hb.le) subset_rfl)).congr
      fun z hz ↦ (hcut_eq z.1 (Set.mem_prod.1 hz).1.1 z.2).symm
  have hslice : ∀ (p : ℕ), ∀ x ∈ V, ∀ t ∈ Icc a' b',
      iteratedDerivWithin p (fun s ↦ f s x) (Icc a' b') t =
        SolutionConstruction.Designed.dtj p Fcut t x := by
    intro p x hx t ht
    have hAt : ∀ t' ∈ Icc a' b', ContDiffAt ℝ ∞ (fun s ↦ Fcut s x) t' := by
      intro t' ht'
      have hg0 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, x) : ℝ × R2)) (Icc a₀ b₀) :=
        contDiffOn_id.prodMk contDiffOn_const
      have hsl0 := hjs.comp hg0 (fun s hs ↦ Set.mk_mem_prod hs hx)
      have hsl : ContDiffOn ℝ ∞ (fun s ↦ Fcut s x) (Icc a₀ b₀) := by
        simpa only [Function.comp_def] using hsl0
      exact hsl.contDiffAt (Icc_mem_nhds (ha.trans_le ht'.1) (ht'.2.trans_lt hb))
    have h1 := fanBridge_E_rows_s_asm_6_aux_IciIcc (h₀.trans ha.le) hab
        (fun s ↦ Fcut s x) hAt p t ht
    have h2 : iteratedDerivWithin p (fun s ↦ f s x) (Icc a' b') t =
        iteratedDerivWithin p (fun s ↦ Fcut s x) (Icc a' b') t :=
      iteratedDerivWithin_congr (fun s hs ↦ (hcut_eq s (And.left hs) x).symm) ht
    rw [h2, h1]; rfl
  have hrowsV : ∀ p ≤ n, ∀ k ≤ kTop + 1, ∀ t ∈ Icc a' b',
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a' b') t) ≤
        ENNReal.ofReal (B p k) := by
    intro p hp k hk t ht
    refine timeReg_layer_ampRows_ring_s_asm_2_aux_cnormOn_congr hVopen
        (fun x hx ↦ hslice p x hx t ht) (hB0 p k) ?_
    exact (Analysis.cnormOn_mono_set (hW t ht) k _).trans (hrows p hp k hk t ht)
  obtain ⟨F, hFs, hFeq, hFrows⟩ := hSR hab hVopen hrV f hG B hB0 hrowsV q
  exact ⟨F, hFs, hFeq, hFrows⟩

/-- Weighted row transport along a moving point, with the factor `Y^q`. -/
private theorem fanBridge_E_rows_s_for_3_aux_rowTransportW (j kTop : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2), IsOpen V → IsOpen W →
    (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (Kw : ℝ) (Wt : ℕ → ℝ), Kit.Weight.SubMult Kw Wt →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k * Wt p)) →
    ∀ (Y : ℝ), 0 ≤ Y → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * Wt l) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (C * (∑ p ∈ Finset.range (i + 1),
          ∑ q ∈ Finset.range (i + 1), A p (k + q) * Y ^ q) *
          (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i) := by
  refine ⟨((j : ℝ) + 3) ^ j, by positivity, ?_⟩
  intro a b hab f α V W hV hW hWV hf hα Kw Wt hSM A hA0 hrows Y hY hαrows i hi k hk t ht
  refine (rowTransportW_ring j kTop hab f α V W hV hW hWV hf hα Kw Wt hSM A hA0 hrows Y hY
      hαrows i hi k hk t ht).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hAY : ∀ p q, 0 ≤ A p (k + q) * Y ^ q := fun p q ↦ mul_nonneg (hA0 _ _) (pow_nonneg hY _)
  have hS : A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q ≤
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q) * Y ^ q := by
    rw [Finset.sum_range_succ, add_comm (A i k)]
    refine add_le_add (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega) fun q _ _ ↦
        hAY p q) ?_
    simpa using Finset.single_le_sum (f := fun q ↦ A i (k + q) * Y ^ q) (fun q _ ↦ hAY i q)
      (Finset.mem_range.2 (Nat.succ_pos i))
  have hW0 := (hSM.pos i).le
  gcongr

/-- Mean value bound `|G y - G 0| ≤ 2 B |y|` from a `C^1` bound `B` on a ball. -/
private theorem fanBridge_E_rows_s_asm_3_aux_mv {Rv B : ℝ} (hB : 0 ≤ B) {G : R2 → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : R2) Rv))
    (h1 : Analysis.cnormOn (Metric.ball (0 : R2) Rv) 1 G ≤ ENNReal.ofReal B) (y : R2)
    (hy : y ∈ Metric.ball (0 : R2) Rv) :
    |G y - G 0| ≤ 2 * B * ‖y‖ := by
  have hO : IsOpen (Metric.ball (0 : R2) Rv) := Metric.isOpen_ball
  have hRv : 0 < Rv := by
    have := Metric.mem_ball.1 hy; have := norm_nonneg y; rw [dist_zero_right] at *; linarith
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) Rv := Metric.mem_ball_self hRv
  have hdiff : DifferentiableOn ℝ G (Metric.ball (0 : R2) Rv) := hG.differentiableOn (by simp)
  have hfd : ∀ x ∈ Metric.ball (0 : R2) Rv, ‖fderiv ℝ G x‖ ≤ 2 * B := by
    intro x hx
    have hpc : ∀ c : Fin 2, |pd c G x| ≤ B := fun c ↦
      BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hB h1 [c] (by simp) x hx
    have hn : ‖fderiv ℝ G x‖ ≤ |pd 0 G x| + |pd 1 G x| :=
      (fderiv ℝ G x).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
    linarith [hpc 0, hpc 1]
  have h := (convex_ball (0 : R2) Rv).norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦
      hdiff.differentiableAt (hO.mem_nhds hx))
    hfd h0 hy
  rw [sub_zero] at h
  rw [← Real.norm_eq_abs]; exact h

/-- Nonempty iterated partials ignore an additive constant. -/
private theorem fanBridge_E_rows_s_asm_3_aux_iterSubConst (Φ : R2 → ℝ) (k : ℝ) :
    ∀ (w : List (Fin 2)), w ≠ [] → ∀ x, iteratedPartialDeriv w (fun y ↦ Φ y - k) x =
      iteratedPartialDeriv w Φ x := by
  intro w hw x
  obtain ⟨u, c, rfl⟩ : ∃ u c, w = u ++ [c] := by
    rcases List.eq_nil_or_concat w with h | ⟨u, c, h⟩
    · exact absurd h hw
    · exact ⟨u, c, by rw [h, List.concat_eq_append]⟩
  rw [Analysis.iterPartial_append, Analysis.iterPartial_append]
  congr 1
  funext y
  change pd c (fun y ↦ Φ y - k) y = pd c Φ y
  unfold pd
  rw [show (fun y ↦ Φ y - k) = fun y ↦ Φ y + (-k) from rfl, fderiv_add_const]

/-- Rows of `f(s, x) - f(s, 0)` on the ball of radius `ρ'`. -/
private theorem fanBridge_E_rows_s_asm_3_aux_gRows {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : Layer.EnvSmooth (Icc a b) f)
    {Rv ρ' : ℝ} (hρ' : 0 < ρ') (hρR : ρ' ≤ Rv) {j : ℕ} {A : ℕ → ℝ} (hA0 : ∀ k, 0 ≤ A k) {W : ℕ → ℝ}
    (hW0 : ∀ p, 0 ≤ W p)
    (hrows : ∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) Rv) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤ ENNReal.ofReal (A k * W p)) :
    ∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) ρ') k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f s x - f s 0) (Icc a b) t) ≤
        ENNReal.ofReal ((2 * ρ' * A 1 + (if k = 0 then 0 else A k)) * W p) := by
  intro p hp k hk t ht
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set Φ : R2 → ℝ := fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t with hΦ
  have hEq : (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x - f s 0) (Icc a b) t) = fun x ↦
      Φ x - Φ 0 := by
    funext x
    have h1 : ContDiffWithinAt ℝ (p : ℕ) (fun s ↦ f s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (p : ℕ) (fun s ↦ f s 0) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab f hf 0) t ht).of_le (by exact_mod_cast le_top)
    rw [hΦ]
    exact iteratedDerivWithin_sub ht hU h1 h2
  rw [hEq]
  have hΦs : ContDiff ℝ ∞ Φ := Layer.timeRows_mul_fun_aux_xsmooth hab f hf p t ht
  have hsub : Metric.ball (0 : R2) ρ' ⊆ Metric.ball (0 : R2) Rv := Metric.ball_subset_ball hρR
  have h1 := hrows p hp 1 (by omega) t ht
  have hk' := hrows p hp k hk t ht
  have hAW : 0 ≤ A 1 * W p := mul_nonneg (hA0 1) (hW0 p)
  have hAWk : 0 ≤ A k * W p := mul_nonneg (hA0 k) (hW0 p)
  have hA1 := hA0 1
  have hAk := hA0 k
  have hite : 0 ≤ (if k = 0 then 0 else A k) := by by_cases hk0 : k = 0 <;> simp [hk0, hAk]
  have h2ρ : 0 ≤ 2 * ρ' * A 1 := by positivity
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases List.eq_nil_or_concat w with hw0 | ⟨u, c, hwc⟩
  · subst hw0
    change |Φ x - Φ 0| ≤ _
    have hmv := fanBridge_E_rows_s_asm_3_aux_mv hAW (hΦs.contDiffOn) h1 x (hsub hx)
    have hxn : ‖x‖ ≤ ρ' := by
      have := Metric.mem_ball.1 hx; rw [dist_zero_right] at this; exact this.le
    calc |Φ x - Φ 0| ≤ 2 * (A 1 * W p) * ‖x‖ := hmv
      _ ≤ 2 * (A 1 * W p) * ρ' := mul_le_mul_of_nonneg_left hxn (by positivity)
      _ = (2 * ρ' * A 1 + 0) * W p := by ring
      _ ≤ (2 * ρ' * A 1 + (if k = 0 then 0 else A k)) * W p := by
          exact mul_le_mul_of_nonneg_right (by linarith) (hW0 p)
  · have hwne : w ≠ [] := by rw [hwc]; simp
    rw [fanBridge_E_rows_s_asm_3_aux_iterSubConst Φ (Φ 0) w hwne x]
    have hk1 : 1 ≤ k := by grind
    have hif : (if k = 0 then 0 else A k) = A k := by rw [ite_eq_right (by omega)]
    have h := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hAWk hk' w hw x (hsub hx)
    calc |iteratedPartialDeriv w Φ x| ≤ A k * W p := h
      _ = (0 + A k) * W p := by ring
      _ ≤ (2 * ρ' * A 1 + (if k = 0 then 0 else A k)) * W p := by cas

/-- Arithmetic bound of the double sum of these rows. -/
private theorem fanBridge_E_rows_s_asm_3_aux_sumBoundP (j i : ℕ) (hi : i ≤ j) (A : ℕ → ℝ)
    (hA0 : ∀ k, 0 ≤ A k) {δ₀ δ₁ : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) :
    ∑ _p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
      (2 * (2 * δ₀) * A 1 + (if 0 + q = 0 then 0 else A (0 + q))) * δ₁ ^ q ≤
      4 * ((j : ℝ) + 1) ^ 2 * (∑ k ∈ Finset.range (j + 2), A k) * (δ₀ + δ₁) * (max 1 δ₁) ^ i := by
  set S : ℝ := ∑ k ∈ Finset.range (j + 2), A k with hS
  set m : ℝ := max 1 δ₁
  have hm1 : 1 ≤ m := le_max_left _ _
  have hδm : δ₁ ≤ m := le_max_right _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hA0 k
  have hmi : 1 ≤ m ^ i := one_le_pow₀ hm1
  have hAle : ∀ k < j + 2, A k ≤ S := fun k hk ↦ by
    rw [hS]; exact Finset.single_le_sum (fun k _ ↦ hA0 k) (Finset.mem_range.2 hk)
  have hterm : ∀ q ∈ Finset.range (i + 1),
      (2 * (2 * δ₀) * A 1 + (if 0 + q = 0 then 0 else A (0 + q))) * δ₁ ^ q ≤
      4 * S * (δ₀ + δ₁) * m ^ i := by
    intro q hq
    have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hA1 := hAle 1 (by omega)
    have hδqm : δ₁ ^ q ≤ m ^ i := (pow_le_pow_left₀ hδ₁ hδm q).trans (pow_le_pow_right₀ hm1 hqi)
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0
      simp only [add_zero, ite_true, pow_zero, mul_one]
      nlinarith [hA0 1, mul_nonneg (mul_nonneg hδ₀ (hA0 1)) (sub_nonneg.2 hmi), mul_nonneg hS0 hδ₁,
          mul_nonneg (mul_nonneg hS0 hδ₁) (sub_nonneg.2 hmi),
        mul_nonneg hδ₀ (sub_nonneg.2 hA1)]
    · have hif : (if 0 + q = 0 then 0 else A (0 + q)) =
          A q := by rw [ite_eq_right (by omega), zero_add]
      rw [hif]
      have hAq := hAle q (by omega)
      have hδq : δ₁ ^ q ≤ δ₁ * m ^ i := by
        have : δ₁ ^ (q - 1) ≤ m ^ i :=
          (pow_le_pow_left₀ hδ₁ hδm _).trans (pow_le_pow_right₀ hm1 (by omega))
        calc δ₁ ^ q = δ₁ * δ₁ ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
          _ ≤ δ₁ * m ^ i := mul_le_mul_of_nonneg_left this hδ₁
      calc (2 * (2 * δ₀) * A 1 + A q) * δ₁ ^ q = 4 * δ₀ * A 1 * δ₁ ^ q + A q * δ₁ ^ q := by ring
        _ ≤ 4 * δ₀ * A 1 * m ^ i + A q * (δ₁ * m ^ i) :=
          add_le_add (mul_le_mul_of_nonneg_left hδqm (by have := hA0 1; positivity))
            (mul_le_mul_of_nonneg_left hδq (hA0 q))
        _ ≤ 4 * δ₀ * S * m ^ i + S * (δ₁ * m ^ i) := by
            have h0 : 0 ≤ m ^ i := by positivity
            nlinarith [hA0 1, hA0 q, mul_nonneg (mul_nonneg hδ₀ (sub_nonneg.2 hA1)) h0,
                mul_nonneg (mul_nonneg hδ₁ (sub_nonneg.2 hAq)) h0]
        _ ≤ 4 * S * (δ₀ + δ₁) * m ^ i := by
            have h0 : 0 ≤ m ^ i := by positivity
            nlinarith [mul_nonneg (mul_nonneg hS0 hδ₁) h0]
  have hij : (i : ℝ) ≤ j := by exact_mod_cast hi
  have hi1 : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by linarith
  calc ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
        (2 * (2 * δ₀) * A 1 + (if 0 + q = 0 then 0 else A (0 + q))) * δ₁ ^ q
      ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), 4 * S * (δ₀ + δ₁) * m ^ i :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum hterm
    _ = ((i : ℝ) + 1) * (((i : ℝ) + 1) * (4 * S * (δ₀ + δ₁) * m ^ i)) := by
      simp [Finset.sum_const, Finset.card_range]
    _ ≤ ((j : ℝ) + 1) * (((j : ℝ) + 1) * (4 * S * (δ₀ + δ₁) * m ^ i)) := by
        have h4 : 0 ≤ 4 * S * (δ₀ + δ₁) * m ^ i := by positivity
        exact mul_le_mul hi1 (mul_le_mul_of_nonneg_right hi1 h4) (by positivity) (by positivity)
    _ = 4 * ((j : ℝ) + 1) ^ 2 * S * (δ₀ + δ₁) * m ^ i := by ring

/-- Rows of `f(s, d(s)) - f(s, 0)` along a small displacement `d`. -/
theorem fanBridge_E_rows_s_asm_3_aux_E1p (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (d : ℝ → R2) (Rv : ℝ), 0 < Rv →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ univ) → ContDiffOn ℝ ∞ d (Icc a b) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W →
    ∀ (A : ℕ → ℝ), (∀ k, 0 ≤ A k) →
    (∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) Rv) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤ ENNReal.ofReal (A k * W p)) →
    ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → 2 * δ₀ < Rv → 0 ≤ δ₁ →
    (∀ t ∈ Icc a b, ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) t‖ ≤ δ₁ * W l) →
    ContDiffOn ℝ ∞ (fun s ↦ f s (d s) - f s 0) (Icc a b) ∧
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ f s (d s) - f s 0) (Icc a b) t| ≤
        C * (max 1 Kw) ^ i * (max 1 δ₁) ^ (2 * i) * (∑ k ∈ Finset.range (j + 2), A k) *
          (δ₀ + δ₁) * W i := by
  obtain ⟨CT, hCT0, hT⟩ := fanBridge_E_rows_s_for_3_aux_rowTransportW j 0
  refine ⟨CT * (4 * ((j : ℝ) + 1) ^ 2), by positivity, ?_⟩
  intro a b hab f d Rv _ hf hd Kw W hW A hA0 hrows δ₀ δ₁ hδ₀ hδR hδ₁ hd0 hdrows
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  have hmaps : MapsTo (fun s ↦ ((s, d s) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ (univ : Set R2)) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hγ : ContDiffOn ℝ ∞ (fun s ↦ ((s, d s) : ℝ × R2)) (Icc a b) := contDiffOn_id.prodMk hd
  have hcomp : ContDiffOn ℝ ∞ (fun s ↦ f s (d s)) (Icc a b) := hf.comp hγ hmaps
  have h0 : ContDiffOn ℝ ∞ (fun s ↦ f s 0) (Icc a b) := Layer.timeRows_mul_fun_aux_tslice hab f hf 0
  refine ⟨hcomp.sub h0, fun i hi t ht ↦ ?_⟩
  set V : Set R2 := Metric.ball (0 : R2) (2 * δ₀)
  set W' : Set R2 := Metric.ball (0 : R2) (δ₀ / 2) with hWdef
  have hV : IsOpen V := Metric.isOpen_ball
  have hW' : IsOpen W' := Metric.isOpen_ball
  have hWV : ∀ s ∈ Icc a b, ∀ x ∈ W', x + d s ∈ V := by
    intro s hs x hx
    have hx' : ‖x‖ < δ₀ / 2 := by rw [hWdef] at hx; simpa [dist_zero_right] using hx
    have h1 : ‖x + d s‖ ≤ ‖x‖ + ‖d s‖ := norm_add_le _ _
    have h2 := hd0 s hs
    change x + d s ∈ Metric.ball (0 : R2) (2 * δ₀)
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2 - f z.1 0) (Icc a b ×ˢ V) := by
    have h0j : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 0) (Icc a b ×ˢ (univ : Set R2)) :=
      h0.comp contDiffOn_fst fun z hz ↦ (Set.mem_prod.1 hz).1
    exact (hf.sub h0j).mono (Set.prod_mono le_rfl (subset_univ _))
  have hgrows := fanBridge_E_rows_s_asm_3_aux_gRows hab f hf (ρ' := 2 * δ₀) (by positivity)
      hδR.le hA0 hW0 hrows
  have hA'0 : ∀ _ k : ℕ, 0 ≤ 2 * (2 * δ₀) * A 1 + (if k = 0 then 0 else A k) := by
    intro _ k
    have := hA0 1; have := hA0 k
    have : 0 ≤ (if k = 0 then 0 else A k) := by by_cases hk : k = 0 <;> simp [hk, hA0]
    positivity
  have hrows' : ∀ p ≤ j, ∀ k ≤ 0 + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x - f s 0) (Icc a b) t) ≤
        ENNReal.ofReal ((2 * (2 * δ₀) * A 1 + (if k = 0 then 0 else A k)) * W p) :=
    fun p hp k hk t' ht' ↦ hgrows p hp k (by omega) t' ht'
  have h := hT hab (fun s x ↦ f s x - f s 0) d V W' hV hW' hWV hg hd Kw W hW
    (fun _ k ↦ 2 * (2 * δ₀) * A 1 + (if k = 0 then 0 else A k)) hA'0 hrows' δ₁ hδ₁ hdrows i
      hi 0 le_rfl t ht
  have h0W : (0 : R2) ∈ W' := by
    change (0 : R2) ∈ Metric.ball (0 : R2) (δ₀ / 2)
    rw [Metric.mem_ball, dist_self]; positivity
  have hsum := fanBridge_E_rows_s_asm_3_aux_sumBoundP j i hi A hA0 hδ₀.le hδ₁
  have hnn : 0 ≤ CT * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
      (2 * (2 * δ₀) * A 1 + (if 0 + q = 0 then 0 else A (0 + q))) * δ₁ ^ q) * (max 1 δ₁) ^ i *
        (max 1 Kw) ^ i * W i := by
    have := hW0 i
    have : 0 ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
        (2 * (2 * δ₀) * A 1 + (if 0 + q = 0 then 0 else A (0 + q))) * δ₁ ^ q :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
        mul_nonneg (hA'0 p (0 + q)) (pow_nonneg hδ₁ _)
    positivity
  have hpt := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hnn h [] (by simp) 0 h0W
  have hfun : (fun s ↦ f s (0 + d s) - f s 0) = fun s ↦ f s (d s) - f s 0 := by
    funext s; rw [zero_add]
  simp only [iteratedPartialDeriv_word] at hpt
  rw [hfun] at hpt
  refine hpt.trans ?_
  have hKw : 0 ≤ (max 1 Kw) ^ i := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hm0 : 0 ≤ (max 1 δ₁) ^ i := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  calc CT * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1),
        (2 * (2 * δ₀) * A 1 + (if 0 + q = 0 then 0 else A (0 + q))) * δ₁ ^ q) * (max 1 δ₁) ^ i *
          (max 1 Kw) ^ i * W i
      ≤ CT * (4 * ((j : ℝ) + 1) ^ 2 * (∑ k ∈ Finset.range (j + 2), A k) *
        (δ₀ + δ₁) * (max 1 δ₁) ^ i) *
          (max 1 δ₁) ^ i * (max 1 Kw) ^ i * W i := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum hCT0) hm0) hKw) (hW0 i)
    _ = CT * (4 * ((j : ℝ) + 1) ^ 2) * (max 1 Kw) ^ i * (max 1 δ₁) ^ (2 * i) *
        (∑ k ∈ Finset.range (j + 2), A k) *
          (δ₀ + δ₁) * W i := by ring

end SolutionConstruction
end Ring
end EulerBlowup
