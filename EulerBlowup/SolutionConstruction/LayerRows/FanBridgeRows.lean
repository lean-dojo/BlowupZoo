/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.SlabRows
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.Brackets

public import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.LayerGradients
public import EulerBlowup.SolutionConstruction.FanRing.Identity.ClosedForm

/-!
# Layer rows for the fan bridge

The weighted rows of the swirl and velocity gradient differences of each layer
(`fanBridge_E_rows_s_asm_7_aux_perLayerThN`, `fanBridge_E_rows_s_asm_7_aux_perLayerN`) give the
rows of the entries of `MgradLayers` and `MgradG` used by `fanBridge_E_rows`
(`fanBridge_E_rows_s_asm_7_aux_entryRowsN`, `fanBridge_E_rows_s_asm_7_aux_entryRowsGN`). Shifting a
cut-off layer by its node offset keeps it jointly smooth, and one bound covers all time derivatives
of the centre up to order `n + 1` (`fanBridge_E_rows_s_asm_7_aux_xcTab`). `MgradG` has weighted
rows of size `C ψ₀² A_grad` (`fanBridge_E_rows_s_asm_6_aux_conj3`). The slab rows of a switched-on
field are in `EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.SlabRows`, and the rows
of the layer gradient differences and the tables of entries in
`EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.LayerGradients`.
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

/-- `L^p W p` is submultiplicative when `W` is. -/
private theorem fanBridge_E_rows_s_asm_3_aux_subMultPow {K : ℝ} {W : ℕ → ℝ}
    (hW : Kit.Weight.SubMult K W)
    (L : ℝ) (hL : 1 ≤ L) :
    Kit.Weight.SubMult K (fun p ↦ L ^ p * W p) := by
  refine ⟨fun p ↦ mul_pos (pow_pos (by linarith) p) (hW.pos p), fun a c ↦ ?_⟩
  have h := hW.mul_le a c
  have hLp : 0 ≤ L ^ (a + c) := pow_nonneg (by linarith) _
  calc L ^ a * W a * (L ^ c * W c) = L ^ (a + c) * (W a * W c) := by rw [pow_add]; ring
    _ ≤ L ^ (a + c) * (K * W (a + c)) := mul_le_mul_of_nonneg_left h hLp
    _ = K * (L ^ (a + c) * W (a + c)) := by ring

/-- Shifting a cut-off layer swirl by its node offset keeps it jointly smooth. -/
theorem fanBridge_E_rows_s_asm_7_aux_shiftTh (T : Tower.TowerData g κc Pr) (i : ℕ) {a₀ b₀ : ℝ}
    (hjs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0) (Icc a₀ b₀ ×ˢ univ))
    (hα : ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a₀ b₀)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 (T.nodeRel i z.1 + z.2) else 0)
      (Icc a₀ b₀ ×ˢ univ) := by
  have hφ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel i z.1 + z.2) : ℝ × R2))
      (Icc a₀ b₀ ×ˢ univ) := by
    refine ContDiffOn.prodMk contDiffOn_fst ?_
    exact ((hα.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1)).add contDiffOn_snd
  exact hjs.comp hφ fun z hz ↦ mk_mem_prod (mem_prod.1 hz).1 (mem_univ _)

/-- Shifting a cut-off layer velocity by its node offset keeps it jointly smooth on the ball of
radius `2 R₀`. -/
theorem fanBridge_E_rows_s_asm_7_aux_shiftU (T : Tower.TowerData g κc Pr) (i : ℕ)
    (c : Fin 2) {a₀ b₀ : ℝ}
    (hjs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 z.2 c else 0)
      (Icc a₀ b₀ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
    (hα : ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a₀ b₀))
    (hα6 : ∀ τ ∈ Icc a₀ b₀, ‖T.nodeRel i τ‖ < 1 / 6) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 (T.nodeRel i z.1 + z.2) c else 0)
      (Icc a₀ b₀ ×ˢ Metric.ball (0 : R2) (2 * g.R₀)) := by
  have hφ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel i z.1 + z.2) : ℝ × R2))
      (Icc a₀ b₀ ×ˢ Metric.ball (0 : R2) (2 * g.R₀)) := by
    refine ContDiffOn.prodMk contDiffOn_fst ?_
    exact ((hα.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1)).add contDiffOn_snd
  refine hjs.comp hφ fun z hz ↦ ?_
  obtain ⟨hz1, hz2⟩ := mem_prod.1 hz
  refine mk_mem_prod hz1 ?_
  change -(3 * g.r₀ / 4) < (T.nodeRel i z.1 + z.2) 1
  rw [Metric.mem_ball, dist_zero_right] at hz2
  have h1 : |(T.nodeRel i z.1 + z.2) 1| ≤ ‖T.nodeRel i z.1 + z.2‖ := abs_apply_le_norm _ 1
  have h2 : ‖T.nodeRel i z.1 + z.2‖ < 1 / 6 + 2 * g.R₀ :=
    (norm_add_le _ _).trans_lt (add_lt_add (hα6 z.1 hz1) hz2)
  have h3 := g.R₀_le; have h4 := g.one_le_R₀
  have := neg_abs_le ((T.nodeRel i z.1 + z.2) 1); linarith

/-- Weighted row transport used by the fan bridge. -/
private theorem fanBridge_E_rows_s_asm_7_aux_bridge (j kTop : ℕ) {a b : ℝ} (hab : a < b)
    (F : ℝ → R2 → ℝ) (α : ℝ → R2)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hα : ContDiffOn ℝ ∞ α (Icc a b))
    (Kw : ℝ) (W : ℕ → ℝ) (hW : Kit.Weight.SubMult Kw W)
    (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
      ENNReal.ofReal (A p k * W p))
    (Y : ℝ) (hY : 0 ≤ Y) (hYr : ∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * W l) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 (z.2 + α z.1)) (Icc a b ×ˢ univ) ∧
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (((j : ℝ) + 3) ^ j * (A i k + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q) *
          (max 1 Y) ^ i * (max 1 Kw) ^ i * W i) := by
  refine ⟨?_, ?_⟩
  · have hφ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 + α z.1) : ℝ × R2))
        (Icc a b ×ˢ univ) := by
      refine ContDiffOn.prodMk contDiffOn_fst ?_
      exact contDiffOn_snd.add ((hα.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1))
    exact hF.comp hφ fun z hz ↦ mk_mem_prod (mem_prod.1 hz).1 (mem_univ _)
  · intro i hi k hk t ht
    have hrows' : ∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
        Analysis.cnormOn (univ : Set R2) k (fun x ↦
          iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k * W p) := by
      intro p hp k hk t ht
      rw [Analysis.cnormOn_univ]
      exact hrows p hp k hk t ht
    have h := rowTransportW_ring j kTop hab F α univ univ isOpen_univ isOpen_univ
        (fun s _ x _ ↦ mem_univ _) hF hα Kw W hW A hA0
      hrows' Y hY hYr i hi k hk t ht
    rw [Analysis.cnormOn_univ] at h
    exact h

/-- Weighted rows of the swirl gradient difference of each layer. -/
private theorem fanBridge_E_rows_s_asm_7_aux_perLayerThN (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (i : ℕ) (q : Fin 2) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    T.pl.tIn i ≤ a₀ →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 (T.nodeRel i z.1 + z.2) else 0) (Icc a₀ b₀ ×ˢ univ) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t) ≤
        ENNReal.ofReal (B p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (Ab : ℕ → ℝ), (∀ k, 0 ≤ Ab k) →
    (∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, B p k ≤ Ab k * W p) →
    ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a' b') → ∀ (Yi : ℝ), 0 ≤ Yi →
    (∀ t ∈ Icc a' b', ‖T.nodeRel i t‖ < 1 / 6) →
    (∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l (T.nodeRel i) (Icc a' b') t‖ ≤ Yi * W l) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l d (Icc a' b') t‖ ≤ δ₁ * W l) →
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (T.pl.θL i s) (d s) (e q) -
      fderiv ℝ (T.pl.θL i s) 0 (e q)) (Icc a' b') ∧
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦
          fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q)) (Icc a' b') t| ≤
        C * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab k) *
          (δ₀ + δ₁) * W m := by
  classical
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨CE, hCE0, hE2⟩ := exists_pd_extension_cnorm_le_of_cutoff (n + 1) (2 * n + 3) hr
  obtain ⟨C1, hC10, hL⟩ := fanBridge_E_rows_s_asm_3_aux_E1p (n + 1)
  set Cb : ℝ := (((n + 1 : ℕ) : ℝ) + 3) ^ (n + 1)
  have hCb0 : 0 ≤ Cb := by positivity
  set Cn : ℝ := (1 + ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 3) * ((n : ℝ) + 2)) with hCn
  refine ⟨C1 * (Cb * CE * Cn), by positivity, ?_⟩
  intro T i q a₀ b₀ a' b' h₀ ha hab hb htIn hjs B hB0 hrows Kw W hW Ab hAb0 hBW hαS Yi hYi hα6 hαr d
      hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 hd1
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  have hKw1 : 1 ≤ max 1 Kw := le_max_left _ _
  have hY1 : 1 ≤ max 1 Yi := le_max_left _ _
  obtain ⟨F, hFs, hFeq, hFrows⟩ :=
    hE2 (T.pl.tIn i) (fun s y ↦ T.pl.θL i s (T.nodeRel i s + y)) univ (fun _ ↦ univ) q
        h₀ ha hab hb htIn
    isOpen_univ (subset_univ _) hjs (fun _ _ ↦ subset_rfl) B hB0
    (fun p hp k hk t ht ↦ by rw [Analysis.cnormOn_univ]; exact hrows p hp k (by omega) t ht)
  set α : ℝ → R2 := fun s ↦ -T.nodeRel i s with hαdef
  have hαS' : ContDiffOn ℝ ∞ α (Icc a' b') := hαS.neg
  have hαr' : ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l α (Icc a' b') t‖ ≤ Yi * W l := by
    intro l hl1 hl t ht
    have hfun : α = -T.nodeRel i := rfl
    rw [hfun, iteratedDerivWithin_neg, norm_neg]; exact hαr l hl1 hl t ht
  have hAF0 : ∀ (_ k : ℕ), 0 ≤ CE * Ab (k + 1) := fun _ k ↦ mul_nonneg hCE0 (hAb0 _)
  have hFrowsW : ∀ p ≤ n + 1, ∀ k ≤ n + 2 + (n + 1), ∀ t ∈ Icc a' b',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a' b') t) ≤
        ENNReal.ofReal (CE * Ab (k + 1) * W p) := by
    intro p hp k hk t ht
    refine (hFrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    calc CE * B p (k + 1) ≤ CE * (Ab (k + 1) * W p) := mul_le_mul_of_nonneg_left
          (hBW p hp (k + 1) (by omega)) hCE0
      _ = CE * Ab (k + 1) * W p := by ring
  obtain ⟨hGs, hGrows⟩ := fanBridge_E_rows_s_asm_7_aux_bridge (n + 1) (n + 2) hab F α hFs hαS' Kw W
      hW (fun _ k ↦ CE * Ab (k + 1)) hAF0
    hFrowsW Yi hYi hαr'
  have hGeq : ∀ s ∈ Icc a' b', ∀ x ∈ Metric.ball (0 : R2) (1 / 3), F s (x + α s) =
      pd q (T.pl.θL i s) x := by
    intro s hs x hx
    have hy : x + α s ∈ Metric.ball (0 : R2) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      have hα1 : ‖α s‖ < 1 / 6 := by rw [hαdef]; simp only [norm_neg]; exact hα6 s hs
      calc ‖x + α s‖ ≤ ‖x‖ + ‖α s‖ := norm_add_le _ _
        _ < 1 / 3 + 1 / 6 := add_lt_add hx hα1
        _ = 1 / 2 := by norm_num
    rw [hFeq s hs _ hy]
    change fderiv ℝ (fun y' ↦ T.pl.θL i s (T.nodeRel i s + y')) (x + α s) (e q) =
        fderiv ℝ (T.pl.θL i s) x (e q)
    rw [fderiv_comp_add_left]
    have : T.nodeRel i s + (x + α s) = x := by rw [hαdef]; simp only; abel
    rw [this]
  set S : ℕ → ℝ := fun k ↦ ∑ q' ∈ Finset.range (n + 2), Ab (k + q' + 1)
  have hS0 : ∀ k, 0 ≤ S k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ hAb0 _
  set AG : ℕ → ℝ := fun k ↦ Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) *
      (1 + ((n : ℝ) + 1) ^ 2) * S k with hAG
  have hAG0 : ∀ k, 0 ≤ AG k := fun k ↦ by rw [hAG]; have := hS0 k; positivity
  have hArows : ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Metric.ball (0 : R2) (1 / 3)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s (x + α s)) (Icc a' b') t) ≤
        ENNReal.ofReal (AG k * W p) := by
    intro p hp k hk t ht
    refine (Analysis.cnormOn_mono_set (subset_univ _) _ _).trans ?_
    rw [Analysis.cnormOn_univ]
    refine (hGrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    set X : ℝ := CE * (max 1 Yi) ^ (n + 1) * S k with hX
    have hX0 : 0 ≤ X := by rw [hX]; have := hS0 k; positivity
    have hYpow : ∀ q ≤ n + 1, Yi ^ q ≤ (max 1 Yi) ^ (n + 1) := fun q hq ↦
      (pow_le_pow_left₀ hYi (le_max_right _ _) q).trans (pow_le_pow_right₀ hY1 hq)
    have hAbS : ∀ q' ≤ n + 1, Ab (k + q' + 1) ≤ S k := fun q' hq' ↦
      Finset.single_le_sum (f := fun q' ↦ Ab (k + q' + 1)) (fun _ _ ↦ hAb0 _)
        (Finset.mem_range.2 (by omega))
    have hdiag : CE * Ab (k + 1) ≤ X := by
      have h2 : Ab (k + 1) ≤ S k := by have := hAbS 0 (Nat.zero_le _); simpa using this
      have h3 : (1 : ℝ) ≤ (max 1 Yi) ^ (n + 1) := one_le_pow₀ hY1
      calc CE * Ab (k + 1) ≤ CE * S k := mul_le_mul_of_nonneg_left h2 hCE0
        _ = CE * 1 * S k := by ring
        _ ≤ CE * (max 1 Yi) ^ (n + 1) * S k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCE0) (hS0 k)
        _ = X := by rw [hX]
    have hoff : ∀ p' ∈ Finset.range p, ∀ q ∈ Finset.Icc 1 (p - p'),
        CE * Ab (k + q + 1) * Yi ^ q ≤ X := by
      intro p' _ q hq
      obtain ⟨hq1, hqp⟩ := Finset.mem_Icc.1 hq
      have h3 : Ab (k + q + 1) ≤ S k := hAbS q (by omega)
      calc CE * Ab (k + q + 1) * Yi ^ q ≤ CE * S k * (max 1 Yi) ^ (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hCE0) (hYpow q (by omega)) (pow_nonneg hYi _)
            (by have := hS0 k; positivity)
        _ = X := by rw [hX]; ring
    have hsumoff : ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
        CE * Ab (k + q + 1) * Yi ^ q ≤ ((n : ℝ) + 1) ^ 2 * X := by
      calc ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'), CE * Ab (k + q + 1) * Yi ^ q
          ≤ ∑ p' ∈ Finset.range p, ∑ _ ∈ Finset.Icc 1 (p - p'), X := Finset.sum_le_sum fun p' hp' ↦
            Finset.sum_le_sum fun q hq ↦ hoff p' hp' q hq
        _ ≤ ∑ p' ∈ Finset.range p, ((n : ℝ) + 1) * X := by
            apply Finset.sum_le_sum; intro p' _
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : ((p - p' + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
              have : p - p' + 1 - 1 ≤ n + 1 := by omega
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right this hX0
        _ = (p : ℝ) * (((n : ℝ) + 1) * X) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * X) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hp
        _ = ((n : ℝ) + 1) ^ 2 * X := by ring
    have hinner : CE * Ab (k + 1) + ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
        CE * Ab (k + q + 1) * Yi ^ q ≤
        (1 + ((n : ℝ) + 1) ^ 2) * X := by linarith [hdiag, hsumoff]
    have hrest : (max 1 Yi) ^ p * (max 1 Kw) ^ p ≤ (max 1 Yi) ^ (n + 1) * (max 1 Kw) ^ (n + 1) :=
      mul_le_mul (pow_le_pow_right₀ hY1 hp) (pow_le_pow_right₀ hKw1 hp) (by positivity)
        (by positivity)
    calc Cb * (CE * Ab (k + 1) + ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
          CE * Ab (k + q + 1) * Yi ^ q) *
          (max 1 Yi) ^ p * (max 1 Kw) ^ p * W p
        = Cb * (CE * Ab (k + 1) + ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
          CE * Ab (k + q + 1) * Yi ^ q) *
          ((max 1 Yi) ^ p * (max 1 Kw) ^ p) * W p := by ring
      _ ≤ Cb * ((1 + ((n : ℝ) + 1) ^ 2) * X) *
          ((max 1 Yi) ^ (n + 1) * (max 1 Kw) ^ (n + 1)) * W p := by
          apply mul_le_mul_of_nonneg_right _ (hW0 p)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinner hCb0) hrest (by positivity)
              (by positivity)
      _ = AG k * W p := by rw [hAG, hX]; ring
  have hδ2 : 2 * δ₀ < 1 / 3 := by linarith
  obtain ⟨hsm, hbd⟩ := hL hab (fun s x ↦ F s (x + α s)) d (1 / 3) (by norm_num) hGs hd Kw W hW AG
      hAG0 hArows δ₀ δ₁ hδ₀ hδ2 hδ₁ hd0 hd1
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) (1 / 3) := Metric.mem_ball_self (by norm_num)
  have hdb : ∀ s ∈ Icc a' b', d s ∈ Metric.ball (0 : R2) (1 / 3) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hd0 s hs]
  have hEq : EqOn (fun s ↦ fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q))
      (fun s ↦ F s (d s + α s) - F s (0 + α s)) (Icc a' b') := fun s hs ↦ by
    change fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q) =
        F s (d s + α s) - F s (0 + α s)
    rw [hGeq s hs (d s) (hdb s hs), hGeq s hs 0 h0b]; rfl
  refine ⟨hsm.congr hEq, fun m hm t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEq ht]
  refine (hbd m hm t ht).trans ?_
  have hSle : ∀ k < n + 1 + 2, S k ≤ ((n : ℝ) + 2) * ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
    intro k hk
    calc S k = ∑ q' ∈ Finset.range (n + 2), Ab (k + q' + 1) := rfl
      _ ≤ ∑ q' ∈ Finset.range (n + 2), ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
          apply Finset.sum_le_sum; intro q' hq'
          have hq'' := Finset.mem_range.1 hq'
          exact Finset.single_le_sum (f := Ab) (fun _ _ ↦ hAb0 _) (Finset.mem_range.2 (by omega))
      _ = ((n : ℝ) + 2) * ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsumAG : ∑ k ∈ Finset.range (n + 1 + 2), AG k ≤
      Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) * Cn *
        ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
    calc ∑ k ∈ Finset.range (n + 1 + 2), AG k
        ≤ ∑ k ∈ Finset.range (n + 1 + 2), Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^
          (n + 1) * (1 + ((n : ℝ) + 1) ^ 2) *
            (((n : ℝ) + 2) * ∑ m ∈ Finset.range (2 * n + 5), Ab m) := by
          apply Finset.sum_le_sum; intro k hk
          rw [hAG]; exact mul_le_mul_of_nonneg_left (hSle k (Finset.mem_range.1 hk)) (by positivity)
      _ = Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) * Cn *
          ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
          cas
  have hKwm : (max 1 Kw) ^ m * (max 1 Kw) ^ (n + 1) = (max 1 Kw) ^ (m + (n + 1)) :=
    (pow_add _ _ _).symm
  have hδsum0 : 0 ≤ δ₀ + δ₁ := by linarith
  calc C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 1 + 2), AG k) *
        (δ₀ + δ₁) * W m
      ≤ C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) *
          (Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) * Cn *
            ∑ m ∈ Finset.range (2 * n + 5), Ab m) * (δ₀ + δ₁) * W m := by
        apply mul_le_mul_of_nonneg_right _ (hW0 m)
        apply mul_le_mul_of_nonneg_right _ hδsum0
        exact mul_le_mul_of_nonneg_left hsumAG (by positivity)
    _ = C1 * (Cb * CE * Cn) * ((max 1 Kw) ^ m * (max 1 Kw) ^ (n + 1)) * (max 1 Yi) ^ (2 * (n + 1)) *
        (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab k) * (δ₀ + δ₁) * W m := by ring
    _ = _ := by rw [hKwm]

/-- Weighted rows of the velocity gradient difference of each layer. -/
private theorem fanBridge_E_rows_s_asm_7_aux_perLayerN (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (i : ℕ) (c q : Fin 2) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    T.pl.tIn i ≤ a₀ →
    (∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 (T.nodeRel i z.1 + z.2) c' else 0)
      (Icc a₀ b₀ ×ˢ Metric.ball (0 : R2) (2 * g.R₀))) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t) ≤
          ENNReal.ofReal (B p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (Ab : ℕ → ℝ), (∀ k, 0 ≤ Ab k) →
    (∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, B p k ≤ Ab k * W p) →
    ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a' b') → ∀ (Yi : ℝ), 0 ≤ Yi →
    (∀ t ∈ Icc a' b', ‖T.nodeRel i t‖ < 1 / 6) →
    (∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l (T.nodeRel i) (Icc a' b') t‖ ≤ Yi * W l) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l d (Icc a' b') t‖ ≤ δ₁ * W l) →
    ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e q)) c -
      (fderiv ℝ (T.pl.uL i s) 0 (e q)) c) (Icc a' b') ∧
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e q)) c -
          (fderiv ℝ (T.pl.uL i s) 0 (e q)) c) (Icc a' b') t| ≤
        C * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab k) *
          (δ₀ + δ₁) * W m := by
  classical
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr3 : 3 * (1 / 2 : ℝ) < 2 * g.R₀ := by have := g.one_le_R₀; linarith
  obtain ⟨CE, hCE0, hE2⟩ := exists_pd_extension_cnorm_le_of_cutoff (n + 1) (2 * n + 3) hr
  obtain ⟨C1, hC10, hL⟩ := fanBridge_E_rows_s_asm_3_aux_E5L (n + 1)
  set Cb : ℝ := (((n + 1 : ℕ) : ℝ) + 3) ^ (n + 1)
  have hCb0 : 0 ≤ Cb := by positivity
  set Cn : ℝ := (1 + ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 3) * ((n : ℝ) + 2)) with hCn
  refine ⟨C1 * (Cb * CE * Cn), by positivity, ?_⟩
  intro T i c q a₀ b₀ a' b' h₀ ha hab hb htIn hjs B hB0 hrows Kw W hW Ab hAb0 hBW hαS Yi hYi hα6 hαr
      d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 hd1
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  have hKw1 : 1 ≤ max 1 Kw := le_max_left _ _
  have hY1 : 1 ≤ max 1 Yi := le_max_left _ _
  obtain ⟨F, hFs, hFeq, hFrows⟩ := hE2 (T.pl.tIn i) (fun s y ↦ T.pl.uL i s (T.nodeRel i s + y) c)
    (Metric.ball 0 (2 * g.R₀)) (fun _ ↦ Ring3D.halfPlane (3 * g.r₀ / 4)) q h₀ ha hab hb htIn
      Metric.isOpen_ball
    (Metric.closedBall_subset_ball hr3) (hjs c) (fun _ _ ↦ ball_two_mul_R₀_subset_halfPlane) B hB0
    (fun p hp k hk t ht ↦ hrows p hp k (by omega) t ht)
  set α : ℝ → R2 := fun s ↦ -T.nodeRel i s with hαdef
  have hαS' : ContDiffOn ℝ ∞ α (Icc a' b') := hαS.neg
  have hαr' : ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l α (Icc a' b') t‖ ≤ Yi * W l := by
    intro l hl1 hl t ht
    have hfun : α = -T.nodeRel i := rfl
    rw [hfun, iteratedDerivWithin_neg, norm_neg]; exact hαr l hl1 hl t ht
  have hAF0 : ∀ (_ k : ℕ), 0 ≤ CE * Ab (k + 1) := fun _ k ↦ mul_nonneg hCE0 (hAb0 _)
  have hFrowsW : ∀ p ≤ n + 1, ∀ k ≤ n + 2 + (n + 1), ∀ t ∈ Icc a' b',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a' b') t) ≤
        ENNReal.ofReal (CE * Ab (k + 1) * W p) := by
    intro p hp k hk t ht
    refine (hFrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    calc CE * B p (k + 1) ≤ CE * (Ab (k + 1) * W p) := mul_le_mul_of_nonneg_left
          (hBW p hp (k + 1) (by omega)) hCE0
      _ = CE * Ab (k + 1) * W p := by ring
  obtain ⟨hGs, hGrows⟩ := fanBridge_E_rows_s_asm_7_aux_bridge (n + 1) (n + 2) hab F α hFs hαS' Kw W
      hW (fun _ k ↦ CE * Ab (k + 1)) hAF0
    hFrowsW Yi hYi hαr'
  have hGeq : ∀ s ∈ Icc a' b', ∀ x ∈ Metric.ball (0 : R2) (1 / 3), F s (x + α s) =
      pd q (fun y ↦ T.pl.uL i s y c) x := by
    intro s hs x hx
    have hy : x + α s ∈ Metric.ball (0 : R2) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      have hα1 : ‖α s‖ < 1 / 6 := by rw [hαdef]; simp only [norm_neg]; exact hα6 s hs
      calc ‖x + α s‖ ≤ ‖x‖ + ‖α s‖ := norm_add_le _ _
        _ < 1 / 3 + 1 / 6 := add_lt_add hx hα1
        _ = 1 / 2 := by norm_num
    rw [hFeq s hs _ hy]
    change fderiv ℝ (fun y' ↦ T.pl.uL i s (T.nodeRel i s + y') c) (x + α s) (e q) =
        fderiv ℝ (fun y ↦ T.pl.uL i s y c) x (e q)
    rw [fderiv_comp_add_left (f := fun y ↦ T.pl.uL i s y c)]
    have : T.nodeRel i s + (x + α s) = x := by rw [hαdef]; simp only; abel
    rw [this]
  set S : ℕ → ℝ := fun k ↦ ∑ q' ∈ Finset.range (n + 2), Ab (k + q' + 1)
  have hS0 : ∀ k, 0 ≤ S k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ hAb0 _
  set AG : ℕ → ℝ := fun k ↦ Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) *
      (1 + ((n : ℝ) + 1) ^ 2) * S k with hAG
  have hAG0 : ∀ k, 0 ≤ AG k := fun k ↦ by rw [hAG]; have := hS0 k; positivity
  have hArows : ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s (x + α s)) (Icc a' b') t) ≤
        ENNReal.ofReal (AG k * W p) := by
    intro p hp k hk t ht
    refine (hGrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    set X : ℝ := CE * (max 1 Yi) ^ (n + 1) * S k with hX
    have hX0 : 0 ≤ X := by rw [hX]; have := hS0 k; positivity
    have hYpow : ∀ q ≤ n + 1, Yi ^ q ≤ (max 1 Yi) ^ (n + 1) := fun q hq ↦
      (pow_le_pow_left₀ hYi (le_max_right _ _) q).trans (pow_le_pow_right₀ hY1 hq)
    have hAbS : ∀ q' ≤ n + 1, Ab (k + q' + 1) ≤ S k := fun q' hq' ↦
      Finset.single_le_sum (f := fun q' ↦ Ab (k + q' + 1)) (fun _ _ ↦ hAb0 _)
        (Finset.mem_range.2 (by omega))
    have hdiag : CE * Ab (k + 1) ≤ X := by
      have h2 : Ab (k + 1) ≤ S k := by have := hAbS 0 (Nat.zero_le _); simpa using this
      have h3 : (1 : ℝ) ≤ (max 1 Yi) ^ (n + 1) := one_le_pow₀ hY1
      calc CE * Ab (k + 1) ≤ CE * S k := mul_le_mul_of_nonneg_left h2 hCE0
        _ = CE * 1 * S k := by ring
        _ ≤ CE * (max 1 Yi) ^ (n + 1) * S k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCE0) (hS0 k)
        _ = X := by rw [hX]
    have hoff : ∀ p' ∈ Finset.range p, ∀ q ∈ Finset.Icc 1 (p - p'),
        CE * Ab (k + q + 1) * Yi ^ q ≤ X := by
      intro p' _ q hq
      obtain ⟨hq1, hqp⟩ := Finset.mem_Icc.1 hq
      have h3 : Ab (k + q + 1) ≤ S k := hAbS q (by omega)
      calc CE * Ab (k + q + 1) * Yi ^ q ≤ CE * S k * (max 1 Yi) ^ (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hCE0) (hYpow q (by omega)) (pow_nonneg hYi _)
            (by have := hS0 k; positivity)
        _ = X := by rw [hX]; ring
    have hsumoff : ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
        CE * Ab (k + q + 1) * Yi ^ q ≤ ((n : ℝ) + 1) ^ 2 * X := by
      calc ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'), CE * Ab (k + q + 1) * Yi ^ q
          ≤ ∑ p' ∈ Finset.range p, ∑ _ ∈ Finset.Icc 1 (p - p'), X := Finset.sum_le_sum fun p' hp' ↦
            Finset.sum_le_sum fun q hq ↦ hoff p' hp' q hq
        _ ≤ ∑ p' ∈ Finset.range p, ((n : ℝ) + 1) * X := by
            apply Finset.sum_le_sum; intro p' _
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : ((p - p' + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
              have : p - p' + 1 - 1 ≤ n + 1 := by omega
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right this hX0
        _ = (p : ℝ) * (((n : ℝ) + 1) * X) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * X) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hp
        _ = ((n : ℝ) + 1) ^ 2 * X := by ring
    have hinner : CE * Ab (k + 1) + ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
        CE * Ab (k + q + 1) * Yi ^ q ≤
        (1 + ((n : ℝ) + 1) ^ 2) * X := by linarith [hdiag, hsumoff]
    have hrest : (max 1 Yi) ^ p * (max 1 Kw) ^ p ≤ (max 1 Yi) ^ (n + 1) * (max 1 Kw) ^ (n + 1) :=
      mul_le_mul (pow_le_pow_right₀ hY1 hp) (pow_le_pow_right₀ hKw1 hp) (by positivity)
        (by positivity)
    calc Cb * (CE * Ab (k + 1) + ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
          CE * Ab (k + q + 1) * Yi ^ q) *
          (max 1 Yi) ^ p * (max 1 Kw) ^ p * W p
        = Cb * (CE * Ab (k + 1) + ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
          CE * Ab (k + q + 1) * Yi ^ q) *
          ((max 1 Yi) ^ p * (max 1 Kw) ^ p) * W p := by ring
      _ ≤ Cb * ((1 + ((n : ℝ) + 1) ^ 2) * X) *
          ((max 1 Yi) ^ (n + 1) * (max 1 Kw) ^ (n + 1)) * W p := by
          apply mul_le_mul_of_nonneg_right _ (hW0 p)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinner hCb0) hrest (by positivity)
              (by positivity)
      _ = AG k * W p := by rw [hAG, hX]; ring
  have hballV : Metric.ball (0 : R2) (1 / 2) ⊆ Metric.ball (0 : R2) (2 * g.R₀) :=
    Metric.ball_subset_ball (by have := g.one_le_R₀; linarith)
  have hUd : ∀ s ∈ Icc a' b', ∀ y ∈ Metric.ball (0 : R2) (1 / 3),
      DifferentiableAt ℝ (T.pl.uL i s) y := by
    intro s hs y hy
    have hs₀ : s ∈ Icc a₀ b₀ := ⟨ha.le.trans hs.1, hs.2.trans hb.le⟩
    have hy' : y - T.nodeRel i s ∈ Metric.ball (0 : R2) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      calc ‖y - T.nodeRel i s‖ ≤ ‖y‖ + ‖T.nodeRel i s‖ := norm_sub_le _ _
        _ < 1 / 3 + 1 / 6 := add_lt_add hy (hα6 s hs)
        _ = 1 / 2 := by norm_num
    rw [differentiableAt_euclidean]
    intro c'
    have hcut := hjs c'
    have hab₀ : a₀ < b₀ := by linarith
    have hD :=
      ((EulerBlowup.Kit.fderiv_slice_contDiffOn_open (fun s z ↦
          if T.pl.tIn i ≤ s then T.pl.uL i s (T.nodeRel i s + z) c' else 0) a₀ b₀
      hab₀ _ Metric.isOpen_ball hcut).1 s hs₀ (y - T.nodeRel i s) (hballV hy')).differentiableAt
    have htIns : T.pl.tIn i ≤ s := htIn.trans hs₀.1
    simp only [ite_eq_left htIns] at hD
    have hcomp : (fun x ↦ T.pl.uL i s x c') = (fun z ↦ T.pl.uL i s (T.nodeRel i s + z) c') ∘
        (fun x ↦ x - T.nodeRel i s) := by
      funext x; simp
    rw [hcomp]
    exact hD.comp y (differentiableAt_id.sub_const _)
  have hnd : ContDiffOn ℝ ∞ (fun s ↦ -d s) (Icc a' b') := hd.neg
  have hnd0 : ∀ t ∈ Icc a' b', ‖(fun s ↦ -d s) t‖ ≤ δ₀ := fun t ht ↦ by simpa using hd0 t ht
  have hnd1 : ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l (fun s ↦ -d s) (Icc a' b') t‖ ≤ δ₁ * W l := by
    intro l hl1 hlj t ht
    rw [iteratedDerivWithin_fun_neg, norm_neg]
    exact hd1 l hl1 hlj t ht
  have hδ2 : 2 * δ₀ < 1 / 3 := by linarith
  obtain ⟨hsm, hbd⟩ := hL hab (fun s ↦ T.pl.uL i s) (fun s x ↦ F s (x + α s)) (fun s ↦ -d s) (1 / 3)
      c q (by norm_num) hUd hGs hGeq hnd Kw W hW
    AG hAG0 hArows δ₀ δ₁ hδ₀ hδ2 hδ₁ hnd0 hnd1
  have heq : (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e q)) c - (fderiv ℝ (T.pl.uL i s) 0 (e q)) c) =
      fun s ↦
        -((fderiv ℝ (T.pl.uL i s) 0 (e q)) c - (fderiv ℝ (T.pl.uL i s) (-(-d s)) (e q)) c) := by
    norm_num
  refine ⟨by rw [heq]; exact hsm.neg, fun m hm t ht ↦ ?_⟩
  rw [heq, iteratedDerivWithin_fun_neg, abs_neg]
  refine (hbd m hm t ht).trans ?_
  have hSle : ∀ k < n + 1 + 2, S k ≤ ((n : ℝ) + 2) * ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
    intro k hk
    calc S k = ∑ q' ∈ Finset.range (n + 2), Ab (k + q' + 1) := rfl
      _ ≤ ∑ q' ∈ Finset.range (n + 2), ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
          apply Finset.sum_le_sum; intro q' hq'
          have hq'' := Finset.mem_range.1 hq'
          exact Finset.single_le_sum (f := Ab) (fun _ _ ↦ hAb0 _) (Finset.mem_range.2 (by omega))
      _ = ((n : ℝ) + 2) * ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsumAG : ∑ k ∈ Finset.range (n + 1 + 2), AG k ≤
      Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) * Cn *
        ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
    calc ∑ k ∈ Finset.range (n + 1 + 2), AG k
        ≤ ∑ k ∈ Finset.range (n + 1 + 2), Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^
          (n + 1) * (1 + ((n : ℝ) + 1) ^ 2) *
            (((n : ℝ) + 2) * ∑ m ∈ Finset.range (2 * n + 5), Ab m) := by
          apply Finset.sum_le_sum; intro k hk
          rw [hAG]; exact mul_le_mul_of_nonneg_left (hSle k (Finset.mem_range.1 hk)) (by positivity)
      _ = Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) * Cn *
          ∑ m ∈ Finset.range (2 * n + 5), Ab m := by
          cas
  have hKwm : (max 1 Kw) ^ m * (max 1 Kw) ^ (n + 1) = (max 1 Kw) ^ (m + (n + 1)) :=
    (pow_add _ _ _).symm
  have hδsum0 : 0 ≤ δ₀ + δ₁ := by linarith
  calc C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 1 + 2), AG k) *
        (δ₀ + δ₁) * W m
      ≤ C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) *
          (Cb * CE * (max 1 Yi) ^ (2 * (n + 1)) * (max 1 Kw) ^ (n + 1) * Cn *
            ∑ m ∈ Finset.range (2 * n + 5), Ab m) * (δ₀ + δ₁) * W m := by
        apply mul_le_mul_of_nonneg_right _ (hW0 m)
        apply mul_le_mul_of_nonneg_right _ hδsum0
        exact mul_le_mul_of_nonneg_left hsumAG (by positivity)
    _ = C1 * (Cb * CE * Cn) * ((max 1 Kw) ^ m * (max 1 Kw) ^ (n + 1)) * (max 1 Yi) ^ (2 * (n + 1)) *
        (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab k) * (δ₀ + δ₁) * W m := by ring
    _ = _ := by rw [hKwm]

/-- Rows of the entries of `MgradLayers`. -/
theorem fanBridge_E_rows_s_asm_7_aux_entryRowsN (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (l : ℕ) (i₁ j₁ : Fin 2) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    (∀ t ∈ Icc a' b', g.NodeOK (T.xc t)) →
    T.pl.tIn 0 ≤ 0 →
    (∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn 0 ≤ z.1 then T.pl.uL 0 z.1 z.2 c' else 0)
      (Icc 0 b₀ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) →
    (∀ i ∈ Finset.Ico 1 l, T.pl.tIn i ≤ a₀ ∧
      ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 (T.nodeRel i z.1 + z.2) c' else 0)
        (Icc a₀ b₀ ×ˢ Metric.ball (0 : R2) (2 * g.R₀))) →
    ∀ (B : ℕ → ℕ → ℕ → ℝ), (∀ i p k, 0 ≤ B i p k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i₁ else 0) t) ≤
          ENNReal.ofReal (B 0 p k)) →
    (∀ i ∈ Finset.Ico 1 l, ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) i₁ else 0) t) ≤
          ENNReal.ofReal (B i p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (Ab : ℕ → ℕ → ℝ), (∀ i k, 0 ≤ Ab i k) →
    ∀ (Λ : ℕ → ℝ), (∀ i, 1 ≤ Λ i) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, B 0 p k ≤ Ab 0 k * W p) →
    (∀ i ∈ Finset.Ico 1 l, ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, B i p k ≤ Ab i k * (Λ i ^ p * W p)) →
    ∀ (Ymax : ℝ), 0 ≤ Ymax →
    (∀ i ∈ Finset.Ico 1 l, ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a' b') ∧
      (∀ t ∈ Icc a' b', ‖T.nodeRel i t‖ < 1 / 6) ∧
      ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b',
        ‖iteratedDerivWithin a (T.nodeRel i) (Icc a' b') t‖ ≤ Ymax * W a) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a d (Icc a' b') t‖ ≤ δ₁ * W a) →
    ∀ (E : ℝ → ℝ), (∀ s ∈ Icc a' b', E s =
        ((fderiv ℝ (T.pl.uL 0 s) (d s) (e j₁)) i₁ - (fderiv ℝ (T.pl.uL 0 s) 0 (e j₁)) i₁) +
        ∑ i ∈ Finset.Ico 1 l, ((fderiv ℝ (T.pl.uL i s) (d s) (e j₁)) i₁ -
          (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁)) →
    ContDiffOn ℝ ∞ E (Icc a' b') ∧
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m E (Icc a' b') t| ≤
        C * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (δ₀ + δ₁) * W m *
          ((∑ k ∈ Finset.range (2 * n + 5), Ab 0 k) + ∑ i ∈ Finset.Ico 1 l,
            (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by
  obtain ⟨C₁, hC₁0, hPL⟩ := fanBridge_E_rows_s_asm_3_aux_perLayer (g := g) (κc := κc) (Pr := Pr) n
  obtain ⟨C₂, hC₂0, hPLN⟩ := fanBridge_E_rows_s_asm_7_aux_perLayerN (g := g) (κc := κc) (Pr := Pr) n
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro T l i₁ j₁ a₀ b₀ a' b' h₀ ha₀ hab hb hxc htIn0 hsm0 hsmI B hB0 hrows0 hrowsI Kw W hW Ab hAb0
      Λ hΛ hdom0 hdomI
    Ymax hYmax hα d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 hd1 E hE
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  have ha' : 0 < a' := lt_of_le_of_lt h₀ ha₀
  have hKw1 : 1 ≤ max 1 Kw := le_max_left _ _
  have hY1 : 1 ≤ max 1 Ymax := le_max_left _ _
  obtain ⟨h0C, h0R⟩ := hPL T 0 i₁ j₁ (a₀ := 0)
      (b₀ := b₀) le_rfl ha' hab hb htIn0 hsm0 hxc (B 0) (hB0 0)
    hrows0 Kw W hW (Ab 0) (hAb0 0) hdom0 d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 hd1
  have hI : ∀ i ∈ Finset.Ico 1 l,
      ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e j₁)) i₁ -
        (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁) (Icc a' b') ∧
      ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
        |iteratedDerivWithin m (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e j₁)) i₁ -
            (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁) (Icc a' b') t| ≤
          C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
            (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m) := by
    intro i hi
    obtain ⟨htIna₀, hsm⟩ := hsmI i hi
    obtain ⟨hαS, hα6, hαr⟩ := hα i hi
    have hWi := fanBridge_E_rows_s_asm_3_aux_subMultPow hW (Λ i) (hΛ i)
    have hup : ∀ (Z : ℝ), 0 ≤ Z →
        ∀ (f : ℝ → R2), (∀ a, 1 ≤ a → a ≤ n + 1 →
          ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a f (Icc a' b') t‖ ≤ Z * W a) →
        ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a f (Icc a' b') t‖ ≤
          Z * (Λ i ^ a * W a) := by
      intro Z hZ f hf a ha1 han t ht
      refine (hf a ha1 han t ht).trans ?_
      have h1 : 1 ≤ Λ i ^ a := one_le_pow₀ (hΛ i)
      have h2 : 0 ≤ Z * W a := mul_nonneg hZ (hW0 a)
      nlinarith
    exact hPLN T i i₁ j₁ (a₀ := a₀) (b₀ := b₀) h₀ ha₀ hab hb htIna₀ hsm (B i) (hB0 i)
      (hrowsI i hi) Kw (fun p ↦ Λ i ^ p * W p) hWi (Ab i) (hAb0 i) (hdomI i hi) hαS Ymax hYmax hα6
        (hup Ymax hYmax _ hαr)
      d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 (hup δ₁ hδ₁ d hd1)
  obtain ⟨hSC, hSR⟩ := fanBridge_E_rows_s_asm_3_aux_sumRows (Finset.Ico 1 l) hab (n + 1)
    (fun i s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e j₁)) i₁ - (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁)
      (fun i hi ↦ (hI i hi).1)
    (fun i m ↦ C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) *
      (max 1 δ₁) ^ (2 * m) *
      (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m))
    (fun i hi m hm t ht ↦ (hI i hi).2 m hm t ht)
  have hU : UniqueDiffOn ℝ (Icc a' b') := uniqueDiffOn_Icc hab
  have hEq : EqOn E (fun s ↦
      ((fderiv ℝ (T.pl.uL 0 s) (d s) (e j₁)) i₁ - (fderiv ℝ (T.pl.uL 0 s) 0 (e j₁)) i₁) +
      ∑ i ∈ Finset.Ico 1 l, ((fderiv ℝ (T.pl.uL i s) (d s) (e j₁)) i₁ -
        (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁)) (Icc a' b') :=
    fun s hs ↦ hE s hs
  refine ⟨(h0C.add hSC).congr hEq, fun m hm t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEq ht]
  have h1 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ (fderiv ℝ (T.pl.uL 0 s) (d s) (e j₁)) i₁ -
      (fderiv ℝ (T.pl.uL 0 s) 0 (e j₁)) i₁)
      (Icc a' b') t := (h0C t ht).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ ∑ i ∈ Finset.Ico 1 l,
      ((fderiv ℝ (T.pl.uL i s) (d s) (e j₁)) i₁ - (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁))
        (Icc a' b') t :=
    (hSC t ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_fun_add ht hU h1 h2]
  refine (abs_add_le _ _).trans ?_
  have hb0 := h0R m hm t ht
  have hbS := hSR m hm t ht
  refine (add_le_add hb0 hbS).trans ?_
  set X : ℝ := (C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^
      (2 * m) * (δ₀ + δ₁) * W m with hX
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (n + 4), Ab 0 k := Finset.sum_nonneg fun _ _ ↦ hAb0 _ _
  have hbase : C₁ * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab 0 k) *
      (δ₀ + δ₁) * W m ≤
      X * ∑ k ∈ Finset.range (2 * n + 5), Ab 0 k := by
    have hsub : ∑ k ∈ Finset.range (n + 4), Ab 0 k ≤ ∑ k ∈ Finset.range (2 * n + 5), Ab 0 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show n + 4 ≤ 2 * n + 5 by omega))
        fun _ _ _ ↦ hAb0 _ _
    have hX0 : 0 ≤ X := by rw [hX]; have := hW0 m; positivity
    have h1' : C₁ * (max 1 Kw) ^ m ≤ (C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^
        (2 * (n + 1)) := by
      have hp : (max 1 Kw) ^ m ≤ (max 1 Kw) ^ (m + (n + 1)) := pow_le_pow_right₀ hKw1 (by omega)
      have hy : (1 : ℝ) ≤ (max 1 Ymax) ^ (2 * (n + 1)) := one_le_pow₀ hY1
      calc C₁ * (max 1 Kw) ^ m = C₁ * (max 1 Kw) ^ m * 1 := (mul_one _).symm
        _ ≤ (C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) :=
            mul_le_mul (mul_le_mul (by linarith) hp (by positivity) (by positivity)) hy zero_le_one
              (by positivity)
    calc C₁ * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab 0 k) *
          (δ₀ + δ₁) * W m
        = (C₁ * (max 1 Kw) ^ m) *
          ((max 1 δ₁) ^ (2 * m) * (δ₀ + δ₁) * W m * ∑ k ∈ Finset.range (n + 4), Ab 0 k) := by ring
      _ ≤ ((C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1))) *
            ((max 1 δ₁) ^ (2 * m) * (δ₀ + δ₁) * W m * ∑ k ∈ Finset.range (n + 4), Ab 0 k) :=
          mul_le_mul_of_nonneg_right h1' (by have := hW0 m; positivity)
      _ = X * ∑ k ∈ Finset.range (n + 4), Ab 0 k := by rw [hX]; ring
      _ ≤ X * ∑ k ∈ Finset.range (2 * n + 5), Ab 0 k := mul_le_mul_of_nonneg_left hsub hX0
  have holder : ∀ i : ℕ, C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) *
      (max 1 δ₁) ^ (2 * m) *
        (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m) ≤
      X * ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by
    intro i
    have hSi : 0 ≤ ∑ k ∈ Finset.range (2 * n + 5), Ab i k := Finset.sum_nonneg fun _ _ ↦ hAb0 _ _
    have hΛ0 : 0 ≤ Λ i ^ m := pow_nonneg (zero_le_one.trans (hΛ i)) _
    calc C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m)
        = C₂ * ((max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (δ₀ + δ₁) * W m *
            ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m)) := by ring
      _ ≤ (C₁ + C₂) * ((max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^
          (2 * m) * (δ₀ + δ₁) * W m *
            ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by have := hW0 m; positivity)
      _ = X * ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by rw [hX]; ring
  calc C₁ * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab 0 k) *
        (δ₀ + δ₁) * W m +
        ∑ i ∈ Finset.Ico 1 l, C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) *
          (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m)
      ≤ X * (∑ k ∈ Finset.range (2 * n + 5), Ab 0 k) + ∑ i ∈ Finset.Ico 1 l,
        X * ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) :=
        add_le_add hbase (Finset.sum_le_sum fun i _ ↦ holder i)
    _ = X * ((∑ k ∈ Finset.range (2 * n + 5), Ab 0 k) + ∑ i ∈ Finset.Ico 1 l,
        (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by
        rw [← Finset.mul_sum, ← mul_add]
    _ = _ := by rw [hX]

/-- Rows of the entries of `MgradG`. -/
private theorem fanBridge_E_rows_s_asm_7_aux_entryRowsGN (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (l : ℕ) (q : Fin 2) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    T.pl.tIn 0 ≤ 0 →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn 0 ≤ z.1 then T.pl.θL 0 z.1 z.2 else 0)
      (Icc 0 b₀ ×ˢ univ) →
    (∀ i ∈ Finset.Ico 1 l, T.pl.tIn i ≤ a₀ ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 (T.nodeRel i z.1 + z.2) else 0)
        (Icc a₀ b₀ ×ˢ univ)) →
    ∀ (B : ℕ → ℕ → ℕ → ℝ), (∀ i p k, 0 ≤ B i p k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (B 0 p k)) →
    (∀ i ∈ Finset.Ico 1 l, ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t) ≤
        ENNReal.ofReal (B i p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (Ab : ℕ → ℕ → ℝ), (∀ i k, 0 ≤ Ab i k) →
    ∀ (Λ : ℕ → ℝ), (∀ i, 1 ≤ Λ i) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, B 0 p k ≤ Ab 0 k * W p) →
    (∀ i ∈ Finset.Ico 1 l, ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, B i p k ≤ Ab i k * (Λ i ^ p * W p)) →
    ∀ (Ymax : ℝ), 0 ≤ Ymax →
    (∀ i ∈ Finset.Ico 1 l, ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a' b') ∧
      (∀ t ∈ Icc a' b', ‖T.nodeRel i t‖ < 1 / 6) ∧
      ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b',
        ‖iteratedDerivWithin a (T.nodeRel i) (Icc a' b') t‖ ≤ Ymax * W a) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a d (Icc a' b') t‖ ≤ δ₁ * W a) →
    ∀ (Gm : ℝ → ℝ) (AΓ : ℕ → ℝ), ContDiffOn ℝ ∞ Gm (Icc a' b') →
    (∀ m ≤ n + 1, ∀ t ∈ Icc a' b', |iteratedDerivWithin m Gm (Icc a' b') t| ≤ AΓ m) →
    ∀ (E : ℝ → ℝ), (∀ s ∈ Icc a' b', E s = Gm s +
        (fderiv ℝ (T.pl.θL 0 s) (d s) (e q) - fderiv ℝ (T.pl.θL 0 s) 0 (e q)) +
        ∑ i ∈ Finset.Ico 1 l, (fderiv ℝ (T.pl.θL i s) (d s) (e q) -
          fderiv ℝ (T.pl.θL i s) 0 (e q))) →
    ContDiffOn ℝ ∞ E (Icc a' b') ∧
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m E (Icc a' b') t| ≤ AΓ m +
        C * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (δ₀ + δ₁) * W m *
          ((∑ k ∈ Finset.range (2 * n + 5), Ab 0 k) + ∑ i ∈ Finset.Ico 1 l,
            (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by
  obtain ⟨C₁, hC₁0, hPL⟩ := fanBridge_E_rows_s_asm_3_aux_perLayerTh (g := g) (κc := κc) (Pr := Pr) n
  obtain ⟨C₂, hC₂0, hPLN⟩ := fanBridge_E_rows_s_asm_7_aux_perLayerThN (g := g)
      (κc := κc) (Pr := Pr) n
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro T l q a₀ b₀ a' b' h₀ ha₀ hab hb htIn0 hsm0 hsmI B hB0 hrows0 hrowsI Kw W hW Ab hAb0
      Λ hΛ hdom0 hdomI
    Ymax hYmax hα d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 hd1 Gm AΓ hGm hGmR E hE
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  have ha' : 0 < a' := lt_of_le_of_lt h₀ ha₀
  have hKw1 : 1 ≤ max 1 Kw := le_max_left _ _
  have hY1 : 1 ≤ max 1 Ymax := le_max_left _ _
  obtain ⟨h0C, h0R⟩ := hPL T 0 q (a₀ := 0) (b₀ := b₀) le_rfl ha' hab hb htIn0 hsm0 (B 0) (hB0 0)
    hrows0 Kw W hW (Ab 0) (hAb0 0) hdom0 d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 hd1
  have hI : ∀ i ∈ Finset.Ico 1 l,
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (T.pl.θL i s) (d s) (e q) -
        fderiv ℝ (T.pl.θL i s) 0 (e q)) (Icc a' b') ∧
      ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
        |iteratedDerivWithin m (fun s ↦
            fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q)) (Icc a' b') t| ≤
          C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
            (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m) := by
    intro i hi
    obtain ⟨htIna₀, hsm⟩ := hsmI i hi
    obtain ⟨hαS, hα6, hαr⟩ := hα i hi
    have hWi := fanBridge_E_rows_s_asm_3_aux_subMultPow hW (Λ i) (hΛ i)
    have hup : ∀ (Z : ℝ), 0 ≤ Z →
        ∀ (f : ℝ → R2), (∀ a, 1 ≤ a → a ≤ n + 1 →
          ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a f (Icc a' b') t‖ ≤ Z * W a) →
        ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a f (Icc a' b') t‖ ≤
          Z * (Λ i ^ a * W a) := by
      intro Z hZ f hf a ha1 han t ht
      refine (hf a ha1 han t ht).trans ?_
      have h1 : 1 ≤ Λ i ^ a := one_le_pow₀ (hΛ i)
      have h2 : 0 ≤ Z * W a := mul_nonneg hZ (hW0 a)
      nlinarith
    exact hPLN T i q (a₀ := a₀) (b₀ := b₀) h₀ ha₀ hab hb htIna₀ hsm (B i) (hB0 i)
      (hrowsI i hi) Kw (fun p ↦ Λ i ^ p * W p) hWi (Ab i) (hAb0 i) (hdomI i hi) hαS Ymax hYmax hα6
        (hup Ymax hYmax _ hαr)
      d hd δ₀ δ₁ hδ₀ hδ6 hδ₁ hd0 (hup δ₁ hδ₁ d hd1)
  obtain ⟨hSC, hSR⟩ := fanBridge_E_rows_s_asm_3_aux_sumRows (Finset.Ico 1 l) hab (n + 1)
    (fun i s ↦ fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q))
      (fun i hi ↦ (hI i hi).1)
    (fun i m ↦ C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) *
      (max 1 δ₁) ^ (2 * m) *
      (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m))
    (fun i hi m hm t ht ↦ (hI i hi).2 m hm t ht)
  have hU : UniqueDiffOn ℝ (Icc a' b') := uniqueDiffOn_Icc hab
  have hEq : EqOn E (fun s ↦
      Gm s + (fderiv ℝ (T.pl.θL 0 s) (d s) (e q) - fderiv ℝ (T.pl.θL 0 s) 0 (e q)) +
      ∑ i ∈ Finset.Ico 1 l, (fderiv ℝ (T.pl.θL i s) (d s) (e q) -
        fderiv ℝ (T.pl.θL i s) 0 (e q))) (Icc a' b') :=
    fun s hs ↦ hE s hs
  refine ⟨((hGm.add h0C).add hSC).congr hEq, fun m hm t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEq ht]
  have hG1 : ContDiffWithinAt ℝ (m : ℕ) Gm (Icc a' b') t :=
    (hGm t ht).of_le (by exact_mod_cast le_top)
  have h1 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦
      fderiv ℝ (T.pl.θL 0 s) (d s) (e q) - fderiv ℝ (T.pl.θL 0 s) 0 (e q))
      (Icc a' b') t := (h0C t ht).of_le (by exact_mod_cast le_top)
  have h01 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦
      Gm s + (fderiv ℝ (T.pl.θL 0 s) (d s) (e q) - fderiv ℝ (T.pl.θL 0 s) 0 (e q)))
      (Icc a' b') t := hG1.add h1
  have h2 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ ∑ i ∈ Finset.Ico 1 l,
      (fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q))) (Icc a' b') t :=
    (hSC t ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_fun_add ht hU h01 h2, iteratedDerivWithin_fun_add ht hU hG1 h1]
  refine (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add (hGmR m hm t ht) (h0R m hm t ht)))
        (hSR m hm t ht)).trans ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  set X : ℝ := (C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^
      (2 * m) * (δ₀ + δ₁) * W m with hX
  have hbase : C₁ * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab 0 k) *
      (δ₀ + δ₁) * W m ≤
      X * ∑ k ∈ Finset.range (2 * n + 5), Ab 0 k := by
    have hsub : ∑ k ∈ Finset.range (n + 4), Ab 0 k ≤ ∑ k ∈ Finset.range (2 * n + 5), Ab 0 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show n + 4 ≤ 2 * n + 5 by omega))
        fun _ _ _ ↦ hAb0 _ _
    have hX0 : 0 ≤ X := by rw [hX]; have := hW0 m; positivity
    have hS0 : 0 ≤ ∑ k ∈ Finset.range (n + 4), Ab 0 k := Finset.sum_nonneg fun _ _ ↦ hAb0 _ _
    have h1' : C₁ * (max 1 Kw) ^ m ≤ (C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^
        (2 * (n + 1)) := by
      have hp : (max 1 Kw) ^ m ≤ (max 1 Kw) ^ (m + (n + 1)) := pow_le_pow_right₀ hKw1 (by omega)
      have hy : (1 : ℝ) ≤ (max 1 Ymax) ^ (2 * (n + 1)) := one_le_pow₀ hY1
      calc C₁ * (max 1 Kw) ^ m = C₁ * (max 1 Kw) ^ m * 1 := (mul_one _).symm
        _ ≤ (C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) :=
            mul_le_mul (mul_le_mul (by linarith) hp (by positivity) (by positivity)) hy zero_le_one
              (by positivity)
    calc C₁ * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab 0 k) *
          (δ₀ + δ₁) * W m
        = (C₁ * (max 1 Kw) ^ m) *
          ((max 1 δ₁) ^ (2 * m) * (δ₀ + δ₁) * W m * ∑ k ∈ Finset.range (n + 4), Ab 0 k) := by ring
      _ ≤ ((C₁ + C₂) * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1))) *
            ((max 1 δ₁) ^ (2 * m) * (δ₀ + δ₁) * W m * ∑ k ∈ Finset.range (n + 4), Ab 0 k) :=
          mul_le_mul_of_nonneg_right h1' (by have := hW0 m; positivity)
      _ = X * ∑ k ∈ Finset.range (n + 4), Ab 0 k := by rw [hX]; ring
      _ ≤ X * ∑ k ∈ Finset.range (2 * n + 5), Ab 0 k := mul_le_mul_of_nonneg_left hsub hX0
  have holder : ∀ i : ℕ, C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) *
      (max 1 δ₁) ^ (2 * m) *
        (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m) ≤
      X * ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by
    intro i
    have hSi : 0 ≤ ∑ k ∈ Finset.range (2 * n + 5), Ab i k := Finset.sum_nonneg fun _ _ ↦ hAb0 _ _
    have hΛ0 : 0 ≤ Λ i ^ m := pow_nonneg (zero_le_one.trans (hΛ i)) _
    calc C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m)
        = C₂ * ((max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^ (2 * m) *
          (δ₀ + δ₁) * W m *
            ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m)) := by ring
      _ ≤ (C₁ + C₂) * ((max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) * (max 1 δ₁) ^
          (2 * m) * (δ₀ + δ₁) * W m *
            ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by have := hW0 m; positivity)
      _ = X * ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by rw [hX]; ring
  calc C₁ * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab 0 k) *
        (δ₀ + δ₁) * W m +
        ∑ i ∈ Finset.Ico 1 l, C₂ * (max 1 Kw) ^ (m + (n + 1)) * (max 1 Ymax) ^ (2 * (n + 1)) *
          (max 1 δ₁) ^ (2 * m) *
          (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * (δ₀ + δ₁) * (Λ i ^ m * W m)
      ≤ X * (∑ k ∈ Finset.range (2 * n + 5), Ab 0 k) + ∑ i ∈ Finset.Ico 1 l,
        X * ((∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) :=
        add_le_add hbase (Finset.sum_le_sum fun i _ ↦ holder i)
    _ = X * ((∑ k ∈ Finset.range (2 * n + 5), Ab 0 k) + ∑ i ∈ Finset.Ico 1 l,
        (∑ k ∈ Finset.range (2 * n + 5), Ab i k) * Λ i ^ m) := by
        rw [← Finset.mul_sum, ← mul_add]
    _ = _ := by rw [hX]

/-- A scalar family jointly smooth on `[a, b] × V` is differentiable in space at points of `V`. -/
private theorem fanBridge_E_rows_s_asm_7_aux_diffAtS {a b : ℝ} (hab : a < b) {V : Set R2}
    (hV : IsOpen V)
    (θ : ℝ → R2 → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ z.1 z.2) (Icc a b ×ˢ V)) (s : ℝ) (hs : s ∈ Icc a b)
    (y : R2) (hy : y ∈ V) : DifferentiableAt ℝ (θ s) y :=
  ((Kit.fderiv_slice_contDiffOn_open θ a b hab V hV hsm).1 s hs y hy).differentiableAt

/-- Iterated derivatives of the centre within a window agree with those within `[0, ∞)`. -/
private theorem fanBridge_E_rows_s_asm_7_aux_xcRowsWin (T : Tower.TowerData g κc Pr)
    (hxc : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar))
    {a' b' : ℝ} (ha : 0 ≤ a') (hab : a' < b') (hb : b' < T.pl.Tstar) (j : ℕ) (t : ℝ)
    (ht : t ∈ Icc a' b') :
    iteratedDerivWithin j T.xc (Icc a' b') t = iteratedDerivWithin j T.xc (Ici 0) t := by
  have hsub : Icc a' b' ⊆ Ico 0 T.pl.Tstar := fun u hu ↦ ⟨ha.trans hu.1, lt_of_le_of_lt hu.2 hb⟩
  have h1 : iteratedDerivWithin j T.xc (Icc a' b') t =
      iteratedDerivWithin j T.xc (Ico 0 T.pl.Tstar) t := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) (uniqueDiffOn_Ico 0 T.pl.Tstar)
        (hxc.of_le (by exact_mod_cast le_top)) ht]
  have h2 : iteratedDerivWithin j T.xc (Ico 0 T.pl.Tstar) t =
      iteratedDerivWithin j T.xc (Ici 0) t := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_congr_set]
    have htT : t < T.pl.Tstar := lt_of_le_of_lt ht.2 hb
    filter_upwards [Iio_mem_nhds htT] with u hu
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu⟩⟩
  rw [h1, h2]

/-- The background swirl is smooth with bounded `C^k` norms. -/
private theorem fanBridge_E_rows_s_asm_7_aux_gamBarFacts (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (KΓ : ℕ) :
    ContDiff ℝ ∞ T.GamBar ∧ ∃ MΓ : ℝ, 0 ≤ MΓ ∧ ∀ k ≤ KΓ, Analysis.cnorm k T.GamBar ≤
      ENNReal.ofReal MΓ := by
  classical
  obtain ⟨-, -, hsm, -, hcs, -⟩ := Tower.backgroundRowsRing_above_s_unq_3_aux_GamBar g b 0
  have heq : T.GamBar = b.GamBar := hT.base.GamBar_eq
  rw [heq]
  refine ⟨hsm, ∑ k ∈ Finset.range (KΓ + 1), Analysis.cn k b.GamBar, Finset.sum_nonneg fun k _ ↦
      Analysis.cn_nonneg _ _, ?_⟩
  intro k hk
  have hne : Analysis.cnorm k b.GamBar ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hsm k) hcs).ne
  have h1 : Analysis.cnorm k b.GamBar = ENNReal.ofReal (Analysis.cn k b.GamBar) := by
    rw [Analysis.cn, ENNReal.ofReal_toReal hne]
  rw [h1]
  exact ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (f := fun k ↦ Analysis.cn k b.GamBar) (fun k _ ↦ Analysis.cn_nonneg _ _)
    (Finset.mem_range.2 (by omega)))

/-- One bound for all time derivatives of the centre up to order `n + 1`. -/
private theorem fanBridge_E_rows_s_asm_7_aux_xcTab (T : Tower.TowerData g κc Pr) (n : ℕ)
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X := by
  classical
  have h' : ∀ j' : ℕ, ∃ X : ℝ, 0 ≤ X ∧
      (j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X) := by
    intro j'
    by_cases hj : j' ≤ n + 1
    · obtain ⟨X, hX⟩ := hxcRows j' hj
      exact ⟨max X 0, le_max_right _ _, fun _ t ht ↦ (hX t ht).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose Xf hX0 hX using h'
  refine ⟨∑ j' ∈ Finset.range (n + 2), Xf j', Finset.sum_nonneg fun j _ ↦ hX0 j, fun j' hj t ht ↦
      (hX j' hj t ht).trans ?_⟩
  exact Finset.single_le_sum (f := Xf) (fun j _ ↦ hX0 j) (Finset.mem_range.2 (by omega))

/-- Weighted rows of `MgradG` of size `C ψ₀² A_grad`. -/
theorem fanBridge_E_rows_s_asm_6_aux_conj3 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X)
    (Csr : ℝ) (hCsr : 0 ≤ Csr) (hSR : ∀ k, 1 ≤ k → SiteRowsRing Cg T Csr k n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b') := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨-, _, _, -, -, ⟨CU, hU⟩, -, _, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i := by
    intro i hi
    have h := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi).1
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact he1.trans h
  obtain ⟨thr4, Kc9, hKc9, hNring⟩ := hΘ.nring
  obtain ⟨C₁, hC₁0, hERG⟩ := fanBridge_E_rows_s_asm_7_aux_entryRowsGN (g := g)
      (κc := κc) (Pr := Pr) n
  obtain ⟨Kc, hKc1, Lf, B, Ab, _, hAbeq, _, hAb0eq, hrowsI, hrows0, hB0, hAb0, _,
      hΛ1, hLrec, hdom0, hdomI⟩ :=
    fanBridge_E_rows_s_asm_7_aux_tablesG Cr Cg K hK χ₀ hχ T n hsites hbase hN1
  obtain ⟨D₁, hD₁0, δ₁, hδ₁bd, hδ₁N, hD⟩ :=
    fanBridge_E_rows_s_asm_7_aux_disp NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle n Csr hCsr hSR
  have hδf0 : ∀ l, 1 ≤ l → 0 ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l :=
    fun l hl ↦
    add_nonneg (fanBridge_E_rows_s_unq_4_aux_delta0_small NStar Cr Cg K hK χ₀ hχ
      η T hT hΘ hCrle l hl).1 (hδ₁bd l).1
  have hδfN : ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l ≤
        (1 + D₁) * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := by
    intro l hl hn
    have h1 :=
      (fanBridge_E_rows_s_unq_4_aux_delta0_small NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle l hl).2
    have h2 := hδ₁N l hl hn
    nlinarith
  obtain ⟨hΓsm, MΓ, hM0, hΓM⟩ :=
    fanBridge_E_rows_s_asm_7_aux_gamBarFacts NStar Cr Cg K hK χ₀ hχ η T hT
        ((n + 1 + 1) + (n + 1) + 1)
  obtain ⟨X, hX0, hXr⟩ := fanBridge_E_rows_s_asm_7_aux_xcTab T n hxcRows
  obtain ⟨CΓ, hCΓ0, hGB⟩ :=
    fanBridge_E_rows_s_asm_6_aux_gamBarDiffRows (n + 1) (fanBridge_E_rows_s_asm_3_aux_E1p (n + 1))
  have hCX0 : 0 ≤ (1 + X) ^ (n + 1) := pow_nonneg (by linarith) _
  have hAΓ0 : 0 ≤ CΓ * MΓ * (1 + X) ^ (n + 1) := mul_nonneg (mul_nonneg hCΓ0 hM0) hCX0
  set C₁' : ℝ := C₁ * (max 1 CU) ^ (n + 1) * (max 1 D₁) ^ (2 * (n + 1)) with hC₁'
  have hC₁'0 : 0 ≤ C₁' := by rw [hC₁']; positivity
  obtain ⟨Cfin, hCfin0, hBB⟩ :=
    fanBridge_E_rows_s_unq_4_aux_bracketBoundAG25 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore
        n Kc hKc1 Lf Ab
    (fun i hi ↦ (hLrec i hi).2.1) hAbeq hAb0eq hAb0 C₁' CU D₁
      (CΓ * MΓ * (1 + X) ^ (n + 1)) hC₁'0 hAΓ0
    _ (1 + D₁) (by linarith) hδf0 hδfN
  refine ⟨Cfin, hCfin0, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l hl1 hlk
  have hlk1 : l ≤ k + 1 := Nat.le_succ_of_le hlk
  obtain ⟨ha0, hTst, _, htIn0, -, hsmI, -, hW1⟩ :=
    fanBridge_E_rows_s_asm_7_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle k hk lam
      hlam hka hbk l hlk1
  obtain ⟨hdC, hd0, hδ0pos, hδ0lt, hdrows⟩ :=
    hD k hk lam hlam a' b' hka hab hbk l hl1 hlk1 (fun h ↦ absurd h (by omega))
  have hδ₁0 : 0 ≤ δ₁ l := (hδ₁bd l).1
  have hδ₁D : δ₁ l ≤ D₁ := (hδ₁bd l).2
  have hT1 : 0 < T.pl.t (k + 1) := ha0.trans (hab.trans hbk)
  have hsmT0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn 0 ≤ z.1 then T.pl.θL 0 z.1 z.2 else 0)
      (Icc 0 (T.pl.t (k + 1)) ×ˢ univ) := by
    have h := (fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 1)) hT1 hTst).1
    refine h.congr fun z hz ↦ ?_
    have hz1 : 0 ≤ z.1 := (mem_prod.1 hz).1.1
    simp only [ite_eq_left (htIn0.trans hz1)]
  have hsmTI : ∀ i ∈ Finset.Ico 1 l, 0 ≤ T.pl.tIn i ∧ T.pl.tIn i < a' ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0)
        (Icc (T.pl.tIn i) (T.pl.t (k + 1)) ×ˢ univ) := by
    intro i hi
    obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
    obtain ⟨hti0, htia, -⟩ := hsmI i hi
    have h := (fanBridge_layer_cut NStar Cr Cg thr4 Kc9 hKc9 hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
      T hT hΘ i hi1 (k + 1) (by omega) (by omega)).1
    exact ⟨hti0, htia, h.mono (prod_mono Icc_subset_Iic_self le_rfl)⟩
  have hGP := fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc9 hKc9 hNring hΘ.cg
    hΘ.cutR k hk l hl1 hlk
  have htInl : T.pl.tIn l ≤ a' := (hGP.2.2.2.2.2.2.2.2.1.le.trans hka.le)
  have hA : T.pl.Aflat l / 2 ≤ T.pl.Agrad l a' :=
    (hGP.2.2.2.2.2.1 a' ⟨htInl, (hab.trans hbk).le⟩ (hGP.2.2.2.2.2.2.2.2.2.1.trans hka.le)).1
  have hdiffT : ∀ s ∈ Icc a' b', (∀ i < l, DifferentiableAt ℝ (T.pl.θL i s) 0) ∧
      (∀ i < l, DifferentiableAt ℝ (T.pl.θL i s) (T.nodeRel l s)) := by
    intro s hs
    have key : ∀ i < l, ∀ y : R2, DifferentiableAt ℝ (T.pl.θL i s) y := by
      intro i hil y
      by_cases hi0 : i = 0
      · subst hi0
        have hs' : s ∈ Icc (0 : ℝ) (T.pl.t (k + 1)) := ⟨ha0.le.trans hs.1, hs.2.trans hbk.le⟩
        have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
            (fun s y ↦ if T.pl.tIn 0 ≤ s then T.pl.θL 0 s y else 0) z.1 z.2)
            (Icc 0 (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) := hsmT0
        have hcut : (fun y ↦ if T.pl.tIn 0 ≤ s then T.pl.θL 0 s y else 0) = T.pl.θL 0 s := by
          funext y; rw [ite_eq_left (htIn0.trans hs'.1)]
        have hA := fanBridge_E_rows_s_asm_7_aux_diffAtS hT1 isOpen_univ (fun s y ↦
            if T.pl.tIn 0 ≤ s then T.pl.θL 0 s y else 0) hsm s hs' y (mem_univ _)
        rwa [hcut] at hA
      · have hi : i ∈ Finset.Ico 1 l := Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hi0, hil⟩
        obtain ⟨_, htia, hsmi⟩ := hsmTI i hi
        have htis : T.pl.tIn i < T.pl.t (k + 1) := htia.trans (hab.trans hbk)
        have hs' : s ∈ Icc (T.pl.tIn i) (T.pl.t (k + 1)) := ⟨htia.le.trans hs.1, hs.2.trans hbk.le⟩
        have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
            (fun s y ↦ if T.pl.tIn i ≤ s then T.pl.θL i s y else 0) z.1 z.2)
            (Icc (T.pl.tIn i) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) := hsmi
        have hcut : (fun y ↦ if T.pl.tIn i ≤ s then T.pl.θL i s y else 0) = T.pl.θL i s := by
          funext y; rw [ite_eq_left hs'.1]
        have hA := fanBridge_E_rows_s_asm_7_aux_diffAtS htis isOpen_univ (fun s y ↦
            if T.pl.tIn i ≤ s then T.pl.θL i s y else 0) hsm s hs' y (mem_univ _)
        rwa [hcut] at hA
    exact ⟨fun i hi ↦ key i hi _, fun i hi ↦ key i hi _⟩
  have hxcW : ContDiffOn ℝ ∞ T.xc (Icc a' b') := (hxc k).mono (Icc_subset_Icc ha0.le hbk.le)
  have hxcr : ∀ l', 1 ≤ l' → l' ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l' T.xc (Icc a' b') t‖ ≤ X := by
    intro l' _ hl' t ht
    rw [fanBridge_E_rows_s_asm_7_aux_xcRowsWin T hΘ.xc ha0.le hab (hbk.trans hTst) l' t ht]
    exact hXr l' hl' t ⟨ha0.le.trans ht.1, (ht.2.trans_lt hbk).trans hTst⟩
  have hXW : ∀ p ≤ n + 1, (1 + X) ^ p ≤ (1 + X) ^ (n + 1) * T.pl.Ufan lam k p := by
    intro p hp
    calc (1 + X) ^ p ≤ (1 + X) ^ (n + 1) := pow_le_pow_right₀ (by linarith) hp
      _ = (1 + X) ^ (n + 1) * 1 := (mul_one _).symm
      _ ≤ (1 + X) ^ (n + 1) * T.pl.Ufan lam k p := mul_le_mul_of_nonneg_left (hW1 p) hCX0
  have main : ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e q) (MgradG T l s)) (Icc a' b') ∧
      ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
        |iteratedDerivWithin m (fun s ↦ inner ℝ (e q) (MgradG T l s)) (Icc a' b') t| ≤
          CΓ * MΓ * ((1 + X) ^ (n + 1)) * (max 1 CU) ^ m * (max 1 (δ₁ l)) ^ (2 * m) *
            (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) * T.pl.Ufan lam k m +
          C₁ * (max 1 CU) ^ (m + (n + 1)) * (max 1 D₁) ^ (2 * (n + 1)) * (max 1 (δ₁ l)) ^ (2 * m) *
            (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) * T.pl.Ufan lam k m *
            ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
              (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m) := by
    intro q
    have ha₀0 : 0 ≤ (T.pl.t k + a') / 2 := by
      have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; linarith
    have ha₀a : (T.pl.t k + a') / 2 < a' := by linarith
    have ha₀k : T.pl.t k < (T.pl.t k + a') / 2 := by linarith
    have hb₀b : b' < (b' + T.pl.t (k + 1)) / 2 := by linarith
    have hb₀k : (b' + T.pl.t (k + 1)) / 2 < T.pl.t (k + 1) := by linarith
    have hsmT0' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn 0 ≤ z.1 then T.pl.θL 0 z.1 z.2 else 0)
        (Icc 0 ((b' + T.pl.t (k + 1)) / 2) ×ˢ univ) :=
          hsmT0.mono (Set.prod_mono (Icc_subset_Icc le_rfl hb₀k.le) subset_rfl)
    have hsmTI' : ∀ i ∈ Finset.Ico 1 l, T.pl.tIn i ≤ (T.pl.t k + a') / 2 ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 (T.nodeRel i z.1 + z.2) else 0)
          (Icc ((T.pl.t k + a') / 2) ((b' + T.pl.t (k + 1)) / 2) ×ˢ univ) := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
      obtain ⟨_, _, hsmi⟩ := hsmTI i hi
      have htik : T.pl.tIn i ≤ T.pl.t k := by
        rw [show T.pl.tIn i = T.pl.t (i - 1) from rfl]; exact hSF.t_strictMono.monotone (by omega)
      obtain ⟨hαC, -, -, -, -⟩ :=
        hD k hk lam hlam _ _ ha₀k (ha₀a.trans (hab.trans hb₀b)) hb₀k i hi1 (by omega)
            (fun h ↦ absurd h (by omega))
      exact ⟨htik.trans ha₀k.le, fanBridge_E_rows_s_asm_7_aux_shiftTh T i
        (hsmi.mono (Set.prod_mono (Icc_subset_Icc (htik.trans ha₀k.le) hb₀k.le) subset_rfl)) hαC⟩
    have hαI : ∀ i ∈ Finset.Ico 1 l, ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a' b') ∧
        (∀ t ∈ Icc a' b', ‖T.nodeRel i t‖ < 1 / 6) ∧
        ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b',
          ‖iteratedDerivWithin a (T.nodeRel i) (Icc a' b') t‖ ≤ D₁ * T.pl.Ufan lam k a := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
      obtain ⟨hαC, hα0, -, hαlt, hαr⟩ :=
        hD k hk lam hlam a' b' hka hab hbk i hi1 (by omega) (fun h ↦ absurd h (by omega))
      refine ⟨hαC, fun t ht ↦ (hα0 t ht).trans_lt hαlt, fun a ha1 han t ht ↦
          (hαr a ha1 han t ht).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (hδ₁bd i).2 (zero_le_one.trans (hW1 a))
    have hG := hGB T.GamBar hΓsm MΓ hM0 hΓM hab T.xc hxcW X hX0 hxcr CU (fun m ↦ T.pl.Ufan lam k m)
        (hU lam k hlam)
      ((1 + X) ^ (n + 1)) hCX0 hXW (T.nodeRel l) hdC _ (δ₁ l) hδ0pos hδ₁0 hd0 hdrows q
    refine hERG T l q ha₀0 ha₀a hab hb₀b htIn0 hsmT0' hsmTI' B hB0 ?_ ?_ CU
        (fun m ↦ T.pl.Ufan lam k m) (hU lam k hlam) Ab hAb0
      (fun i ↦ max (Lf i) 1) hΛ1 ?_ ?_ D₁ hD₁0 hαI (T.nodeRel l) hdC _ (δ₁ l) hδ0pos hδ0lt hδ₁0 hd0
        hdrows _ _ hG.1 hG.2 _ ?_
    · intro p hp k' hk' t ht
      exact hrows0 p hp k' hk' t ⟨ha0.le.trans ht.1, (ht.2.trans_lt hbk).trans hTst⟩
    · intro i hi p hp k' hk' t ht
      obtain ⟨hi1, -⟩ := Finset.mem_Ico.1 hi
      exact hrowsI i hi1 p hp k' hk' t ⟨ha0.le.trans ht.1, (ht.2.trans_lt hbk).trans hTst⟩
          ((hsmTI i hi).2.1.trans_le ht.1)
    · intro p hp k' hk'; exact hdom0 p hp k' hk' _ (hW1 p)
    · intro i hi p hp k' hk'
      obtain ⟨hi1, -⟩ := Finset.mem_Ico.1 hi
      exact hdomI i hi1 p hp k' hk' _ (hW1 p)
    · intro s hs
      have hinner : ∀ v : R2, inner ℝ (e q) v = v q := fun v ↦ by
        simp [e, EuclideanSpace.inner_single_left]
      have hs0 : 0 ≤ s := ha0.le.trans hs.1
      have hsT : s < T.pl.Tstar := (hs.2.trans_lt hbk).trans hTst
      have hΓd : DifferentiableAt ℝ (T.GamBarS s) (T.nodeRel l s) := by
        change DifferentiableAt ℝ (fun x ↦ T.GamBar (T.xc s + x)) (T.nodeRel l s)
        exact ((hΓsm.differentiable (by simp)).differentiableAt).comp _
            (differentiableAt_id.const_add _)
      have hsplit := fanBridge_E_rows_s_asm_6_aux_MgradG_split T l hl1 s (htInl.trans hs.1)
          (hcore s hs0 hsT) hΓd
        (hdiffT s hs).1 (hdiffT s hs).2 q
      have hGS : ∀ y : R2, pd q (T.GamBarS s) y = pd q T.GamBar (T.xc s + y) := by
        intro y
        change fderiv ℝ (fun x ↦ T.GamBar (T.xc s + x)) y (e q) =
            fderiv ℝ T.GamBar (T.xc s + y) (e q)
        rw [fderiv_comp_add_left]
      rw [hinner]
      change (MgradG T l s) q = _
      unfold MgradG
      rw [hsplit, hGS, hGS, add_zero]
      rfl
  refine ⟨?_, fun i₁ ↦ ?_⟩
  · have h2 : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ (MgradG T l s) q) (Icc a' b') := by
      intro q
      have hinner : ∀ v : R2, inner ℝ (e q) v = v q := fun v ↦ by
        simp [e, EuclideanSpace.inner_single_left]
      exact (main q).1.congr fun s _ ↦ (hinner _).symm
    exact contDiffOn_euclidean.2 h2
  · intro m hm t ht
    refine ((main i₁).2 m hm t ht).trans ?_
    have hM1 : 1 ≤ max 1 D₁ := le_max_left _ _
    have hmaxδ : max 1 (δ₁ l) ≤ max 1 D₁ := max_le_max le_rfl hδ₁D
    have hpowδ : (max 1 (δ₁ l)) ^ (2 * m) ≤ (max 1 D₁) ^ (2 * m) :=
      pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hmaxδ _
    have hW0 : 0 ≤ T.pl.Ufan lam k m := zero_le_one.trans (hW1 m)
    have hbr0 : 0 ≤ (∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
        (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ hAb0 _ _)
        (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hAb0 _ _)
          (pow_nonneg (zero_le_one.trans (hΛ1 i)) _))
    have hKm0 : 0 ≤ (max 1 CU) ^ m := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have hδ00 : 0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l :=
      add_nonneg hδ0pos.le hδ₁0
    have hδsum : T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l ≤
        T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l := le_rfl
    have hB := hBB k hk l hl1 hlk m hm a' hA
    have hinner0 : 0 ≤ CΓ * MΓ * (1 + X) ^ (n + 1) + C₁' *
        ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
          (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m) :=
      add_nonneg hAΓ0 (mul_nonneg hC₁'0 hbr0)
    have hsplit : C₁ * (max 1 CU) ^ (m + (n + 1)) * (max 1 D₁) ^ (2 * (n + 1)) =
        C₁' * (max 1 CU) ^ m := by rw [hC₁', pow_add]; ring
    have hPD : 0 ≤ (max 1 D₁) ^ (2 * m) := pow_nonneg (zero_le_one.trans hM1) _
    calc CΓ * MΓ * ((1 + X) ^ (n + 1)) * (max 1 CU) ^ m * (max 1 (δ₁ l)) ^ (2 * m) *
          (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) * T.pl.Ufan lam k m +
          C₁ * (max 1 CU) ^ (m + (n + 1)) * (max 1 D₁) ^ (2 * (n + 1)) * (max 1 (δ₁ l)) ^ (2 * m) *
            (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) * T.pl.Ufan lam k m *
            ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
              (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m)
        = ((max 1 CU) ^ m * (max 1 (δ₁ l)) ^ (2 * m) *
          (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) *
            (CΓ * MΓ * (1 + X) ^ (n + 1) + C₁' *
              ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
                (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m))) *
            T.pl.Ufan lam k m := by rw [hsplit]; ring
      _ ≤ ((max 1 CU) ^ m * (max 1 D₁) ^ (2 * m) *
            (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l) *
            (CΓ * MΓ * (1 + X) ^ (n + 1) + C₁' *
              ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
                (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m))) *
            T.pl.Ufan lam k m := by
          apply mul_le_mul_of_nonneg_right _ hW0
          apply mul_le_mul_of_nonneg_right _ hinner0
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpowδ hKm0) hδsum hδ00 (mul_nonneg hKm0 hPD)
      _ ≤ Cfin * (T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') * T.pl.Ufan lam k m :=
        mul_le_mul_of_nonneg_right hB hW0
      _ = _ := by ring

end SolutionConstruction
end Ring
end EulerBlowup
