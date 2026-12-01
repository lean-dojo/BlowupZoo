/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.TimeRates.NodeColumn.ProductRows
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.LayerRows.FanRows.GeneratorRows
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp
import EulerBlowup.StageStep.NextStage.StateNext.Child

import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.SlabRows
public import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.SiteRows

/-!
# Rows of the layer gradient differences

The velocity and swirl gradients of each layer have rows for their difference between the node
offset and 0 (`fanBridge_E_rows_s_asm_3_aux_perLayer`, `fanBridge_E_rows_s_asm_3_aux_perLayerTh`),
and so do the background swirl gradient read along the centre
(`fanBridge_E_rows_s_asm_6_aux_gamBarRows`) and the node offsets
(`fanBridge_E_rows_s_cyl_1_aux_dispRows`). `MgradG` is the difference of the gradients of the flat
swirl at the node offset and at 0, and splits into the background swirl, the base layer and the
older layers (`fanBridge_E_rows_s_asm_6_aux_MgradG_split`). The tables of entry bounds for the
velocity and swirl gradients of the layers come from their time rows
(`fanBridge_E_rows_s_asm_7_aux_tables`, `fanBridge_E_rows_s_asm_7_aux_tablesG`), and inside a stage
the node offsets stay below `R₀ / 2`.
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
open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Rows of a finite sum are the sums of the rows. -/
theorem fanBridge_E_rows_s_asm_3_aux_sumRows {ι : Type*} (s : Finset ι) {a b : ℝ}
    (hab : a < b) (n : ℕ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) (Icc a b)) (B : ι → ℕ → ℝ)
    (hB : ∀ i ∈ s, ∀ m ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin m (f i) (Icc a b) t| ≤ B i m) :
    ContDiffOn ℝ ∞ (fun t ↦ ∑ i ∈ s, f i t) (Icc a b) ∧
    ∀ m ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin m (fun t ↦ ∑ i ∈ s, f i t) (Icc a b) t| ≤
      ∑ i ∈ s, B i m := by
  exact Layer.timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows hab s f n (fun i m _ ↦ B i m) hf hB

/-- Rows of the difference of the velocity gradient at 0 and at `-d`. -/
theorem fanBridge_E_rows_s_asm_3_aux_E5L (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b →
    ∀ (U : ℝ → R2 → R2) (F : ℝ → R2 → ℝ) (d : ℝ → R2) (r : ℝ) (c q : Fin 2), 0 < r →
    (∀ s ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) r, DifferentiableAt ℝ (U s) y) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    (∀ s ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) r, F s y = pd q (fun x ↦ U s x c) y) →
    ContDiffOn ℝ ∞ d (Icc a b) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W →
    ∀ (A : ℕ → ℝ), (∀ k, 0 ≤ A k) →
    (∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (A k * W p)) →
    ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → 2 * δ₀ < r → 0 ≤ δ₁ →
    (∀ t ∈ Icc a b, ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) t‖ ≤ δ₁ * W l) →
    ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (U s) 0 (e q)) c -
      (fderiv ℝ (U s) (-d s) (e q)) c) (Icc a b) ∧
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦
          (fderiv ℝ (U s) 0 (e q)) c - (fderiv ℝ (U s) (-d s) (e q)) c) (Icc a b) t| ≤
        C * (max 1 Kw) ^ i * (max 1 δ₁) ^ (2 * i) * (∑ k ∈ Finset.range (j + 2), A k) *
          (δ₀ + δ₁) * W i := by
  obtain ⟨C, hC0, hE⟩ := fanBridge_E_rows_s_asm_3_aux_E1p j
  refine ⟨C, hC0, ?_⟩
  intro a b hab U F d r c q hr hUd hF hFeq hd Kw W hW A hA0 hrows δ₀ δ₁ hδ₀ hδr hδ₁ hd0 hd1
  have hnd : ContDiffOn ℝ ∞ (fun s ↦ -d s) (Icc a b) := hd.neg
  have hnd0 : ∀ t ∈ Icc a b, ‖(fun s ↦ -d s) t‖ ≤ δ₀ := fun t ht ↦ by simpa using hd0 t ht
  have hnd1 : ∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l (fun s ↦ -d s) (Icc a b) t‖ ≤ δ₁ * W l := by
    intro l hl1 hlj t ht
    rw [iteratedDerivWithin_fun_neg, norm_neg]
    exact hd1 l hl1 hlj t ht
  have hA : ∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) r) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (A k * W p) := by
    intro p hp k hk t ht
    refine (Analysis.cnormOn_mono_set (subset_univ _) _ _).trans ?_
    rw [Analysis.cnormOn_univ]
    exact hrows p hp k hk t ht
  obtain ⟨hsm, hbd⟩ := hE hab F (fun s ↦ -d s) r hr hF hnd Kw W hW A hA0 hA δ₀ δ₁ hδ₀
      hδr hδ₁ hnd0 hnd1
  have hident : ∀ s ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) r,
      (fderiv ℝ (U s) y (e q)) c = F s y := by
    intro s hs y hy
    rw [hFeq s hs y hy]
    have hcomp : fderiv ℝ (fun x ↦ U s x c) y =
        (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).comp (fderiv ℝ (U s) y) :=
      ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ).hasFDerivAt.comp y (hUd s hs y hy).hasFDerivAt).fderiv
    change (fderiv ℝ (U s) y (e q)) c = pd q (fun x ↦ U s x c) y
    unfold pd
    rw [hcomp]
    rfl
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) r := Metric.mem_ball_self hr
  have hdb : ∀ s ∈ Icc a b, -d s ∈ Metric.ball (0 : R2) r := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_neg]; linarith [hd0 s hs]
  have hEq : EqOn (fun s ↦ (fderiv ℝ (U s) 0 (e q)) c - (fderiv ℝ (U s) (-d s) (e q)) c) (fun s ↦
      -(F s (-d s) - F s 0))
      (Icc a b) := fun s hs ↦ by
    change (fderiv ℝ (U s) 0 (e q)) c - (fderiv ℝ (U s) (-d s) (e q)) c = -(F s (-d s) - F s 0)
    rw [hident s hs 0 h0b, hident s hs (-d s) (hdb s hs)]; ring
  refine ⟨(hsm.neg).congr hEq, fun i hi t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_fun_neg, abs_neg]
  exact hbd i hi t ht

/-- Rows of the difference of the velocity gradient of layer `i` at the node offset and at 0. -/
theorem fanBridge_E_rows_s_asm_3_aux_perLayer (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (i : ℕ) (c q : Fin 2) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    T.pl.tIn i ≤ a₀ →
    (∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 z.2 c' else 0)
      (Icc a₀ b₀ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) →
    (∀ t ∈ Icc a' b', g.NodeOK (T.xc t)) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ y c else 0) t) ≤
          ENNReal.ofReal (B p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (Ab : ℕ → ℝ), (∀ k, 0 ≤ Ab k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, B p k ≤ Ab k * W p) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l d (Icc a' b') t‖ ≤ δ₁ * W l) →
    ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e q)) c -
      (fderiv ℝ (T.pl.uL i s) 0 (e q)) c) (Icc a' b') ∧
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e q)) c -
          (fderiv ℝ (T.pl.uL i s) 0 (e q)) c) (Icc a' b') t| ≤
        C * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab k) *
          (δ₀ + δ₁) * W m := by
  have hr : (0 : ℝ) < 1 / 3 := by norm_num
  have hr3 : 3 * (1 / 3 : ℝ) < 2 * g.R₀ := by have := g.one_le_R₀; linarith
  obtain ⟨CE, hCE0, hE2⟩ := exists_pd_extension_cnorm_le_of_cutoff (n + 1) (n + 2) hr
  obtain ⟨C1, hC10, hL⟩ := fanBridge_E_rows_s_asm_3_aux_E5L (n + 1)
  refine ⟨C1 * CE, by positivity, ?_⟩
  intro T i c q a₀ b₀ a' b' h₀ ha hab hb htIn hjs hxc B hB0 hrows Kw W hW Ab hAb0 hBW d hd δ₀ δ₁ hδ₀
      hδ6 hδ₁ hd0 hd1
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  obtain ⟨F, hFs, hFeq, hFrows⟩ :=
    hE2 (T.pl.tIn i) (fun s y ↦ T.pl.uL i s y c) (Metric.ball 0 (2 * g.R₀))
    (fun t ↦ Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) q h₀ ha hab hb htIn
      Metric.isOpen_ball
    (Metric.closedBall_subset_ball hr3)
      ((hjs c).mono (Set.prod_mono subset_rfl ball_two_mul_R₀_subset_halfPlane))
    (fun t ht x hx ↦
      ⟨(Layer.FgParts_reg_ring_aux_hp g (T.xc t) (hxc t ht)).2.1 (Metric.ball_subset_closedBall hx),
      ball_two_mul_R₀_subset_halfPlane hx⟩) B hB0 (fun p hp k hk t ht ↦
        hrows p hp k (by omega) t ht)
  have hA : ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a' b') t) ≤
        ENNReal.ofReal ((CE * Ab (k + 1)) * W p) := by
    intro p hp k hk t ht
    refine (hFrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hBW p hp (k + 1) (by omega)
    calc CE * B p (k + 1) ≤ CE * (Ab (k + 1) * W p) := mul_le_mul_of_nonneg_left h1 hCE0
      _ = CE * Ab (k + 1) * W p := by ring
  have hballV : Metric.ball (0 : R2) (1 / 3) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) :=
    (Metric.ball_subset_ball (by linarith)).trans ball_two_mul_R₀_subset_halfPlane
  have hUd : ∀ s ∈ Icc a' b', ∀ y ∈ Metric.ball (0 : R2) (1 / 3),
      DifferentiableAt ℝ (T.pl.uL i s) y := by
    intro s hs y hy
    have hs₀ : s ∈ Icc a₀ b₀ := ⟨ha.le.trans hs.1, hs.2.trans hb.le⟩
    rw [differentiableAt_euclidean]
    intro c'
    have hcut : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 z.2 c' else 0)
        (Icc a₀ b₀ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := hjs c'
    have hab₀ : a₀ < b₀ := by linarith
    have hD :=
      ((EulerBlowup.Kit.fderiv_slice_contDiffOn_open (fun s x ↦
          if T.pl.tIn i ≤ s then T.pl.uL i s x c' else 0) a₀ b₀
      hab₀ _ (Layer.NodeBackground.WellFormed.isOpen_slab34 g) hcut).1 s hs₀ y (hballV
        hy)).differentiableAt
    have htIns : T.pl.tIn i ≤ s := htIn.trans hs₀.1
    simp only [ite_eq_left htIns] at hD
    exact hD
  have hnd : ContDiffOn ℝ ∞ (fun s ↦ -d s) (Icc a' b') := hd.neg
  have hnd0 : ∀ t ∈ Icc a' b', ‖(fun s ↦ -d s) t‖ ≤ δ₀ := fun t ht ↦ by simpa using hd0 t ht
  have hnd1 : ∀ l, 1 ≤ l → l ≤ n + 1 →
      ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l (fun s ↦ -d s) (Icc a' b') t‖ ≤ δ₁ * W l := by
    intro l hl1 hlj t ht
    rw [iteratedDerivWithin_fun_neg, norm_neg]
    exact hd1 l hl1 hlj t ht
  obtain ⟨hsm, hbd⟩ := hL hab (fun s ↦ T.pl.uL i s) F (fun s ↦ -d s) (1 / 3) c q hr hUd hFs
      hFeq hnd Kw W hW
    (fun k ↦ CE * Ab (k + 1)) (fun k ↦ mul_nonneg hCE0 (hAb0 _)) hA δ₀ δ₁ hδ₀
      (by linarith) hδ₁ hnd0 hnd1
  have heq : (fun s ↦ (fderiv ℝ (T.pl.uL i s) (d s) (e q)) c - (fderiv ℝ (T.pl.uL i s) 0 (e q)) c) =
      fun s ↦
        -((fderiv ℝ (T.pl.uL i s) 0 (e q)) c - (fderiv ℝ (T.pl.uL i s) (-(-d s)) (e q)) c) := by
    norm_num
  refine ⟨by rw [heq]; exact hsm.neg, fun m hm t ht ↦ ?_⟩
  rw [heq, iteratedDerivWithin_fun_neg, abs_neg]
  refine (hbd m hm t ht).trans ?_
  have hsum : ∑ k ∈ Finset.range (n + 1 + 2), CE * Ab (k + 1) ≤
      CE * ∑ k ∈ Finset.range (n + 4), Ab k := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCE0
    rw [Finset.sum_range_succ' (fun k ↦ Ab k) (n + 3)]
    have h0 := hAb0 0
    have : n + 1 + 2 = n + 3 := by omega
    rw [this]
    linarith
  have hδ : 0 ≤ δ₀ + δ₁ := by linarith
  calc C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) *
        (∑ k ∈ Finset.range (n + 1 + 2), CE * Ab (k + 1)) * (δ₀ + δ₁) * W m
      ≤ C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (CE * ∑ k ∈ Finset.range (n + 4), Ab k) *
        (δ₀ + δ₁) * W m := by
        refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hδ) (hW0 m)
    _ = C1 * CE * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab k) *
        (δ₀ + δ₁) * W m := by ring

/-- Rows of the difference of the swirl gradient of layer `i` at the node offset and at 0. -/
theorem fanBridge_E_rows_s_asm_3_aux_perLayerTh (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (i : ℕ) (q : Fin 2) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    T.pl.tIn i ≤ a₀ →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0)
      (Icc a₀ b₀ ×ˢ univ) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn i ≤ τ then T.pl.θL i τ y else 0) t) ≤
        ENNReal.ofReal (B p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (Ab : ℕ → ℝ), (∀ k, 0 ≤ Ab k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 3, B p k ≤ Ab k * W p) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l d (Icc a' b') t‖ ≤ δ₁ * W l) →
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (T.pl.θL i s) (d s) (e q) -
      fderiv ℝ (T.pl.θL i s) 0 (e q)) (Icc a' b') ∧
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦
          fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q)) (Icc a' b') t| ≤
        C * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab k) *
          (δ₀ + δ₁) * W m := by
  have hr : (0 : ℝ) < 1 / 3 := by norm_num
  obtain ⟨CE, hCE0, hE2⟩ := exists_pd_extension_cnorm_le_of_cutoff (n + 1) (n + 2) hr
  obtain ⟨C1, hC10, hL⟩ := fanBridge_E_rows_s_asm_3_aux_E1p (n + 1)
  refine ⟨C1 * CE, by positivity, ?_⟩
  intro T i q a₀ b₀ a' b' h₀ ha hab hb htIn hjs B hB0 hrows Kw W hW Ab hAb0 hBW d hd δ₀ δ₁ hδ₀
      hδ6 hδ₁ hd0 hd1
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  obtain ⟨F, hFs, hFeq, hFrows⟩ :=
    hE2 (T.pl.tIn i) (T.pl.θL i) univ (fun _ ↦ univ) q h₀ ha hab hb htIn
    isOpen_univ (subset_univ _) hjs (fun _ _ ↦ subset_rfl) B hB0
    (fun p hp k hk t ht ↦ by rw [Analysis.cnormOn_univ]; exact hrows p hp k (by omega) t ht)
  have hA : ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Metric.ball (0 : R2) (1 / 3)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a' b') t) ≤
        ENNReal.ofReal ((CE * Ab (k + 1)) * W p) := by
    intro p hp k hk t ht
    refine (Analysis.cnormOn_mono_set (subset_univ _) _ _).trans ?_
    rw [Analysis.cnormOn_univ]
    refine (hFrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hBW p hp (k + 1) (by omega)
    calc CE * B p (k + 1) ≤ CE * (Ab (k + 1) * W p) := mul_le_mul_of_nonneg_left h1 hCE0
      _ = CE * Ab (k + 1) * W p := by ring
  obtain ⟨hsm, hbd⟩ := hL hab F d (1 / 3) hr hFs hd Kw W hW (fun k ↦ CE * Ab (k + 1)) (fun k ↦
      mul_nonneg hCE0 (hAb0 _)) hA
    δ₀ δ₁ hδ₀ (by linarith) hδ₁ hd0 hd1
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) (1 / 3) := Metric.mem_ball_self hr
  have hdb : ∀ s ∈ Icc a' b', d s ∈ Metric.ball (0 : R2) (1 / 3) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hd0 s hs]
  have hEq : EqOn (fun s ↦ fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q))
      (fun s ↦ F s (d s) - F s 0)
      (Icc a' b') := fun s hs ↦ by
    change fderiv ℝ (T.pl.θL i s) (d s) (e q) - fderiv ℝ (T.pl.θL i s) 0 (e q) = F s (d s) - F s 0
    rw [hFeq s hs (d s) (hdb s hs), hFeq s hs 0 h0b]; rfl
  refine ⟨hsm.congr hEq, fun m hm t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEq ht]
  refine (hbd m hm t ht).trans ?_
  have hsum : ∑ k ∈ Finset.range (n + 1 + 2), CE * Ab (k + 1) ≤
      CE * ∑ k ∈ Finset.range (n + 4), Ab k := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCE0
    rw [Finset.sum_range_succ' (fun k ↦ Ab k) (n + 3)]
    have h0 := hAb0 0
    have : n + 1 + 2 = n + 3 := by omega
    rw [this]
    linarith
  have hδ : 0 ≤ δ₀ + δ₁ := by linarith
  calc C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) *
        (∑ k ∈ Finset.range (n + 1 + 2), CE * Ab (k + 1)) * (δ₀ + δ₁) * W m
      ≤ C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (CE * ∑ k ∈ Finset.range (n + 4), Ab k) *
        (δ₀ + δ₁) * W m := by
        refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hδ) (hW0 m)
    _ = C1 * CE * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 4), Ab k) *
        (δ₀ + δ₁) * W m := by ring

/-- The node background velocity is the flow of the older layers seen from the node, and its
gradient at `-nodeRel` is `Dlt`. -/
private theorem fanBridge_E_rows_s_asm_6_aux_nbgU_grad {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (l : ℕ) (τ' s : ℝ) (hs : s ∈ Icc (T.pl.tIn l) τ')
    (steerJet : HasFDerivAt (T.vStS s) ((deriv T.pl.ψ s) • Tower.Jop) 0)
    (hdiff : ∀ i < l, DifferentiableAt ℝ (T.pl.uL i s) 0) :
    (T.nbg l τ').D s = fderiv ℝ ((T.nbg l τ').U s) 0 ∧
    (∀ x : R2, (T.nbg l τ').U s x =
        T.Vlt l s (T.nodeRel l s + x) - derivWithin (T.node l) (Icc (T.pl.tIn l) τ') s) ∧
    (∀ x : R2, fderiv ℝ ((T.nbg l τ').U s) x = fderiv ℝ (T.Vlt l s) (T.nodeRel l s + x)) ∧
    fderiv ℝ ((T.nbg l τ').U s) (-T.nodeRel l s) = T.pl.Dlt l s := by
  have hmin : min s τ' = s := min_eq_left hs.2
  have hcl : max (min s τ') (T.pl.tIn l) = s := by rw [hmin, max_eq_left hs.1]
  have hU : ∀ x : R2, (T.nbg l τ').U s x =
      T.Vlt l s (T.nodeRel l s + x) - derivWithin (T.node l) (Icc (T.pl.tIn l) τ') s := by
    intro x
    change T.Vlt l (min s τ') (T.nodeRel l (max (min s τ') (T.pl.tIn l)) + x) -
        derivWithin (T.node l) (Icc (T.pl.tIn l) τ') (max (min s τ') (T.pl.tIn l)) = _
    rw [hcl, hmin]
  have hUf : (T.nbg l τ').U s = fun x ↦
      T.Vlt l s (T.nodeRel l s + x) - derivWithin (T.node l) (Icc (T.pl.tIn l) τ') s :=
    funext hU
  have hgrad : ∀ x : R2, fderiv ℝ ((T.nbg l τ').U s) x =
      fderiv ℝ (T.Vlt l s) (T.nodeRel l s + x) := by
    intro x
    rw [hUf, fderiv_sub_const, fderiv_comp_add_left]
  refine ⟨rfl, hU, hgrad, ?_⟩
  rw [hgrad, add_neg_cancel]
  have hdu : ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.uL i s) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
  have hVt : T.Vlt l s = fun x ↦ T.vStS s x + ∑ i ∈ Finset.range l, T.pl.uL i s x := by rfl
  have hV0 : fderiv ℝ (T.Vlt l s) 0 = (deriv T.pl.ψ s) • Tower.Jop + ∑ i ∈ Finset.range l,
      fderiv ℝ (T.pl.uL i s) 0 := by
    rw [hVt, fderiv_fun_add steerJet.differentiableAt (DifferentiableAt.fun_sum hdu),
        fderiv_fun_sum hdu, steerJet.fderiv]
  have hev : T.pl.uSt s =ᶠ[nhds 0] ⇑((deriv T.pl.ψ s) • Tower.Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.pl.uSt s) 0 :=
    ((deriv T.pl.ψ s) • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hUl : (T.pl.bg l s).U s = fun x ↦ T.pl.uSt s x + ∑ i ∈ Finset.range l, T.pl.uL i s x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  have hD : T.pl.Dlt l s = (deriv T.pl.ψ s) • Tower.Jop + ∑ i ∈ Finset.range l,
      fderiv ℝ (T.pl.uL i s) 0 := by
    rw [Tower.TowerData.Dlt, Layer.Background.D, hUl,
        fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu),
      fderiv_fun_sum hdu, TowerEstimates.TowerData.steering_site_gradient T.pl s]
  rw [hV0, hD]

/-- The steering velocity seen from the centre has derivative `ψ' Jop` at 0. -/
private theorem fanBridge_E_rows_s_asm_6_aux_steerJet {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η) (s : ℝ)
    (hvSt : T.vSt s = ReducedSystem.vSt g η T.xc T.pl.ψ s)
    (hxc : ‖T.xc s‖ ≤ g.r₀ / 2) :
    HasFDerivAt (T.vStS s) ((deriv T.pl.ψ s) • Tower.Jop) 0 := by
  have h26 := (ReducedSystem.vSt_eq_rotation_near_node g η hη T.xc T.pl.ψ s hxc).2.2.1
  rw [pdeR_row13_growing_s_unq_3_aux_Jclm_eq] at h26
  have hfun : T.vStS s = fun x ↦ ReducedSystem.vSt g η T.xc T.pl.ψ s (T.xc s + x) := by
    funext x; simp [Tower.TowerData.vStS, hvSt]
  rw [hfun]
  exact (hasFDerivAt_comp_add_left (T.xc s)).2 (by rw [add_zero]; exact h26)

/-- The steering jet and the differentiability of the layer velocities at 0 inside a stage. -/
private theorem fanBridge_E_rows_s_asm_6_aux_E3g (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k + 1) (s : ℝ) (hs : s ∈ Icc (T.pl.t k) (T.pl.t (k + 1))) :
    HasFDerivAt (T.vStS s) ((deriv T.pl.ψ s) • Tower.Jop) 0 ∧
    ∀ i < l, DifferentiableAt ℝ (T.pl.uL i s) 0 := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hmono : Monotone T.pl.t := hSF.t_strictMono.monotone
  have hs0 : 0 ≤ s := by have := hmono (Nat.zero_le k); rw [ht0] at this; exact this.trans hs.1
  have hsT : s < T.pl.Tstar := lt_of_le_of_lt hs.2 (hSF.t_lt (k + 1))
  obtain ⟨_, hrun⟩ := hT.run k hk
  have hst : T.SteerAlongRun η (T.pl.t (k + 1)) := hrun.steering
  obtain ⟨hη, hst2⟩ := hst
  obtain ⟨hvSt, -, -⟩ := hst2 s ⟨hs0, hs.2⟩
  have hxc : ‖T.xc s‖ ≤ g.r₀ / 2 := by
    have h := om_moment_zero_xc_aux NStar Cr Cg thr4 Kc hKc hNring hCg T hT s ⟨hs0, hsT⟩
    have := g.r₀_pos
    linarith
  refine ⟨fanBridge_E_rows_s_asm_6_aux_steerJet T η hη s hvSt hxc, fun i hi ↦ ?_⟩
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hti : T.pl.t i ≤ s := (hmono (show i ≤ k by omega)).trans hs.1
  exact (hjets i s hti hsT).diffu

/-- `MgradG` is the difference of the gradients of the flat swirl at the node offset and at 0. -/
private theorem fanBridge_E_rows_s_asm_6_aux_MgradG_eq (T : Tower.TowerData g κc Pr) (l : ℕ) (u : ℝ)
    (hl : T.pl.tIn l ≤ u)
    (hcore : HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hdiffθ : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i u) 0) :
    (T.nbg l u).toBackground.G u - T.pl.Glt l u =
      (pd 0 (T.GamFlat l u) (T.nodeRel l u) - pd 0 (T.GamFlat l u) 0) • e 0 +
        (pd 1 (T.GamFlat l u) (T.nodeRel l u) - pd 1 (T.GamFlat l u) 0) • e 1 := by
  have hcl : max (min u u) (T.pl.tIn l) = u := by rw [min_self, max_eq_left hl]
  have hTh : (T.nbg l u).Th u = fun x ↦ T.GamFlat l u (T.nodeRel l u + x) := by
    funext x
    change T.GamFlat l (min u u) (T.nodeRel l (max (min u u) (T.pl.tIn l)) + x) = _
    rw [hcl, min_self]
  have hnode : ∀ c : Fin 2, pd c ((T.nbg l u).Th u) 0 = pd c (T.GamFlat l u) (T.nodeRel l u) := by
    intro c
    change fderiv ℝ ((T.nbg l u).Th u) 0 (e c) = fderiv ℝ (T.GamFlat l u) (T.nodeRel l u) (e c)
    rw [hTh, fderiv_comp_add_left, add_zero]
  have hdθ : ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.θL i u) 0 :=
    fun i hi ↦ hdiffθ i (Finset.mem_range.mp hi)
  have hGS : HasFDerivAt (T.GamBarS u) (0 : R2 →L[ℝ] ℝ) 0 := by
    have h := (hasFDerivAt_comp_add_left (T.xc u) (f := T.GamBar)
        (f' := (0 : R2 →L[ℝ] ℝ)) (x := 0)).2
      (by rw [add_zero]; exact hcore)
    exact h
  have hsite : ∀ c : Fin 2, pd c ((T.pl.bg l u).Th u) 0 = pd c (T.GamFlat l u) 0 := by
    intro c
    change fderiv ℝ (fun x ↦ T.pl.Thlt l (min u u) x) 0 (e c) = fderiv ℝ (T.GamFlat l u) 0 (e c)
    rw [min_self]
    have hG : T.GamFlat l u = fun x ↦ T.GamBarS u x + ∑ i ∈ Finset.range l, T.pl.θL i u x := by rfl
    have hT : (fun x ↦ T.pl.Thlt l u x) = fun x ↦ ∑ i ∈ Finset.range l, T.pl.θL i u x := by rfl
    rw [hG, hT, fderiv_fun_add hGS.differentiableAt (DifferentiableAt.fun_sum hdθ), hGS.fderiv]
    simp
  simp only [Layer.Background.G, Tower.TowerData.Glt, hnode, hsite]
  simp only [sub_smul]
  abel

/-- Rows of the background swirl gradient read along the centre. -/
private theorem fanBridge_E_rows_s_asm_6_aux_gamBarRows (n kTop : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Γ : R2 → ℝ), ContDiff ℝ ∞ Γ → ∀ (MΓ : ℝ), 0 ≤ MΓ →
    (∀ k ≤ kTop + n + 1, Analysis.cnorm k Γ ≤ ENNReal.ofReal MΓ) →
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) → ∀ (X : ℝ), 0 ≤ X →
    (∀ l, 1 ≤ l → l ≤ n → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l xc (Icc a b) t‖ ≤ X) →
    ∀ (q : Fin 2),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd q Γ (xc z.1 + z.2)) (Icc a b ×ˢ univ) ∧
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ pd q Γ (xc s + x)) (Icc a b) t) ≤
        ENNReal.ofReal (C * MΓ * (1 + X) ^ i) := by
  obtain ⟨C, hC0, hRT⟩ := rowTransport_ring n kTop
  refine ⟨C * (n + 1), by positivity, ?_⟩
  intro Γ hΓ MΓ hM0 hΓM a b hab xc hxc X hX0 hxcr q
  have hpd : ContDiff ℝ ∞ (pd q Γ) := by
    have h := contDiff_top_iteratedPartialDeriv (show ContDiff ℝ (⊤ : ℕ∞) Γ from hΓ) [q]
    exact h
  have hjoint : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd q Γ (xc z.1 + z.2)) (Icc a b ×ˢ univ) :=
    hpd.comp_contDiffOn ((hxc.comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
  refine ⟨hjoint, ?_⟩
  set f : ℝ → R2 → ℝ := fun _ y ↦ pd q Γ y with hf
  have hfs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ univ) :=
    (hpd.comp contDiff_snd).contDiffOn
  set A : ℕ → ℕ → ℝ := fun p _ ↦ if p = 0 then MΓ else 0 with hA
  have hA0 : ∀ p k, 0 ≤ A p k := fun p k ↦ by simp only [hA]; split_ifs <;> simp [hM0]
  have hrows : ∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k) := by
    intro p hp k hk t _
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      simp only [hA, ite_true, iteratedDerivWithin_zero, hf]
      calc Analysis.cnorm k (fun x ↦ pd q Γ x) =
            Analysis.cnormOn univ k (∂[q] Γ) := (Analysis.cnormOn_univ _ _).symm
        _ ≤ Analysis.cnormOn univ (k + 1) Γ := Evolution.cnormOn_partialDeriv_le k Γ q
        _ = Analysis.cnorm (k + 1) Γ := Analysis.cnormOn_univ _ _
        _ ≤ ENNReal.ofReal MΓ := hΓM (k + 1) (by omega)
    · have hz : (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) = fun _ ↦ 0 := by
        funext x
        change iteratedDerivWithin p (fun _ : ℝ ↦ pd q Γ x) (Icc a b) t = 0
        rw [iteratedDerivWithin_const]
        simp [Nat.pos_iff_ne_zero.mp hpos]
      rw [hz]
      have hp0 : A p k = 0 := by simp only [hA]; rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hpos)]
      rw [hp0]
      refine Analysis.cnorm_le_of_forall_le (fun w _ x ↦ ?_)
      rw [Analysis.iterPartial_zero w]; simp
  intro i hi k hk t ht
  have h := hRT hab f xc hfs hxc A hA0 hrows X hX0 hxcr i hi k hk t ht
  have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ pd q Γ (xc s + x)) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + xc s)) (Icc a b) t := by grind
  rw [hfun]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum : ∑ p ∈ Finset.range (i + 1), ∑ q' ∈ Finset.range (i + 1), A p (k + q') =
      (i + 1 : ℕ) * MΓ := by
    cas
  rw [hsum]
  have h1 : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
  have h2 : 0 ≤ (1 + X) ^ i := by positivity
  calc C * (((i + 1 : ℕ) : ℝ) * MΓ) * (1 + X) ^ i =
        (C * ((i + 1 : ℕ) : ℝ)) * MΓ * (1 + X) ^ i := by ring
    _ ≤ (C * ((n : ℝ) + 1)) * MΓ * (1 + X) ^ i := by
        apply mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) hM0) h2

/-- The partials of the flat swirl split into the background swirl, the base layer and the older
layers. -/
private theorem fanBridge_E_rows_s_asm_6_aux_GamFlat_pd_split (T : Tower.TowerData g κc Pr) (l : ℕ)
    (hl : 1 ≤ l) (u : ℝ) (y : R2) (c : Fin 2)
    (hΓ : DifferentiableAt ℝ (T.GamBarS u) y) (hθ : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i u) y) :
    pd c (T.GamFlat l u) y =
      pd c (T.GamBarS u) y + pd c (T.pl.θL 0 u) y + ∑ i ∈ Finset.Ico 1 l, pd c (T.pl.θL i u) y := by
  have hdθ : ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.θL i u) y :=
    fun i hi ↦ hθ i (Finset.mem_range.mp hi)
  have hG : T.GamFlat l u = fun x ↦ T.GamBarS u x + ∑ i ∈ Finset.range l, T.pl.θL i u x := by rfl
  change fderiv ℝ (T.GamFlat l u) y (e c) = fderiv ℝ (T.GamBarS u) y (e c) +
      fderiv ℝ (T.pl.θL 0 u) y (e c) +
      ∑ i ∈ Finset.Ico 1 l, fderiv ℝ (T.pl.θL i u) y (e c)
  rw [hG, fderiv_fun_add hΓ (DifferentiableAt.fun_sum hdθ), fderiv_fun_sum hdθ,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hl]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply]
  ring

/-- `MgradG` split in the same way. -/
theorem fanBridge_E_rows_s_asm_6_aux_MgradG_split (T : Tower.TowerData g κc Pr) (l : ℕ)
    (hl1 : 1 ≤ l) (u : ℝ)
    (hl : T.pl.tIn l ≤ u) (hcore : HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hΓd : DifferentiableAt ℝ (T.GamBarS u) (T.nodeRel l u))
    (hθ0 : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i u) 0)
    (hθd : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i u) (T.nodeRel l u))
    (c : Fin 2) :
    ((T.nbg l u).toBackground.G u - T.pl.Glt l u) c =
      (pd c (T.GamBarS u) (T.nodeRel l u) - pd c (T.GamBarS u) 0) +
      (pd c (T.pl.θL 0 u) (T.nodeRel l u) - pd c (T.pl.θL 0 u) 0) +
      ∑ i ∈ Finset.Ico 1 l, (pd c (T.pl.θL i u) (T.nodeRel l u) - pd c (T.pl.θL i u) 0) := by
  have hΓ0 : DifferentiableAt ℝ (T.GamBarS u) 0 := by
    have h := (hasFDerivAt_comp_add_left (T.xc u) (f := T.GamBar)
        (f' := (0 : R2 →L[ℝ] ℝ)) (x := 0)).2
      (by rw [add_zero]; exact hcore)
    exact h.differentiableAt
  rw [fanBridge_E_rows_s_asm_6_aux_MgradG_eq T l u hl hcore hθ0]
  have hc : ((pd 0 (T.GamFlat l u) (T.nodeRel l u) - pd 0 (T.GamFlat l u) 0) • e 0 +
      (pd 1 (T.GamFlat l u) (T.nodeRel l u) - pd 1 (T.GamFlat l u) 0) • e 1 : R2) c =
      pd c (T.GamFlat l u) (T.nodeRel l u) - pd c (T.GamFlat l u) 0 := by
    fin_cases c <;> simp [e]
  rw [hc, fanBridge_E_rows_s_asm_6_aux_GamFlat_pd_split T l hl1 u _ c hΓd hθd,
    fanBridge_E_rows_s_asm_6_aux_GamFlat_pd_split T l hl1 u _ c hΓ0 hθ0, Finset.sum_sub_distrib]
  ring

/-- The centre stays within `ℓ₀ / 4` of the middle of the core and is an allowed node. -/
theorem fanBridge_E_rows_s_asm_6_aux_xcOK {b : Tower.RingBaseParams g} (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) {pde : Tower.PDEIface g κc Pr}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ b.ell0 / 4 ∧ g.NodeOK (T.xc t) := by
  intro t ht
  obtain ⟨n, hnI, -⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 t) :=
    (hΘ.xc.mono (fun s hs ↦ ⟨And.left hs, lt_of_le_of_lt (And.right hs) ht.2⟩)).of_le (by norm_num)
  have h1 := (Tower.site_within_dTot T t ht.1 hT.base.xc_zero hsm).1
  have h2 := hT.dtot n t hnI
  have h3 := hΘ.core0
  have hx : ‖T.xc t‖ ≤ b.ell0 / 4 := by linarith
  refine ⟨hx, ?_⟩
  change ‖T.xc t‖ ≤ g.R₀ / 2
  have := b.ell0_le
  have := g.R₀_pos
  linarith

/-- Rows of the background swirl difference along a small displacement. -/
theorem fanBridge_E_rows_s_asm_6_aux_gamBarDiffRows (j : ℕ)
    (hE1p : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (d : ℝ → R2) (Rv : ℝ), 0 < Rv →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ univ) → ContDiffOn ℝ ∞ d (Icc a b) →
      ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W →
      ∀ (A : ℕ → ℝ), (∀ k, 0 ≤ A k) →
      (∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
        Analysis.cnormOn (Metric.ball (0 : R2) Rv) k (fun x ↦
          iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A k * W p)) →
      ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → 2 * δ₀ < Rv → 0 ≤ δ₁ →
      (∀ t ∈ Icc a b, ‖d t‖ ≤ δ₀) →
      (∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) t‖ ≤ δ₁ * W l) →
      ContDiffOn ℝ ∞ (fun s ↦ f s (d s) - f s 0) (Icc a b) ∧
      ∀ i ≤ j, ∀ t ∈ Icc a b,
        |iteratedDerivWithin i (fun s ↦ f s (d s) - f s 0) (Icc a b) t| ≤
          C * (max 1 Kw) ^ i * (max 1 δ₁) ^ (2 * i) * (∑ k ∈ Finset.range (j + 2), A k) *
            (δ₀ + δ₁) * W i) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Γ : R2 → ℝ), ContDiff ℝ ∞ Γ → ∀ (MΓ : ℝ), 0 ≤ MΓ →
      (∀ k ≤ (j + 1) + j + 1, Analysis.cnorm k Γ ≤ ENNReal.ofReal MΓ) →
      ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) → ∀ (X : ℝ), 0 ≤ X →
      (∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l xc (Icc a b) t‖ ≤ X) →
      ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → ∀ (CX : ℝ), 0 ≤ CX →
      (∀ p ≤ j, (1 + X) ^ p ≤ CX * W p) →
      ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a b) → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → 0 ≤ δ₁ →
      (∀ t ∈ Icc a b, ‖d t‖ ≤ δ₀) →
      (∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) t‖ ≤ δ₁ * W l) →
            ∀ (q : Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ pd q Γ (xc s + d s) - pd q Γ (xc s)) (Icc a b) ∧
      ∀ i ≤ j, ∀ t ∈ Icc a b,
        |iteratedDerivWithin i (fun s ↦ pd q Γ (xc s + d s) - pd q Γ (xc s)) (Icc a b) t| ≤
          C * MΓ * CX * (max 1 Kw) ^ i * (max 1 δ₁) ^ (2 * i) * (δ₀ + δ₁) * W i := by
  obtain ⟨CE, hCE0, hE⟩ := hE1p
  obtain ⟨CG, hCG0, hG⟩ := fanBridge_E_rows_s_asm_6_aux_gamBarRows j (j + 1)
  refine ⟨CE * ((j : ℝ) + 2) * CG, by positivity, ?_⟩
  intro Γ hΓ MΓ hM0 hΓM a b hab xc hxc X hX0 hxcr Kw W hW CX hCX hXW d hd δ₀ δ₁ hδ₀ hδ₁ hd0 hd1 q
  obtain ⟨hFs, hFrows⟩ := hG Γ hΓ MΓ hM0 (fun k hk ↦ hΓM k (by omega)) hab xc hxc X hX0 hxcr q
  set f : ℝ → R2 → ℝ := fun s x ↦ pd q Γ (xc s + x)
  have hA : ∀ p ≤ j, ∀ k ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * δ₀ + 1)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal ((CG * MΓ * CX) * W p) := by
    intro p hp k hk t ht
    refine (Analysis.cnormOn_mono_set (subset_univ _) _ _).trans ?_
    rw [Analysis.cnormOn_univ]
    refine (hFrows p hp k hk t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hXW p hp
    have : 0 ≤ CG * MΓ := mul_nonneg hCG0 hM0
    nlinarith
  obtain ⟨hsm, hbd⟩ := hE hab f d (2 * δ₀ + 1) (by linarith) hFs hd Kw W hW (fun _ ↦ CG * MΓ * CX)
    (fun _ ↦ by positivity) hA δ₀ δ₁ hδ₀ (by linarith) hδ₁ hd0 hd1
  have heq : (fun s ↦ pd q Γ (xc s + d s) - pd q Γ (xc s)) = fun s ↦ f s (d s) - f s 0 := by grind
  rw [heq]
  refine ⟨hsm, fun i hi t ht ↦ (hbd i hi t ht).trans (le_of_eq ?_)⟩
  rw [Finset.sum_const, Finset.card_range]
  ring

/-- Rows of the node offsets of size `C σ_flat N^(-7/4) P Ufan`. -/
theorem fanBridge_E_rows_s_cyl_1_aux_dispRows (T : Tower.TowerData g κc Pr) {Cg : ℝ → ℝ}
    {C : ℝ} {k n : ℕ}
    (hsR : SiteRowsRing Cg T C k n) (hCsr0 : 0 ≤ C) (hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i)
    (hgL0 : ∀ i, 1 ≤ i → 0 ≤ T.gaugeL Cg i)
    (hU0 : ∀ l' k' a', l' ≤ k' → 0 ≤ T.pl.Ufan l' k' a') (hTst : T.pl.t (k + 1) < T.pl.Tstar)
    (hk0 : 0 ≤ T.pl.t k)
    (hnode : ∀ m, ContDiffOn ℝ ∞ (T.node m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar))
    (hxc : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar))
    (l : ℕ) (hl : l ≤ k + 1) (htIn : T.pl.tIn l ≤ T.pl.t k) {a' b' : ℝ} (hka : T.pl.t k < a')
    (hab : a' < b')
    (hbk : b' < T.pl.t (k + 1)) (hguard : l = k + 1 → T.pl.manStart (k + 1) ≤ a') :
    ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a' b') ∧
    (∀ u ∈ Icc a' b', ‖T.nodeRel l u‖ ≤
      C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1))) ∧
    (∀ a, 1 ≤ a → a ≤ n + 1 → ∀ u ∈ Icc a' b', ‖iteratedDerivWithin a (T.nodeRel l) (Icc a' b') u‖ ≤
      C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg (max l 1)) *
        T.pl.Ufan l (max l k) (a - 1)) := by
  set a₀ : ℝ := (T.pl.t k + a') / 2 with ha₀
  set b₀ : ℝ := (b' + T.pl.t (k + 1)) / 2 with hb₀
  have ha₀lt : a₀ < a' := by rw [ha₀]; linarith
  have hb₀gt : b' < b₀ := by rw [hb₀]; linarith
  have ha₀gt : T.pl.t k < a₀ := by rw [ha₀]; linarith
  have hb₀lt : b₀ < T.pl.t (k + 1) := by rw [hb₀]; linarith
  have hbig : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a₀ b₀) := by
    have h1 : ContDiffOn ℝ ∞ (T.node l) (Icc a₀ b₀) :=
      (hnode l).mono fun u hu ↦
        ⟨(htIn.trans ha₀gt.le).trans hu.1, lt_of_le_of_lt hu.2 (hb₀lt.trans hTst)⟩
    have h2 : ContDiffOn ℝ ∞ T.xc (Icc a₀ b₀) :=
      hxc.mono fun u hu ↦ ⟨(hk0.trans ha₀gt.le).trans hu.1, lt_of_le_of_lt hu.2 (hb₀lt.trans hTst)⟩
    exact h1.sub h2
  have hwin : ∀ u ∈ Icc a' b', u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) ∧ u < T.pl.Tstar ∧
      T.pl.tIn l ≤ u := fun u hu ↦
    ⟨⟨hka.le.trans hu.1, lt_of_le_of_lt hu.2 hbk⟩, lt_of_le_of_lt hu.2 (hbk.trans hTst),
      htIn.trans (hka.le.trans hu.1)⟩
  refine ⟨hbig.mono (Icc_subset_Icc ha₀lt.le hb₀gt.le), fun u hu ↦ ?_, fun a ha1 ha2 u hu ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hwin u hu
    exact (hsR.nodeRel l hl u h1 h2 h3).1
  · obtain ⟨h1, h2, h3⟩ := hwin u hu
    have hev : Icc a₀ b₀ =ᶠ[𝓝 u] Ici (T.pl.tIn l) := by
      have hI : Ioo a₀ b₀ ∈ 𝓝 u := Ioo_mem_nhds (ha₀lt.trans_le hu.1) (lt_of_le_of_lt hu.2 hb₀gt)
      filter_upwards [hI] with z hz
      exact ⟨fun _ ↦ ((htIn.trans ha₀gt.le).trans hz.1.le : T.pl.tIn l ≤ z),
          fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_Icc_subset hab ha₀lt.le hb₀gt.le hbig hu,
      iteratedDerivWithin_congr_set hev]
    rcases Nat.lt_or_ge k l with hkl | hlk
    · have hl' : l = k + 1 := by omega
      have hm1 : max l 1 = k + 1 := by rw [hl']; exact max_eq_left (by omega)
      have hmk : max l k = k + 1 := by rw [hl']; exact max_eq_left (by omega)
      have h := (hsR.nodeRel l hl u h1 h2 h3).2.2 hl' ((hguard hl').trans hu.1) a ha1 ha2
      rw [hm1, hmk, hl']; rw [hl'] at h; exact h
    · have h := (hsR.nodeRel l hl u h1 h2 h3).2.1 hlk a ha1 ha2 (fun h ↦ (hguard h).trans hu.1)
      refine h.trans ?_
      have hC0 : 0 ≤ C := hCsr0
      have hN1' : 1 ≤ T.pl.N (max l 1) := hN1 (max l 1) (le_max_right _ _)
      have hβ : T.betaL (max l 1) ≤ 1 / 80 := (T.pl.P (max l 1)).β_le
      have hpow : T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) ≤
          T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
      have hσ0 : 0 ≤ T.pl.sigmaFlat (max l 1) := Real.sqrt_nonneg _
      have hg0 : 0 ≤ T.gaugeL Cg (max l 1) := hgL0 (max l 1) (le_max_right _ _)
      have hU0' : 0 ≤ T.pl.Ufan l (max l k) (a - 1) := hU0 l (max l k) (a - 1) (le_max_left _ _)
      apply mul_le_mul_of_nonneg_right _ hU0'
      apply mul_le_mul_of_nonneg_left _ hC0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hσ0) hg0

/-- A linear map of the plane as the sum of its entries times elementary maps. -/
private theorem fanBridge_E_rows_s_cyl_1_aux_clm_expand (M : R2 →L[ℝ] R2) :
    M = ∑ p : Fin 2, ∑ q : Fin 2, ((M (e q)) p) • (EuclideanSpace.proj q : R2 →L[ℝ] ℝ).smulRight
      (e p : R2) := by
  apply ContinuousLinearMap.ext; intro y
  have hy : y = (y 0) • (e 0 : R2) + (y 1) • (e 1 : R2) := by
    ext i; fin_cases i <;> simp [e]
  simp only [Fin.sum_univ_two]
  conv_lhs => rw [hy]
  simp only [map_add, map_smul]
  ext i; fin_cases i <;> simp [e, PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- A matrix path with smooth entries is smooth. -/
private theorem fanBridge_E_rows_s_cyl_1_aux_clmSmooth {S : Set ℝ} {E : ℝ → (R2 →L[ℝ] R2)}
    {m : WithTop ℕ∞}
    (h : ∀ p q : Fin 2, ContDiffOn ℝ m (fun s ↦ (E s (e q)) p) S) : ContDiffOn ℝ m E S := by
  have hfun : E = fun s ↦ ∑ p : Fin 2, ∑ q : Fin 2,
      ((E s (e q)) p) • (EuclideanSpace.proj q : R2 →L[ℝ] ℝ).smulRight (e p : R2) := by
    funext s; exact fanBridge_E_rows_s_cyl_1_aux_clm_expand (E s)
  rw [hfun]
  exact ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦ (h p q).smul contDiffOn_const

/-- The same with entries written as inner products. -/
theorem fanBridge_E_rows_s_cyl_1_aux_clmSmooth_inner {S : Set ℝ} {E : ℝ → (R2 →L[ℝ] R2)}
    {m : WithTop ℕ∞}
    (h : ∀ p q : Fin 2, ContDiffOn ℝ m (fun s ↦ inner ℝ (e p : R2) (E s (e q))) S) :
      ContDiffOn ℝ m E S := by
  refine fanBridge_E_rows_s_cyl_1_aux_clmSmooth fun p q ↦ (h p q).congr fun s _ ↦ ?_
  simp [e, EuclideanSpace.inner_single_left]

/-- The layer constants can be raised to the gauge `P` while keeping the recipe and global
hypotheses. -/
theorem fanBridge_E_rows_s_cyl_1_aux_kinConst_raise (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev C : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev C) (hGl : Layer.S4GlobalHypRing B p K) :
    ∃ K' : Layer.S4Const, K'.P = p.gauge C ∧ K'.CR' = K.CR' ∧ K'.Tera = K.Tera ∧ K'.CX = K.CX ∧
      Nprev ≤ K'.P ∧ K.P ≤ K'.P ∧ Layer.RecipeHyp p R K' Nprev C ∧
      Layer.S4GlobalHypRing B p K' := by
  obtain ⟨K', hP, hCR, hTera, hCX, hR, hGl', hN⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K Nprev C hH hGl
  exact ⟨K', hP, hCR, hTera, hCX, hN, hH.gauge.P.trans_eq hP.symm, hR, hGl'⟩

/-- The strain error `-⟨ξ̂, (D - Dlt) ξ̂^⊥⟩` is smooth on the stage. -/
theorem fanBridge_E_rows_s_cyl_1_aux_eSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) (hk : 1 ≤ k)
    (hrel : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel k u‖ < g.R₀ / 2) :
    ContDiffOn ℝ ∞ (fun u ↦ -inner ℝ (unitVec (T.pl.xiN k u))
      (((T.nbg k u).D u - T.pl.Dlt k u) (perp (unitVec (T.pl.xiN k u))))) (Icc (T.pl.t k)
        (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hmono : Monotone T.pl.t := hSF.t_strictMono.monotone
  have hk1 : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hk0 : 0 < T.pl.t k := by have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos; have hRle := g.R₀_le
  obtain ⟨thr4, Kth, hKth, hNring⟩ := hΘ.nring
  set J : Set ℝ := Icc (T.pl.t k) (T.pl.t (k + 1))
  have hJ0 : ∀ u ∈ J, 0 ≤ u ∧ u < T.pl.Tstar :=
    fun u hu ↦ ⟨hk0.le.trans hu.1, lt_of_le_of_lt hu.2 hT1T⟩
  have hxcs : ∀ u ∈ J, ‖T.xc u‖ ≤ g.r₀ / 2 := fun u hu ↦ by
    have h := om_moment_zero_xc_aux NStar Cr Cg thr4 Kth hKth hNring hΘ.cg T hT u
        ⟨(hJ0 u hu).1, (hJ0 u hu).2⟩
    linarith
  have hxcC : ContDiffOn ℝ ∞ T.xc J := hΘ.xc.mono fun u hu ↦ ⟨(hJ0 u hu).1, (hJ0 u hu).2⟩
  have hrcC : ContDiffOn ℝ ∞ (fun u ↦ g.rc T.xc u) J := by
    have : (fun u ↦ g.rc T.xc u) = fun u ↦
        g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xc u) := by funext u; rfl
    rw [this]; exact contDiffOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxcC)
  have hψ2 : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 2))) := by
    obtain ⟨_, hrun2⟩ := hT.run (k + 1) (by omega)
    exact hrun2.smooth
  have hdψ : ContDiffOn ℝ ∞ (fun u ↦ deriv T.pl.ψ u) J := by
    have hU : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 2))) :=
      uniqueDiffOn_Icc (hk0.trans (hk1.trans h12))
    have hd := ((contDiffOn_infty_iff_derivWithin hU).1 hψ2).2
    refine (hd.mono fun u hu ↦ ⟨(hJ0 u hu).1, hu.2.trans h12.le⟩).congr fun u hu ↦ ?_
    have hint : Icc 0 (T.pl.t (k + 2)) ∈ nhds u :=
      Icc_mem_nhds (hk0.trans_le hu.1) (lt_of_le_of_lt hu.2 h12)
    exact (derivWithin_of_mem_nhds hint).symm
  obtain ⟨_, hrun⟩ := hT.run k hk
  have hst : T.SteerAlongRun η (T.pl.t (k + 1)) := hrun.steering
  obtain ⟨hη, hst2⟩ := hst
  set V : Set R2 := Metric.ball (0 : R2) (g.R₀ / 2) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)
  have hHP : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have : Ring3D.halfPlane (3 * g.r₀ / 4) = {x : R2 | -(3 * g.r₀ / 4) < x 1} := rfl
    rw [this]; exact isOpen_lt continuous_const
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous)
  have hV : IsOpen V := Metric.isOpen_ball.inter hHP
  have hmemV : ∀ x : R2, ‖x‖ < g.R₀ / 2 → x ∈ V := fun x hx ↦ by
    refine ⟨by simpa using hx, ?_⟩
    change -(3 * g.r₀ / 4) < x 1
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have := (abs_le.mp h2).1; linarith
  have h0V : (0 : R2) ∈ V :=
    hmemV 0 (by simp only [norm_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; positivity)
  set F : ℝ → R2 → R2 := fun u x ↦
      (deriv T.pl.ψ u * (g.rc T.xc u / (g.rc T.xc u + x 1))) • Frame.rotJ x
  have hvStS : ∀ u ∈ J, ∀ x ∈ V, T.vStS u x = F u x := by
    intro u hu x hx
    obtain ⟨hv, -, -⟩ := hst2 u ⟨(hJ0 u hu).1, hu.2⟩
    have hx' : ‖x‖ ≤ g.R₀ / 2 := by
      have := hx.1; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
    change T.vSt u (T.xc u + x) = F u x
    rw [hv]; exact (ReducedSystem.vSt_eq_rotation_near_node g η hη T.xc
        T.pl.ψ u (hxcs u hu)).1 x hx'
  have hrotJ : ContDiff ℝ ∞ (fun x : R2 ↦ Frame.rotJ x) := by
    have : (fun x : R2 ↦ Frame.rotJ x) = fun x ↦ (Tower.Jop : R2 →L[ℝ] R2) x := by
      funext x; ext i; fin_cases i <;>
          simp [Frame.rotJ, Tower.Jop, e, EuclideanSpace.inner_single_left]
    rw [this]; exact Tower.Jop.contDiff
  have hFC : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (J ×ˢ V) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ deriv T.pl.ψ z.1) (J ×ˢ V) :=
      hdψ.comp contDiffOn_fst fun z hz ↦ (mem_prod.mp hz).1
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.rc T.xc z.1) (J ×ˢ V) :=
      hrcC.comp contDiffOn_fst fun z hz ↦ (mem_prod.mp hz).1
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.2 : R2) 1) (J ×ˢ V) :=
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    have hden : ∀ z ∈ J ×ˢ V, g.rc T.xc z.1 + (z.2 : R2) 1 ≠ 0 := by
      intro z hz
      obtain ⟨hu, hx⟩ := mem_prod.mp hz
      have hrc : g.r₀ / 2 ≤ g.rc T.xc z.1 :=
        (ReducedSystem.pd_PsiSt_near_node g η hη T.xc T.pl.ψ z.1 (hxcs z.1 hu)).2.2.1
      have hx1 : |(z.2 : R2) 1| ≤ ‖z.2‖ := by
        have := PiLp.norm_apply_le z.2 1; rwa [Real.norm_eq_abs] at this
      have hxn : ‖z.2‖ < g.R₀ / 2 := by have := hx.1; rwa [Metric.mem_ball, dist_zero_right] at this
      have := (abs_le.mp hx1).1; apply ne_of_gt; linarith
    have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Frame.rotJ z.2) (J ×ˢ V) :=
      (hrotJ.comp contDiff_snd).contDiffOn
    exact ((h1.mul (h2.div (h2.add h3) hden)).smul h4)
  set G : ℝ → R2 → R2 := fun u x ↦ T.pl.uL 0 u x + ∑ i ∈ Finset.Ico 1 k, T.pl.uL i u x with hGdef
  have hbase :=
    (fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 1))
        (hk0.trans hk1) hT1T).2.2
  have hsub : J ×ˢ V ⊆ Icc 0 (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) :=
    prod_mono (Icc_subset_Icc hk0.le le_rfl) fun x hx ↦ hx.2
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (J ×ˢ V) := by
    rw [contDiffOn_euclidean]
    intro c
    have hb : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL 0 z.1 z.2 c) (J ×ˢ V) := (hbase c).mono hsub
    have hlay : ∀ i ∈ Finset.Ico 1 k,
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL i z.1 z.2 c) (J ×ˢ V) := by
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have hcut := (fanBridge_layer_cut NStar Cr Cg thr4 Kth hKth hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
        T hT hΘ i hi'.1 (k + 1) (by omega) (by omega)).2.2 c
      have htIn : T.pl.tIn i ≤ T.pl.t k := by
        change T.pl.t (i - 1) ≤ T.pl.t k; exact hmono (by omega)
      refine (hcut.mono (t := J ×ˢ V) fun z hz ↦
        ⟨(mem_prod.mp hz).1.2, (mem_prod.mp hz).2.2⟩).congr fun z hz ↦ ?_
      exact (ite_eq_left (htIn.trans (mem_prod.mp hz).1.1)).symm
    have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (∑ i ∈ Finset.Ico 1 k, T.pl.uL i z.1 z.2) c) (J ×ˢ V) := by
      refine (ContDiffOn.sum fun i hi ↦ hlay i hi).congr fun z _ ↦ ?_
      change (WithLp.ofLp (∑ i ∈ Finset.Ico 1 k, T.pl.uL i z.1 z.2)) c = ∑ i ∈ Finset.Ico 1 k,
          (T.pl.uL i z.1 z.2) c
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact (hb.add hsum).congr fun z _ ↦ by simp only [hGdef, PiLp.add_apply]
  have hVltEq : ∀ z ∈ J ×ˢ V, T.Vlt k z.1 z.2 = F z.1 z.2 + G z.1 z.2 := by
    intro z hz
    obtain ⟨hu, hx⟩ := mem_prod.mp hz
    unfold Tower.TowerData.Vlt
    rw [hvStS z.1 hu z.2 hx, hGdef, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
  have hVlt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.Vlt k z.1 z.2) (J ×ˢ V) :=
    (hFC.add hG).congr hVltEq
  have hslice :=
    (EulerBlowup.Kit.fderiv_slice_contDiffOn_open (fun u x ↦ T.Vlt k u x) (T.pl.t k)
        (T.pl.t (k + 1)) hk1 V hV hVlt).2
  have hrelC : ContDiffOn ℝ ∞ (T.nodeRel k) J := by
    have htIn : T.pl.tIn k ≤ T.pl.t k := by change T.pl.t (k - 1) ≤ T.pl.t k; exact hmono (by omega)
    exact ((hΘ.node k).mono fun u hu ↦ ⟨htIn.trans (And.left hu), (hJ0 u hu).2⟩).sub hxcC
  have hM1 : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (T.Vlt k u) (T.nodeRel k u)) J :=
    hslice.comp (contDiffOn_id.prodMk hrelC) fun u hu ↦ ⟨hu, hmemV _ (hrel u hu)⟩
  have hM0 : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (T.Vlt k u) 0) J :=
    hslice.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, h0V⟩
  have hMeq : ∀ u ∈ J, (T.nbg k u).D u - T.pl.Dlt k u = fderiv ℝ (T.Vlt k u) (T.nodeRel k u) -
      fderiv ℝ (T.Vlt k u) 0 := by
    intro u hu
    obtain ⟨hsj, hdiff⟩ := fanBridge_E_rows_s_asm_6_aux_E3g NStar Cr Cg thr4 Kth hKth hNring hΘ.cg K
        hK χ₀ hχ η T hT k k hk (by omega) u hu
    have htIn : T.pl.tIn k ≤ u := by
      have : T.pl.t (k - 1) ≤ T.pl.t k := hmono (by omega)
      exact this.trans hu.1
    obtain ⟨hD, -, hgrad, hDlt⟩ :=
      fanBridge_E_rows_s_asm_6_aux_nbgU_grad T k u u ⟨htIn, le_rfl⟩ hsj hdiff
    rw [hD, hgrad 0, add_zero, ← hDlt, hgrad, add_neg_cancel]
  have hM : ContDiffOn ℝ ∞ (fun u ↦ (T.nbg k u).D u - T.pl.Dlt k u) J := (hM1.sub hM0).congr hMeq
  have hGp := fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kth hKth hNring hΘ.cg hΘ.cutR
    k hk k hk le_rfl
  obtain ⟨-, -, -, hxiC, hxi0, -⟩ := hGp
  have htInk : T.pl.tIn k ≤ T.pl.t k := by change T.pl.t (k - 1) ≤ T.pl.t k; exact hmono (by omega)
  have hJsub' : J ⊆ Icc (T.pl.tIn k) (T.pl.t (k + 1)) := Icc_subset_Icc htInk le_rfl
  have hNk : T.pl.N k ≠ 0 := by
    have := (hxi0 (T.pl.t k) ⟨htInk, hk1.le⟩).1
    intro h; apply this; unfold Tower.TowerData.xi; rw [h, zero_smul]
  have hxiNeq : ∀ u, T.pl.xiN k u = (T.pl.N k)⁻¹ • T.pl.xi k u := fun u ↦ by
    unfold Tower.TowerData.xi; rw [smul_smul, inv_mul_cancel₀ hNk, one_smul]
  have hxiNC : ContDiffOn ℝ ∞ (fun u ↦ T.pl.xiN k u) J := by
    have : (fun u ↦ T.pl.xiN k u) = fun u ↦ (T.pl.N k)⁻¹ • T.pl.xi k u := funext hxiNeq
    rw [this]; exact (hxiC.mono hJsub').const_smul _
  have hxiN0 : ∀ u ∈ J, T.pl.xiN k u ≠ 0 := fun u hu ↦ (hxi0 u (hJsub' hu)).2
  have hw : ContDiffOn ℝ ∞ (fun u ↦ unitVec (T.pl.xiN k u)) J := by
    unfold unitVec
    refine ContDiffOn.fun_smul ?_ hxiNC
    refine (contDiffOn_const.div (hxiNC.norm ℝ fun u hu ↦ hxiN0 u hu) fun u hu ↦ ?_)
    exact (norm_pos_iff.2 (hxiN0 u hu)).ne'
  have hperp : ContDiff ℝ ∞ (fun v : R2 ↦ perp v) := by
    have : (fun v : R2 ↦ perp v) = fun v ↦ (Tower.Jop : R2 →L[ℝ] R2) v := by
      funext v; ext i; fin_cases i <;> simp [perp, Tower.Jop, e, EuclideanSpace.inner_single_left]
    rw [this]; exact Tower.Jop.contDiff
  have hwp : ContDiffOn ℝ ∞ (fun u ↦ perp (unitVec (T.pl.xiN k u))) J := hperp.comp_contDiffOn hw
  exact (hw.inner ℝ (hM.clm_apply hwp)).neg

/-- Tables of entry bounds for the velocity gradients of the layers, from their time rows. -/
theorem fanBridge_E_rows_s_asm_7_aux_tables (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (n : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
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
    (hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∃ (Lf : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) (Ab : ℕ → ℕ → ℝ),
      (∀ i, 1 ≤ i → ∀ p k : ℕ, B i p k = CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
        CfR Cr K hK χ₀ hχ T i (p + k) * Lf i ^ p *
          T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p + k : ℕ) : ℝ)) ∧
      (∀ i, 1 ≤ i → ∀ k : ℕ, Ab i k =
        (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
          CfR Cr K hK χ₀ hχ T i (p + k)) *
          (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ)) ∧
      (∀ p k : ℕ, B 0 p k = Ab 0 k) ∧ (∀ k k' : ℕ, Ab 0 k = Ab 0 k') ∧
      (∀ i, 1 ≤ i → ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn i <
        t → ∀ c : Fin 2,
          Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
            (SolutionConstruction.Designed.dtj p (fun τ y ↦
              if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t) ≤
              ENNReal.ofReal (B i p k)) ∧
      (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ c : Fin 2,
          Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k
            (SolutionConstruction.Designed.dtj p (fun τ y ↦
              if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) t) ≤
              ENNReal.ofReal (B 0 p k)) ∧
      (∀ i p k, 0 ≤ B i p k) ∧ (∀ i k, 0 ≤ Ab i k) ∧ (∀ i, 0 ≤ Lf i) ∧ (∀ i, 1 ≤ max (Lf i) 1) ∧
      (∀ i, 1 ≤ i → SolutionConstruction.Reg.rate T.pl Cg i ≤ Lf i ∧ Lf i ≤ Kc * envU Cg T n i ∧
          ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
          Ls ≤ Kc * (envU Cg T n i + T.pl.psi0 (i + 1) * T.pl.sigmaFlat i) ∧
            Ls' ≤ Kc * RndGrow Cg T n i ∧ Lv ≤ Kc * LvPin Cg T i ∧ Lv' ≤ Kc * LvGrow Cg T i ∧
            LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n i (Lf i) Ls Ls' Lv Lv') ∧
      (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ w : ℝ, 1 ≤ w → B 0 p k ≤ Ab 0 k * w) ∧
      (∀ i, 1 ≤ i → ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ w : ℝ, 1 ≤ w →
        B i p k ≤ Ab i k * (max (Lf i) 1 ^ p * w)) := by
  classical
  obtain ⟨Kc, hKc1, hlay⟩ := hsites
  obtain ⟨Cb, hCb0, hbT⟩ := baseLayer_dtj_cnorm_le_uniform_ring T n hbase
  have hlay' : ∀ m : ℕ, ∃ L Ls Ls' Lv Lv' : ℝ,
      (1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧
      0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      L ≤ Kc * envU Cg T n m ∧ Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv') ∧ (m = 0 → L = 0) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨L, Ls, Ls', Lv, Lv', h⟩ := hlay m hm
      exact ⟨L, Ls, Ls', Lv, Lv', fun _ ↦ h, fun h0 ↦ absurd h0 (by omega)⟩
    · exact ⟨0, 0, 0, 0, 0, fun h ↦ absurd h hm, fun _ ↦ rfl⟩
  choose Lf Lsf Ls'f Lvf Lv'f hL hL0 using hlay'
  have hCf0 : ∀ i j, 0 ≤ CfR Cr K hK χ₀ hχ T i j := by
    intro i j
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β
      (max (Cr (T.pl.P i).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hrate0 : ∀ i, 1 ≤ i → 0 ≤ SolutionConstruction.Reg.rate T.pl Cg i := by
    intro i hi
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hN1 i hi)) _) (Real.sqrt_nonneg _)
  have hLf0 : ∀ i, 0 ≤ Lf i := by grind
  have hlg0 : ∀ i, 1 ≤ i → ∀ c : ℝ, 0 ≤ Real.log (T.pl.N i) ^ c :=
    fun i hi c ↦ Real.rpow_nonneg (Real.log_nonneg (hN1 i hi)) _
  have hnu0 : ∀ i, 1 ≤ i → 0 ≤ T.pl.nu i := by
    intro i hi; unfold Tower.TowerData.nu
    exact mul_nonneg (zero_le_one.trans (hN1 i hi)) (Real.sqrt_nonneg _)
  have hθ0 : ∀ i, 0 ≤ (T.pl.P i).thetaPark := by
    intro i; unfold Layer.LayerParams.thetaPark; exact (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hNp0 : ∀ i, 1 ≤ i → ∀ c : ℝ, 0 ≤ T.pl.N i ^ c :=
    fun i hi c ↦ Real.rpow_nonneg (zero_le_one.trans (hN1 i hi)) _
  refine ⟨Kc, hKc1, Lf,
    fun i p k ↦
      if 1 ≤
      i then
      CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
       (p + k) * Lf i ^ p *
        T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p + k : ℕ) : ℝ) else Cb,
    fun i k ↦
      if 1 ≤
      i then (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
              CfR Cr K hK χ₀ hχ T i (p + k)) *
        (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ) else Cb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLf0, fun i ↦ le_max_right _ _, ?_, ?_, ?_⟩
  · intro i hi p k; simp only [ite_eq_left hi]
  · intro i hi k; simp only [ite_eq_left hi]
  · intro p k; simp
  · intro k k'; simp
  · intro i hi p hp k _ t ht hti c
    simp only [ite_eq_left hi]
    exact (hL i hi).2.2.2.2.2.2.2.2.2.2.fieldV p (by omega) k t ht hti c
  · intro p hp k hk t ht c
    simp only [show ¬ (1 ≤ 0) from by omega, ite_false]
    exact (hbT p hp k hk t ht).2.2 c
  · intro i p k
    by_cases hi : 1 ≤ i
    · simp only [ite_eq_left hi]
      exact mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (hCf0 i _) (hlg0 i hi _)) (pow_nonneg (hLf0 i) _))
        (hnu0 i hi)) (hθ0 i)) (hNp0 i hi _)
    · simp only [ite_eq_right hi]; exact hCb0
  · intro i k
    by_cases hi : 1 ≤ i
    · simp only [ite_eq_left hi]
      exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hCf0 i _) (hlg0 i hi _))
        (mul_nonneg (hnu0 i hi) (hθ0 i))) (hNp0 i hi _)
    · simp only [ite_eq_right hi]; exact hCb0
  · intro i hi
    obtain ⟨h1, h2, h2', h3, h3', h4, h5, h5', h6, h6', h7⟩ := hL i hi
    exact ⟨h1, h4, Lsf i, Ls'f i, Lvf i, Lv'f i, h2, h2', h3, h3', h5, h5', h6, h6', h7⟩
  · intro p _ k _ w hw
    simp only [show ¬ (1 ≤ 0) from by omega, ite_false]
    calc Cb = Cb * 1 := (mul_one _).symm
      _ ≤ Cb * w := mul_le_mul_of_nonneg_left hw hCb0
  · intro i hi p hp k _ w hw
    simp only [ite_eq_left hi]
    have hS0 : 0 ≤ ∑ p' ∈ Finset.range (n + 2),
        CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + k) :=
      Finset.sum_nonneg fun p' _ ↦ mul_nonneg (hCf0 i _) (hlg0 i hi _)
    have hterm : CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
        CfR Cr K hK χ₀ hχ T i (p + k) ≤
        ∑ p' ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^
          CfR Cr K hK χ₀ hχ T i (p' + k) :=
      Finset.single_le_sum (f := fun p' ↦
        CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + k))
        (fun p' _ ↦ mul_nonneg (hCf0 i _) (hlg0 i hi _)) (Finset.mem_range.2 (by omega))
    have hLpow : Lf i ^ p ≤ max (Lf i) 1 ^ p := pow_le_pow_left₀ (hLf0 i) (le_max_left _ _) _
    have hNpow : T.pl.N i ^ ((p + k : ℕ) : ℝ) ≤ T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (hN1 i hi)
        (by exact_mod_cast (show p + k ≤ n + 1 + k by omega))
    have hΛ0 : 0 ≤ max (Lf i) 1 ^ p := pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    have hnuθ : 0 ≤ T.pl.nu i * (T.pl.P i).thetaPark := mul_nonneg (hnu0 i hi) (hθ0 i)
    calc CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k) *
          Lf i ^ p * T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p + k : ℕ) : ℝ)
        = (CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k)) *
          Lf i ^ p * (T.pl.nu i * (T.pl.P i).thetaPark) *
            T.pl.N i ^ ((p + k : ℕ) : ℝ) * 1 := by ring
      _ ≤ (∑ p' ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^
          CfR Cr K hK χ₀ hχ T i (p' + k)) *
            max (Lf i) 1 ^ p * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
              ((n + 1 + k : ℕ) : ℝ) * w := by
          apply mul_le_mul _ hw zero_le_one
          · exact mul_nonneg (mul_nonneg (mul_nonneg hS0 hΛ0) hnuθ) (hNp0 i hi _)
          apply mul_le_mul _ hNpow (hNp0 i hi _) (mul_nonneg (mul_nonneg hS0 hΛ0) hnuθ)
          apply mul_le_mul_of_nonneg_right _ hnuθ
          exact mul_le_mul hterm hLpow (pow_nonneg (hLf0 i) _) hS0
      _ = _ := by ring

/-- Tables of entry bounds for the swirl gradients of the layers. -/
theorem fanBridge_E_rows_s_asm_7_aux_tablesG (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (n : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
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
    (hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∃ (Lf : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) (Ab : ℕ → ℕ → ℝ),
      (∀ i, 1 ≤ i → ∀ p k : ℕ, B i p k = CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
        CfR Cr K hK χ₀ hχ T i (p + k) * Lf i ^ p *
          (T.pl.P i).thetaPark * T.pl.N i ^ ((p + k : ℕ) : ℝ)) ∧
      (∀ i, 1 ≤ i → ∀ k : ℕ, Ab i k =
        (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
          CfR Cr K hK χ₀ hχ T i (p + k)) *
          (T.pl.P i).thetaPark * T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ)) ∧
      (∀ p k : ℕ, B 0 p k = Ab 0 k) ∧ (∀ k k' : ℕ, Ab 0 k = Ab 0 k') ∧
      (∀ i, 1 ≤ i → ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn i < t →
          Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
            if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t) ≤
            ENNReal.ofReal (B i p k)) ∧
      (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ t ∈ Ico 0 T.pl.Tstar,
          Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
            if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤ ENNReal.ofReal (B 0 p k)) ∧
      (∀ i p k, 0 ≤ B i p k) ∧ (∀ i k, 0 ≤ Ab i k) ∧ (∀ i, 0 ≤ Lf i) ∧ (∀ i, 1 ≤ max (Lf i) 1) ∧
      (∀ i, 1 ≤ i → SolutionConstruction.Reg.rate T.pl Cg i ≤ Lf i ∧ Lf i ≤ Kc * envU Cg T n i ∧
          ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
          LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n i (Lf i) Ls Ls' Lv Lv') ∧
      (∀ p ≤ n + 1, ∀ k ≤ n + 3, ∀ w : ℝ, 1 ≤ w → B 0 p k ≤ Ab 0 k * w) ∧
      (∀ i, 1 ≤ i → ∀ p ≤ n + 1, ∀ k ≤ 2 * n + 4, ∀ w : ℝ, 1 ≤ w →
        B i p k ≤ Ab i k * (max (Lf i) 1 ^ p * w)) := by
  classical
  obtain ⟨Kc, hKc1, hlay⟩ := hsites
  obtain ⟨Cb, hCb0, hbT⟩ := baseLayer_dtj_cnorm_le_uniform_ring T n hbase
  have hlay' : ∀ m : ℕ, ∃ L Ls Ls' Lv Lv' : ℝ,
      (1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧
      0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      L ≤ Kc * envU Cg T n m ∧ Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv') ∧ (m = 0 → L = 0) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨L, Ls, Ls', Lv, Lv', h⟩ := hlay m hm
      exact ⟨L, Ls, Ls', Lv, Lv', fun _ ↦ h, fun h0 ↦ absurd h0 (by omega)⟩
    · exact ⟨0, 0, 0, 0, 0, fun h ↦ absurd h hm, fun _ ↦ rfl⟩
  choose Lf Lsf Ls'f Lvf Lv'f hL hL0 using hlay'
  have hCf0 : ∀ i j, 0 ≤ CfR Cr K hK χ₀ hχ T i j := by
    intro i j
    obtain ⟨Ccr, h0, -⟩ := Classical.choose_spec (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β
      (max (Cr (T.pl.P i).β) 0) (le_max_right _ _) χ₀ hχ)
    exact (h0 j).1
  have hrate0 : ∀ i, 1 ≤ i → 0 ≤ SolutionConstruction.Reg.rate T.pl Cg i := by
    intro i hi
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hN1 i hi)) _) (Real.sqrt_nonneg _)
  have hLf0 : ∀ i, 0 ≤ Lf i := by grind
  have hlg0 : ∀ i, 1 ≤ i → ∀ c : ℝ, 0 ≤ Real.log (T.pl.N i) ^ c :=
    fun i hi c ↦ Real.rpow_nonneg (Real.log_nonneg (hN1 i hi)) _
  have hθ0 : ∀ i, 0 ≤ (T.pl.P i).thetaPark := by
    intro i; unfold Layer.LayerParams.thetaPark; exact (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hNp0 : ∀ i, 1 ≤ i → ∀ c : ℝ, 0 ≤ T.pl.N i ^ c :=
    fun i hi c ↦ Real.rpow_nonneg (zero_le_one.trans (hN1 i hi)) _
  refine ⟨Kc, hKc1, Lf,
    fun i p k ↦
      if 1 ≤
      i then
      CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
       (p + k) * Lf i ^ p *
        (T.pl.P i).thetaPark * T.pl.N i ^ ((p + k : ℕ) : ℝ) else Cb,
    fun i k ↦
      if 1 ≤
      i then (∑ p ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
              CfR Cr K hK χ₀ hχ T i (p + k)) *
        (T.pl.P i).thetaPark * T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ) else Cb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLf0, fun i ↦ le_max_right _ _, ?_, ?_, ?_⟩
  · intro i hi p k; simp only [ite_eq_left hi]
  · intro i hi k; simp only [ite_eq_left hi]
  · intro p k; simp
  · intro k k'; simp
  · intro i hi p hp k _ t ht hti
    simp only [ite_eq_left hi]
    exact (hL i hi).2.2.2.2.2.2.2.2.2.2.fieldTh p (by omega) k t ht hti
  · intro p hp k hk t ht
    simp only [show ¬ (1 ≤ 0) from by omega, ite_false]
    exact (hbT p hp k hk t ht).1
  · intro i p k
    by_cases hi : 1 ≤ i
    · simp only [ite_eq_left hi]
      exact mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (hCf0 i _) (hlg0 i hi _)) (pow_nonneg (hLf0 i) _)) (hθ0 i))
          (hNp0 i hi _)
    · simp only [ite_eq_right hi]; exact hCb0
  · intro i k
    by_cases hi : 1 ≤ i
    · simp only [ite_eq_left hi]
      exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun p _ ↦
          mul_nonneg (hCf0 i _) (hlg0 i hi _)) (hθ0 i)) (hNp0 i hi _)
    · simp only [ite_eq_right hi]; exact hCb0
  · intro i hi
    obtain ⟨h1, h2, h2', h3, h3', h4, _, _, _, _, h7⟩ := hL i hi
    exact ⟨h1, h4, Lsf i, Ls'f i, Lvf i, Lv'f i, h2, h2', h3, h3', h7⟩
  · intro p _ k _ w hw
    simp only [show ¬ (1 ≤ 0) from by omega, ite_false]
    calc Cb = Cb * 1 := (mul_one _).symm
      _ ≤ Cb * w := mul_le_mul_of_nonneg_left hw hCb0
  · intro i hi p hp k _ w hw
    simp only [ite_eq_left hi]
    have hS0 : 0 ≤ ∑ p' ∈ Finset.range (n + 2),
        CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + k) :=
      Finset.sum_nonneg fun p' _ ↦ mul_nonneg (hCf0 i _) (hlg0 i hi _)
    have hterm : CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^
        CfR Cr K hK χ₀ hχ T i (p + k) ≤
        ∑ p' ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^
          CfR Cr K hK χ₀ hχ T i (p' + k) :=
      Finset.single_le_sum (f := fun p' ↦
        CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + k))
        (fun p' _ ↦ mul_nonneg (hCf0 i _) (hlg0 i hi _)) (Finset.mem_range.2 (by omega))
    have hLpow : Lf i ^ p ≤ max (Lf i) 1 ^ p := pow_le_pow_left₀ (hLf0 i) (le_max_left _ _) _
    have hNpow : T.pl.N i ^ ((p + k : ℕ) : ℝ) ≤ T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (hN1 i hi)
        (by exact_mod_cast (show p + k ≤ n + 1 + k by omega))
    have hΛ0 : 0 ≤ max (Lf i) 1 ^ p := pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    calc CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k) *
          Lf i ^ p * (T.pl.P i).thetaPark * T.pl.N i ^ ((p + k : ℕ) : ℝ)
        = (CfR Cr K hK χ₀ hχ T i (p + k) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p + k)) *
          Lf i ^ p * (T.pl.P i).thetaPark *
            T.pl.N i ^ ((p + k : ℕ) : ℝ) * 1 := by ring
      _ ≤ (∑ p' ∈ Finset.range (n + 2), CfR Cr K hK χ₀ hχ T i (p' + k) * Real.log (T.pl.N i) ^
          CfR Cr K hK χ₀ hχ T i (p' + k)) *
            max (Lf i) 1 ^ p * (T.pl.P i).thetaPark * T.pl.N i ^ ((n + 1 + k : ℕ) : ℝ) * w := by
          apply mul_le_mul _ hw zero_le_one
          · exact mul_nonneg (mul_nonneg (mul_nonneg hS0 hΛ0) (hθ0 i)) (hNp0 i hi _)
          apply mul_le_mul _ hNpow (hNp0 i hi _) (mul_nonneg (mul_nonneg hS0 hΛ0) (hθ0 i))
          apply mul_le_mul_of_nonneg_right _ (hθ0 i)
          exact mul_le_mul hterm hLpow (pow_nonneg (hLf0 i) _) hS0
      _ = _ := by ring

/-- `0 < N^(-2+2β) P < 1/6`. -/
theorem fanBridge_E_rows_s_asm_7_aux_sizeSmall (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (l : ℕ) (hl1 : 1 ≤ l) :
    0 < T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ∧
    T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l < 1 / 6 := by
  obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l hl1
  have hβle : T.betaL l ≤ 1 / 80 := (T.pl.P l).β_le
  have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hN1 : 1 ≤ T.pl.N l := he1.trans hNe
  have hNpos : 0 < T.pl.N l := lt_of_lt_of_le one_pos hN1
  have hlog1 : 1 ≤ Real.log (T.pl.N l) := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hG : T.gaugeL Cg l = Real.log (T.pl.N l) ^ (Cg (T.betaL l)) := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [hNl]; rfl
  have hGpos : 0 < T.gaugeL Cg l := by rw [hG]; exact Real.rpow_pos_of_pos (by linarith) _
  refine ⟨mul_pos (Real.rpow_pos_of_pos hNpos _) hGpos, ?_⟩
  have hGle : T.gaugeL Cg l ≤ T.pl.N l ^ (T.betaL l / 4) := hgauge
  have h1 : T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤
      T.pl.N l ^ (-2 + 9 / 4 * T.betaL l) := by
    calc T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l
        ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.pl.N l ^ (T.betaL l / 4) :=
          mul_le_mul_of_nonneg_left hGle (Real.rpow_nonneg hNpos.le _)
      _ = T.pl.N l ^ (-2 + 9 / 4 * T.betaL l) := by rw [← Real.rpow_add hNpos]; ring_nf
  have h2 : T.pl.N l ^ (-2 + 9 / 4 * T.betaL l) ≤ T.pl.N l ^ (-(197 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h3 : T.pl.N l ^ (-(197 / 100 : ℝ)) ≤ (Real.exp 1) ^ (-(197 / 100 : ℝ)) := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_neg (Real.exp_pos 1).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos 1) _)
      (Real.rpow_le_rpow (Real.exp_pos 1).le hNe (by norm_num))
  have h4 : (Real.exp 1) ^ (-(197 / 100 : ℝ)) < 1 / 6 := by cega
  linarith

/-- Inside stage `k` the node offsets are at most `N^(-2+2β) P`. -/
private theorem fanBridge_E_rows_s_asm_7_aux_distClosed (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k + 1) :
    ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel l u‖ ≤
      T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have htIn : T.pl.tIn l ≤ T.pl.t k := by
    rw [show T.pl.tIn l = T.pl.t (l - 1) from rfl]; exact hSF.t_strictMono.monotone (by omega)
  have hI : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
    ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self (k + 1))).le⟩
  have hIL := (hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hI l hl1 hlk).1
  exact fun u hu ↦ hIL.Lnode.dist u ⟨htIn.trans hu.1, hu.2⟩

/-- Inside stage `k` the node offsets are below `R₀ / 2`. -/
theorem fanBridge_E_rows_s_asm_7_aux_relSmall (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (k : ℕ) (hk : 1 ≤ k) (l : ℕ) (hl1 : 1 ≤ l)
    (hlk : l ≤ k + 1) :
    ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel l u‖ < g.R₀ / 2 := by
  intro u hu
  have h1 := fanBridge_E_rows_s_asm_7_aux_distClosed NStar Cr Cg K hK χ₀ hχ η T hT k
      hk l hl1 hlk u hu
  have h2 := (fanBridge_E_rows_s_asm_7_aux_sizeSmall NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle l hl1).2
  have h3 := g.one_le_R₀
  linarith

/-- Stage facts for the fan bridge rows: smooth cut-off layers, `N ≥ 1` and fan weights at least
1. -/
theorem fanBridge_E_rows_s_asm_7_aux_stage (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (k : ℕ) (hk : 1 ≤ k) (lam : ℕ)
    (hlam : lam ≤ k)
    {a' b' : ℝ} (hka : T.pl.t k < a') (hbk : b' < T.pl.t (k + 1)) (l : ℕ) (hlk : l ≤ k + 1) :
    0 < a' ∧ T.pl.t (k + 1) < T.pl.Tstar ∧
    (∀ t ∈ Icc a' b', g.NodeOK (T.xc t)) ∧
    T.pl.tIn 0 ≤ 0 ∧
    (∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if T.pl.tIn 0 ≤ z.1 then T.pl.uL 0 z.1 z.2 c' else 0)
      (Icc 0 (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) ∧
    (∀ i ∈ Finset.Ico 1 l, 0 ≤ T.pl.tIn i ∧ T.pl.tIn i < a' ∧
      ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 z.2 c' else 0)
        (Icc (T.pl.tIn i) (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) ∧
    (∀ i, 1 ≤ i → 1 ≤ T.pl.N i) ∧
    (∀ p, 1 ≤ T.pl.Ufan lam k p) := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hTst : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htk : 0 < T.pl.t k := by rw [← ht0]; exact hSF.t_strictMono (by omega)
  have ha0 : 0 < a' := htk.trans hka
  have hT1 : 0 < T.pl.t (k + 1) := htk.trans (hSF.t_strictMono (Nat.lt_succ_self k))
  have htIn0 : T.pl.tIn 0 ≤ 0 := by
    rw [show T.pl.tIn 0 = T.pl.t (0 - 1) from rfl, Nat.zero_sub, ht0]
  obtain ⟨thr4, Kc9, hKc9, hNring⟩ := hΘ.nring
  obtain ⟨-, hϖmono, hpos, -, -, -, -, hown, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hϖ0 := fanBridge_E_rows_s_unq_4_aux_varpi0 NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨ha0, hTst, ?_, htIn0, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (fanBridge_E_rows_s_asm_6_aux_xcOK NStar Cr Cg K hK χ₀ hχ T hT hΘ t ⟨ha0.le.trans ht.1,
        (ht.2.trans_lt hbk).trans hTst⟩).2
  · intro c'
    have h :=
      (fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 1)) hT1 hTst).2.2 c'
    refine h.congr fun z hz ↦ ?_
    have hz1 : 0 ≤ z.1 := (mem_prod.1 hz).1.1
    simp only [ite_eq_left (htIn0.trans hz1)]
  · intro i hi
    obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
    have htIn : T.pl.tIn i = T.pl.t (i - 1) := rfl
    refine ⟨?_, ?_, fun c' ↦ ?_⟩
    · rw [htIn, ← ht0]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
    · rw [htIn]; exact lt_of_le_of_lt (hSF.t_strictMono.monotone (by omega)) hka
    · have h := (fanBridge_layer_cut NStar Cr Cg thr4 Kc9 hKc9 hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
        T hT hΘ i hi1 (k + 1) (by omega) (by omega)).2.2 c'
      exact h.mono (prod_mono Icc_subset_Iic_self le_rfl)
  · intro i hi
    have h := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi).1
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact he1.trans h
  · intro p
    have h1 := hown lam k p hlam lam (Finset.mem_Icc.2 ⟨le_rfl, hlam⟩)
    have hψ : 0 < T.pl.psi0 (lam + 1) := (hpos lam).1
    have h2 : T.pl.varpiS lam ^ p ≤ T.pl.Ufan lam k p := le_of_mul_le_mul_left h1 hψ
    have h3 : 1 ≤ T.pl.varpiS lam := hϖ0.trans (hϖmono 0 lam (Nat.zero_le _))
    exact (one_le_pow₀ h3).trans h2

/-- Size and rows of the node offsets on a stage window. -/
theorem fanBridge_E_rows_s_asm_7_aux_disp (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (n : ℕ) (Csr : ℝ) (hCsr : 0 ≤ Csr) (hSR : ∀ k, 1 ≤ k → SiteRowsRing Cg T Csr k n) :
    ∃ D₁ : ℝ, 0 ≤ D₁ ∧ ∃ δ₁ : ℕ → ℝ, (∀ l, 0 ≤ δ₁ l ∧ δ₁ l ≤ D₁) ∧
      (∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
        δ₁ l ≤ D₁ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) ∧
      ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a' b') ∧
        (∀ u ∈ Icc a' b', ‖T.nodeRel l u‖ ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l) ∧
        0 < T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ∧
        T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l < 1 / 6 ∧
        ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ u ∈ Icc a' b',
          ‖iteratedDerivWithin a (T.nodeRel l) (Icc a' b') u‖ ≤ δ₁ l * T.pl.Ufan lam k a := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨D₁, hD₁0, δ₁, hδ₁bd, hδ₁N, hrows⟩ :=
    fanBridge_E_rows_s_unq_4_aux_dispShiftN2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle n Csr hCsr
  refine ⟨D₁, hD₁0, δ₁, hδ₁bd, hδ₁N, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l hl1 hlk hguard
  have hTst : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hk0 : 0 ≤ T.pl.t k := by rw [← ht0]; exact hSF.t_strictMono.monotone (Nat.zero_le k)
  have htIn : T.pl.tIn l ≤ T.pl.t k := by
    rw [show T.pl.tIn l = T.pl.t (l - 1) from rfl]; exact hSF.t_strictMono.monotone (by omega)
  have hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i := by
    intro i hi
    have h := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi).1
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact he1.trans h
  have hgL0 : ∀ i, 1 ≤ i → 0 ≤ T.gaugeL Cg i := by
    intro i hi
    have hNiP : T.pl.N i = (T.pl.P i).N := by simp [Tower.TowerData.N]; omega
    change 0 ≤ (T.pl.P i).gauge _
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNiP]; exact hN1 i hi)) _
  have hU0 : ∀ l' k' a', l' ≤ k' → 0 ≤ T.pl.Ufan l' k' a' :=
    fun l' k' a' h ↦ ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos l' k' a' h).le
  have hDR := fanBridge_E_rows_s_cyl_1_aux_dispRows T (hSR k hk) hCsr hN1 hgL0 hU0 hTst hk0 hΘ.node
      hΘ.xc l hlk htIn hka hab hbk hguard
  have hdc := fanBridge_E_rows_s_asm_7_aux_distClosed NStar Cr Cg K hK χ₀ hχ η T hT k hk l hl1 hlk
  have hsz := fanBridge_E_rows_s_asm_7_aux_sizeSmall NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle l hl1
  exact ⟨hDR.1, fun u hu ↦ hdc u ⟨hka.le.trans hu.1, hu.2.trans hbk.le⟩, hsz.1, hsz.2,
    fun a ha1 han u hu ↦ (hDR.2.2 a ha1 han u hu).trans (hrows k hk l hlk lam hlam a ha1 han)⟩

end SolutionConstruction
end Ring
end EulerBlowup
