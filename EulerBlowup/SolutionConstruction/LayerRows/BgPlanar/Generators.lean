/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Evolution.Tower.Layers
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.Layer.TimeRates.Corrector.TimeRows
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

public import EulerBlowup.SolutionConstruction.LayerRows.BgPlanar.PlainLayer

/-!
# Time rows of the generators of the background

Helpers for `timeReg_bgTimeData_ring`: rows of the velocity and scalar fields of an older layer seen
from the node of a younger one, by two-stage row transport, and of the node velocity. From them come
the rows of the generators of the background, the swirl, velocity and vorticity of layer `m`, and
the planar time data of the background of layer `m` (`timeReg_bgTimeData_ring_s_tr_5_aux_planarD`).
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

/-- Two-stage row transport for a scalar field read along two moving points. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_twoStageScalar (n kTop : ℕ)
    (cT : ℝ) (hcT : 0 ≤ cT)
    (hTr : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ (kTop + n) + n, ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ n →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
      ∀ i ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (cT * (∑ p ∈ Finset.range (i + 1),
            ∑ q ∈ Finset.range (i + 1 - p), A p (k + q)) * (1 + Na) ^ i))
    (hTrW : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Λ' : ℝ), 0 < Λ' → ∀ (Y' : ℝ), 0 ≤ Y' →
      (∀ l, 1 ≤ l → l ≤ n → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y' * Λ' ^ l) →
      ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (cT * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            A p (k + q) * Y' ^ q * Λ' ^ (i - p)) *
            (max 1 Y') ^ i))
    (F : ℝ → R2 → ℝ) (T₂ a b : ℝ) (ha0 : 0 ≤ a) (hab : a < b) (hb : b < T₂)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ))
    (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ n, ∀ k ≤ (kTop + n) + n, ∀ t ∈ Icc a b,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p F t) ≤
      ENNReal.ofReal (A p k))
    (xc β : ℝ → R2) (hxc : ContDiffOn ℝ ∞ xc (Icc a b)) (hβ : ContDiffOn ℝ ∞ β (Icc a b))
    (Xb : ℝ) (hXb : 0 ≤ Xb) (hxcRows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin q xc (Icc a b) t‖ ≤ Xb)
    (Λ Y : ℝ) (hΛ : 0 < Λ) (hY : 0 ≤ Y)
    (hβRows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin q β (Icc a b) t‖ ≤ Y * Λ ^ q) :
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦
        iteratedDerivWithin i (fun s ↦ F s ((xc s + β s) + x)) (Icc a b) t) ≤
        ENNReal.ofReal
          (cT *
            ((cT * (∑ p' ∈ Finset.range (i + 1),
              ∑ q' ∈ Finset.range (i + 1 - p'), A p' (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (cT * (∑ p' ∈ Finset.range (p + 1),
              ∑ q' ∈ Finset.range (p + 1 - p'), A p' ((k + q) + q')) * (1 + Xb) ^ p) *
              Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i) := by
  have hcut : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if (0 : ℝ) ≤ z.1 then F z.1 z.2 else 0)
      (Icc 0 T₂ ×ˢ univ) :=
    hsm.congr fun z hz ↦ ite_eq_left (Set.mem_prod.1 hz).1.1
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) :=
    hsm.mono (prod_mono (Icc_subset_Icc ha0 hb.le) le_rfl)
  have hrowsE : ∀ p ≤ n, ∀ k ≤ (kTop + n) + n, ∀ t ∈ Icc a b,
      Analysis.cnormOn univ k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k) := by
    intro p hp k hk t ht
    obtain ⟨-, heq, -⟩ := SolutionConstruction.timeReg_bgTimeData_aux_A2ii_pack (fun τ y ↦
        if (0 : ℝ) ≤ τ then F τ y else 0) F T₂ a b ha0 hab hb
      hcut (fun s hs x ↦ by rw [ite_eq_left (ha0.trans hs.1)]) p t ht
    have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) =
        SolutionConstruction.Designed.dtj p (fun τ y ↦ if (0 : ℝ) ≤ τ then F τ y else 0) t :=
          funext heq
    have hdtj : SolutionConstruction.Designed.dtj p (fun τ y ↦ if (0 : ℝ) ≤ τ then F τ y else 0) t =
        SolutionConstruction.Designed.dtj p F t := by
      funext x; unfold SolutionConstruction.Designed.dtj
      exact iteratedDerivWithin_congr (fun τ (hτ : τ ∈ Ici (0 : ℝ)) ↦ by
        simp only [ite_eq_left (show (0 : ℝ) ≤ τ from hτ)]) (ha0.trans ht.1)
    rw [Analysis.cnormOn_univ, e, hdtj]; exact hrows p hp k hk t ht
  set F₁ : ℝ → R2 → ℝ := fun s x ↦ F s (x + xc s) with hF₁
  set G : ℕ → ℕ → ℝ := fun p j ↦
    cT * (∑ p' ∈ Finset.range (p + 1), ∑ q' ∈ Finset.range (p + 1 - p'), A p' (j + q')) *
      (1 + Xb) ^ p with hG
  have hG0 : ∀ p j, 0 ≤ G p j := by
    intro p j; rw [hG]
    exact mul_nonneg (mul_nonneg hcT (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hA0 _ _)) (by positivity)
  have hrows1 : ∀ p ≤ n, ∀ j ≤ kTop + n, ∀ t ∈ Icc a b,
      Analysis.cnormOn univ j (fun x ↦ iteratedDerivWithin p (fun s ↦ F₁ s x) (Icc a b) t) ≤
        ENNReal.ofReal (G p j) := by
    intro p hp j hj t ht
    have h := hTr hab F xc univ univ isOpen_univ isOpen_univ (fun _ _ _ _ ↦ mem_univ _) hf hxc A
        hA0 hrowsE Xb hXb
      hxcRows p hp j hj t ht
    simpa [hF₁, hG] using h
  have hF₁sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F₁ z.1 z.2) (Icc a b ×ˢ univ) := by
    have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 + xc z.1) : ℝ × R2))
        (Icc a b ×ˢ univ) := by
      refine contDiffOn_fst.prodMk (contDiffOn_snd.add ?_)
      exact hxc.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.1 hz).1)
    have := hf.comp hmap (fun z hz ↦ ⟨(Set.mem_prod.1 hz).1, mem_univ _⟩)
    simpa [hF₁, Function.comp_def] using this
  intro i hi k hk t ht
  have h := hTrW hab F₁ β univ univ isOpen_univ isOpen_univ (fun _ _ _ _ ↦ mem_univ _) hF₁sm hβ G
      hG0 hrows1 Λ hΛ Y hY
    hβRows i hi k hk t ht
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s ((xc s + β s) + x)) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ F₁ s (x + β s)) (Icc a b) t := by
    funext x; congr 1; funext s; simp only [hF₁]; congr 1; abel
  rw [← Analysis.cnormOn_univ, e]
  simpa [hG] using h

/-- Rows of the velocity of an older layer seen from the node of a younger one. -/
private theorem timeReg_bgTimeData_ring_s_for_3_aux_olderVelW (n kTop : ℕ) (cT : ℝ)
    (hTrW : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Λ' : ℝ), 0 < Λ' → ∀ (Y' : ℝ), 0 ≤ Y' →
      (∀ l, 1 ≤ l → l ≤ n → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y' * Λ' ^ l) →
      ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (cT * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            A p (k + q) * Y' ^ q * Λ' ^ (i - p)) *
            (max 1 Y') ^ i))
    (Fl : ℝ → R2 → ℝ) (tInl T₂ a b : ℝ) (ha0 : 0 ≤ a) (hab : a < b) (hb : b < T₂) (hIn : tInl ≤ a)
    (V W : Set R2) (hV : IsOpen V) (hW : IsOpen W)
    (hcut : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if tInl ≤ z.1 then Fl z.1 z.2 else 0) (Icc 0 T₂ ×ˢ V))
    (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if tInl ≤ τ then Fl τ y else 0) t) ≤
        ENNReal.ofReal (A p k))
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) (hWV : ∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V)
    (Λ Y : ℝ) (hΛ : 0 < Λ) (hY : 0 ≤ Y)
    (hαrows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin q α (Icc a b) t‖ ≤ Y * Λ ^ q) :
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ Fl s (α s + x)) (Icc a b) t) ≤
        ENNReal.ofReal (cT * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          A p (k + q) * Y ^ q * Λ ^ (i - p)) *
          (max 1 Y) ^ i) := by
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fl z.1 z.2) (Icc a b ×ˢ V) := by
    refine (hcut.mono (prod_mono (Icc_subset_Icc ha0 hb.le) le_rfl)).congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change Fl s x = if tInl ≤ s then Fl s x else 0
    rw [ite_eq_left (hIn.trans hs.1)]
  have hrows' : ∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ Fl s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k) := by
    intro p hp k hk t ht
    have heq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ Fl s x) (Icc a b) t)
        (SolutionConstruction.Designed.dtj p (fun τ y ↦ if tInl ≤ τ then Fl τ y else 0) t) V := by
      intro x hx
      have hg : ContDiffOn ℝ ∞ (fun s ↦ if tInl ≤ s then Fl s x else 0) (Icc 0 T₂) :=
        hcut.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hx⟩)
      exact SolutionConstruction.timeReg_bgTimeData_aux_A2ii_transfer (fun s ↦ Fl s x) (fun s ↦
          if tInl ≤ s then Fl s x else 0) T₂ a b t
        ha0 hab hb hg (fun s hs ↦ by
          change Fl s x = if tInl ≤ s then Fl s x else 0; rw [ite_eq_left (hIn.trans hs.1)]) ht p
    rw [Evolution.cnormOn_congr hV heq k]; exact hrows p hp k hk t ht
  intro i hi k hk t ht
  have h := hTrW hab Fl α V W hV hW hWV hf hα A hA0 hrows' Λ hΛ Y hY hαrows i hi k hk t ht
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ Fl s (α s + x)) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ Fl s (x + α s)) (Icc a b) t := by grind
  rw [e]; exact h

/-- Rows of a scalar field of an older layer seen from the node of a younger one. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_olderScalarW (n kTop : ℕ) (cT : ℝ)
    (hTrW : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Λ' : ℝ), 0 < Λ' → ∀ (Y' : ℝ), 0 ≤ Y' →
      (∀ l, 1 ≤ l → l ≤ n → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y' * Λ' ^ l) →
      ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (cT * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            A p (k + q) * Y' ^ q * Λ' ^ (i - p)) *
            (max 1 Y') ^ i))
    (Fl : ℝ → R2 → ℝ) (tInl T₂ a b : ℝ) (ha0 : 0 ≤ a) (hab : a < b) (hb : b < T₂) (hIn : tInl ≤ a)
    (hcut : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if tInl ≤ z.1 then Fl z.1 z.2 else 0) (Icc 0 T₂ ×ˢ univ))
    (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ n, ∀ k ≤ kTop + n, ∀ t ∈ Icc a b,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if tInl ≤ τ then Fl τ y else 0) t) ≤
        ENNReal.ofReal (A p k))
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) (Λ Y : ℝ) (hΛ : 0 < Λ) (hY : 0 ≤ Y)
    (hαrows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin q α (Icc a b) t‖ ≤ Y * Λ ^ q) :
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ Fl s (α s + x)) (Icc a b) t) ≤
        ENNReal.ofReal (cT * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          A p (k + q) * Y ^ q * Λ ^ (i - p)) *
          (max 1 Y) ^ i) := by
  intro i hi k hk t ht
  have h := timeReg_bgTimeData_ring_s_for_3_aux_olderVelW n kTop cT hTrW Fl tInl T₂ a b ha0 hab hb
      hIn univ univ isOpen_univ
    isOpen_univ hcut A hA0 (fun p hp k hk t ht ↦ by
      rw [Analysis.cnormOn_univ]; exact hrows p hp k hk t ht) α hα
    (fun _ _ _ _ ↦ mem_univ _) Λ Y hΛ hY hαrows i hi k hk t ht
  rwa [Analysis.cnormOn_univ] at h

/-- Rows of the node velocity as a constant field. -/
private theorem timeReg_bgTimeData_ring_s_tr_5_auxW_nodeVelRows
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (c' : Fin 2) {a b : ℝ} (hab : a < b)
    (n : ℕ) (hα : ContDiffOn ℝ ∞ (T.node m) (Icc a b)) (Vn : ℕ → ℝ)
    (hαrows : ∀ q, 1 ≤ q → q ≤ n + 1 →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin q (T.node m) (Icc a b) t‖ ≤ Vn q) :
    ∀ i ≤ n, ∀ k : ℕ, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun _ : R2 ↦
        iteratedDerivWithin i (fun s ↦ -(derivWithin (T.node m) (Icc a b) s) c') (Icc a b) t) ≤
        ENNReal.ofReal (Vn (i + 1)) := by
  intro i hi k t ht
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hcomp : iteratedDerivWithin i (fun s ↦
      -(derivWithin (T.node m) (Icc a b) s) c') (Icc a b) t =
      -(iteratedDerivWithin (i + 1) (T.node m) (Icc a b) t) c' := by
    have hg : ContDiffOn ℝ ∞ (derivWithin (T.node m) (Icc a b)) (Icc a b) :=
      ((contDiffOn_infty_iff_derivWithin hU).1 hα).2
    have hl : (fun s ↦ -(derivWithin (T.node m) (Icc a b) s) c') =
        (-(EuclideanSpace.proj c' : R2 →L[ℝ] ℝ)) ∘ derivWithin (T.node m) (Icc a b) := by rfl
    rw [hl, iteratedDerivWithin_eq_iteratedFDerivWithin,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hg t ht) hU ht
        (by exact_mod_cast le_top),
      iteratedDerivWithin_succ', iteratedDerivWithin_eq_iteratedFDerivWithin]
    simp
  refine (Layer.time_rates_force_corr_ring_s_pot_8_aux_cnorm_const k _).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [hcomp, abs_neg]
  calc |(iteratedDerivWithin (i + 1) (T.node m) (Icc a b) t) c'| ≤
        ‖iteratedDerivWithin (i + 1) (T.node m) (Icc a b) t‖ := by
        have := PiLp.norm_apply_le (iteratedDerivWithin (i + 1) (T.node m) (Icc a b) t) c'
        rwa [Real.norm_eq_abs] at this
    _ ≤ Vn (i + 1) := hαrows (i + 1) (by omega) (by omega) t ht

/-- Rows of the background swirl of layer `m`: base swirl, base layer and older layers. -/
private theorem timeReg_bgTimeData_ring_s_pot_10_aux_sigmaThGen {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (hm : 1 ≤ m) (t' : ℝ) (hab : T.pl.tIn m < t')
    (n kTop : ℕ)
    (hsm : ∀ l < m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL l z.1 (T.nodeRel m z.1 + z.2))
      (Icc (T.pl.tIn m) t' ×ˢ univ))
    (Sold : ℕ → ℕ → ℕ → ℝ) (hSold0 : ∀ l, 1 ≤ l → l < m → ∀ i k, 0 ≤ Sold l i k)
    (hold : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.pl.θL l s (T.nodeRel m s + x))
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (Sold l i k))
    (X0 : ℕ → ℕ → ℝ) (hX00 : ∀ i k, 0 ≤ X0 i k)
    (hrow0 : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.pl.θL 0 s (T.nodeRel m s + x))
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (X0 i k))
    (hΓsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar (T.node m z.1 + z.2))
      (Icc (T.pl.tIn m) t' ×ˢ univ))
    (XΓ : ℕ → ℕ → ℝ) (hXΓ0 : ∀ i k, 0 ≤ XΓ i k)
    (hrowΓ : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.GamBar (T.node m s + x))
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (XΓ i k)) :
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x)
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (XΓ i k + (X0 i k +
          ∑ l ∈ Finset.Ico 1 m, Sold l i k)) := by
  intro i hi k hk t ht
  set a := T.pl.tIn m
  set Xl : ℕ → ℝ := fun l ↦ if l = 0 then X0 i k else Sold l i k with hXl
  have hXl0 : ∀ l ∈ Finset.range m, 0 ≤ Xl l := fun l hl ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simpa only [hXl, ite_eq_left rfl] using hX00 i k
    · simpa only [hXl, ite_eq_right (by omega : l ≠ 0)] using
        hSold0 l hl1 (Finset.mem_range.1 hl) i k
  have hlay : Analysis.cnormOn univ k (fun x ↦ iteratedDerivWithin i
      (fun s ↦ ∑ l ∈ Finset.range m, T.pl.θL l s (T.nodeRel m s + x)) (Icc a t') t) ≤
        ENNReal.ofReal (∑ l ∈ Finset.range m, Xl l) := by
    refine timeReg_bgTimeData_ring_s_pot_10_aux_sumRowsOn (Finset.range m) (fun l s x ↦
        T.pl.θL l s (T.nodeRel m s + x)) a t' hab univ isOpen_univ
      (fun l hl ↦ hsm l (Finset.mem_range.1 hl)) univ subset_rfl i k t ht Xl hXl0 fun l hl ↦ ?_
    rw [Analysis.cnormOn_univ]
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simp only [hXl, ite_eq_left rfl]; exact hrow0 i hi k hk t ht
    · simp only [hXl, ite_eq_right (by omega : l ≠ 0)]; exact hold l hl1
          (Finset.mem_range.1 hl) i hi k hk t ht
  have htot := timeReg_bgTimeData_ring_s_pot_10_aux_addRowsOn (fun s x ↦ T.GamBar (T.node m s + x))
    (fun s x ↦ ∑ l ∈ Finset.range m, T.pl.θL l s (T.nodeRel m s + x)) a t' hab univ isOpen_univ hΓsm
      (ContDiffOn.sum fun l hl ↦ hsm l (Finset.mem_range.1 hl)) univ subset_rfl
    i k t ht (XΓ i k) (∑ l ∈ Finset.range m, Xl l) (hXΓ0 i k) (Finset.sum_nonneg hXl0)
    (by rw [Analysis.cnormOn_univ]; exact hrowΓ i hi k hk t ht) hlay
  have heq : (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x) (Icc a t') t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ T.GamBar (T.node m s + x) + ∑ l ∈ Finset.range m,
        T.pl.θL l s (T.nodeRel m s + x))
        (Icc a t') t := funext fun x ↦ iteratedDerivWithin_congr (fun s hs ↦
      (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' s hs x).1) ht
  rw [heq, ← Analysis.cnormOn_univ]
  refine htot.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
  simp only [hXl, ite_eq_left rfl]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]

/-- Rows of the background velocity of layer `m`: steering, base layer, older layers and node
velocity. -/
private theorem timeReg_bgTimeData_ring_s_pot_10_aux_sigmaUGen {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (hm : 1 ≤ m) (t' : ℝ) (hab : T.pl.tIn m < t') (c : Fin 2)
    (n kTop : ℕ) (W : Set R2) (hW : IsOpen W)
    (hsm : ∀ l < m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL l z.1 (T.nodeRel m z.1 + z.2) c)
      (Icc (T.pl.tIn m) t' ×ˢ W))
    (Sold : ℕ → ℕ → ℕ → ℝ) (hSold0 : ∀ l, 1 ≤ l → l < m → ∀ i k, 0 ≤ Sold l i k)
    (hold : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ T.pl.uL l s (T.nodeRel m s + x) c) (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (Sold l i k))
    (X0 : ℕ → ℕ → ℝ) (hX00 : ∀ i k, 0 ≤ X0 i k)
    (hrow0 : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ T.pl.uL 0 s (T.nodeRel m s + x) c) (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (X0 i k))
    (hStsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 (T.node m z.1 + z.2) c)
      (Icc (T.pl.tIn m) t' ×ˢ W))
    (XSt : ℕ → ℕ → ℝ) (hXSt0 : ∀ i k, 0 ≤ XSt i k)
    (hrowSt : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ T.vSt s (T.node m s + x) c) (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (XSt i k))
    (hdotsm : ContDiffOn ℝ ∞ (fun s ↦ derivWithin (T.node m) (Icc (T.pl.tIn m) t') s c)
      (Icc (T.pl.tIn m) t'))
    (Xdot : ℕ → ℕ → ℝ) (hXdot0 : ∀ i k, 0 ≤ Xdot i k)
    (hrowdot : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnormOn W k (fun _ : R2 ↦
        iteratedDerivWithin i (fun s ↦ -(derivWithin (T.node m) (Icc (T.pl.tIn m) t') s c))
        (Icc (T.pl.tIn m) t') t) ≤ ENNReal.ofReal (Xdot i k)) :
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ (T.nbg m t').U s x c) (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal ((XSt i k + (X0 i k +
          ∑ l ∈ Finset.Ico 1 m, Sold l i k)) + Xdot i k) := by
  intro i hi k hk t ht
  set a := T.pl.tIn m
  set Xl : ℕ → ℝ := fun l ↦ if l = 0 then X0 i k else Sold l i k with hXl
  have hXl0 : ∀ l ∈ Finset.range m, 0 ≤ Xl l := fun l hl ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simpa only [hXl, ite_eq_left rfl] using hX00 i k
    · simpa only [hXl, ite_eq_right (by omega : l ≠ 0)] using
        hSold0 l hl1 (Finset.mem_range.1 hl) i k
  have hlay : Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i
      (fun s ↦ ∑ l ∈ Finset.range m, T.pl.uL l s (T.nodeRel m s + x) c) (Icc a t') t) ≤
        ENNReal.ofReal (∑ l ∈ Finset.range m, Xl l) := by
    refine timeReg_bgTimeData_ring_s_pot_10_aux_sumRowsOn (Finset.range m) (fun l s x ↦
        T.pl.uL l s (T.nodeRel m s + x) c) a t' hab
      W hW (fun l hl ↦ hsm l (Finset.mem_range.1 hl)) W subset_rfl i k t ht Xl hXl0 fun l hl ↦ ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simp only [hXl, ite_eq_left rfl]; exact hrow0 i hi k hk t ht
    · simp only [hXl, ite_eq_right (by omega : l ≠ 0)]; exact hold l hl1
          (Finset.mem_range.1 hl) i hi k hk t ht
  have hlaysm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ l ∈ Finset.range m,
      T.pl.uL l z.1 (T.nodeRel m z.1 + z.2) c) (Icc a t' ×ˢ W) :=
    ContDiffOn.sum fun l hl ↦ hsm l (Finset.mem_range.1 hl)
  have hdotsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ -(derivWithin (T.node m) (Icc a t') z.1 c))
      (Icc a t' ×ˢ W) :=
    (hdotsm.comp contDiffOn_fst (fun _ ↦ And.left)).neg
  have h12 := timeReg_bgTimeData_ring_s_pot_10_aux_addRowsOn (fun s x ↦ T.vSt s (T.node m s + x) c)
    (fun s x ↦ ∑ l ∈ Finset.range m, T.pl.uL l s (T.nodeRel m s + x) c) a t' hab W hW hStsm
      hlaysm W subset_rfl
    i k t ht (XSt i k) (∑ l ∈ Finset.range m, Xl l) (hXSt0 i k) (Finset.sum_nonneg hXl0)
      (hrowSt i hi k hk t ht) hlay
  have h123 := timeReg_bgTimeData_ring_s_pot_10_aux_addRowsOn
    (fun s x ↦ T.vSt s (T.node m s + x) c + ∑ l ∈ Finset.range m, T.pl.uL l s (T.nodeRel m s + x) c)
    (fun s (_ : R2) ↦ -(derivWithin (T.node m) (Icc a t') s c)) a t' hab W hW (hStsm.add hlaysm)
      hdotsm' W subset_rfl
    i k t ht _ (Xdot i k) (add_nonneg (hXSt0 i k) (Finset.sum_nonneg hXl0)) (hXdot0 i k) h12
      (hrowdot i hi k hk t ht)
  have heq : EqOn (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').U s x c) (Icc a t') t)
      (fun x ↦ iteratedDerivWithin i (fun s ↦
        (T.vSt s (T.node m s + x) c + ∑ l ∈ Finset.range m, T.pl.uL l s (T.nodeRel m s + x) c) +
        -(derivWithin (T.node m) (Icc a t') s c)) (Icc a t') t) W := by
    intro x _
    refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
    have h := (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' s hs x).2.2.1
    change ((T.nbg m t').U s x) c = _
    rw [h]
    simp only [PiLp.sub_apply, PiLp.add_apply,
        BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply]
    ring
  rw [Evolution.cnormOn_congr hW heq k]
  refine h123.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
  simp only [hXl, ite_eq_left rfl]
  congr 1; congr 1; congr 1
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]

/-- The planar time data of the background of layer `m` from the rows of its ingredients. -/
theorem timeReg_bgTimeData_ring_s_tr_5_aux_planarD (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hB : T.BaseOKRing Cg b)
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ)
    (ha0 : 0 ≤ T.pl.tIn m) (hab : T.pl.tIn m < t') (hb : t' < T.pl.t (k₁ + 2))
    (hT2 : T.pl.t (k₁ + 2) < T.pl.Tstar)
    (n : ℕ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const)
    (hH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hGl : Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄)
    (Lr Ls Ls' Lv Lv' : ℕ → ℝ) (hLr0 : ∀ l, 1 ≤ l → l < m → 0 ≤ Lr l)
    (hLf : ∀ l, 1 ≤ l → l < m →
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l (Lr l) (Ls l) (Ls' l) (Lv l) (Lv' l))
    (hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m)
    (hInlt : ∀ l, 1 ≤ l → l < m → T.pl.tIn l < T.pl.tIn m)
    (hN1 : ∀ l, 1 ≤ l → l < m → 1 ≤ T.pl.N l)
    (C0 : ℕ → ℝ) (hC0 : ∀ k, 0 ≤ C0 k)
    (hbase0 : ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (C0 k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (C0 k))
    (CSt : ℕ → ℝ) (hCSt : ∀ k, 0 ≤ CSt k)
    (hsteer0 : ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) *
      (2 * (T.pl.P m).M + 2)) + n + n,
      ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
          ENNReal.ofReal (CSt k))
    (hstV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 i)
      (Icc 0 (T.pl.t (k₁ + 2)) ×ˢ univ))
    (CΓ : ℕ → ℝ) (hCΓ0 : ∀ k, 0 ≤ CΓ k)
    (hCΓ : ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      Analysis.cnorm k T.GamBar ≤ ENNReal.ofReal (CΓ k))
    (hnodeSm : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t'))
    (hxcSm : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn m) t'))
    (hrelSm : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t'))
    (Λ Y Xb : ℝ) (hΛ : 1 ≤ Λ) (hY : 0 ≤ Y) (hXb : 0 ≤ Xb)
    (hrelRows : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (T.nodeRel m) (Icc (T.pl.tIn m) t') t‖ ≤ Y * Λ ^ (q - 1))
    (hxcRowsEra : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') t‖ ≤ Xb)
    (hrel : ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel m s‖ ≤ g.r₀ / 8)
    (hxc8 : ∀ s ∈ Ico 0 T.pl.Tstar, ‖T.xc s‖ ≤ g.r₀ / 8)
    (Dn : ℝ) (hDn : 0 ≤ Dn)
    (hαl : ∀ l, 1 ≤ l → l < m → ∀ q, 1 ≤ q → q ≤ n → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t') t‖ ≤ Dn)
    (hαlSm : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t'))
    (hrelSmL : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar))
    (hrelL16 : ∀ l, 1 ≤ l → l < m → ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel l s‖ ≤ g.r₀ / 16)
    (hTrC : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Y' : ℝ), 0 ≤ Y' → (∀ l, 1 ≤ l → l ≤ n →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y') →
      ∀ i ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
        ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (((n : ℝ) + 3) ^ n * (A i k + ∑ p ∈ Finset.range i,
            ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * (1 + Y') ^ (i - p))))
    (hTr : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ n →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
      ∀ i ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (((n : ℝ) + 3) ^ n * (∑ p ∈ Finset.range (i + 1),
            ∑ q ∈ Finset.range (i + 1 - p), A p (k + q)) * (1 + Na) ^ i))
    (hTrW : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Λ' : ℝ), 0 < Λ' → ∀ (Y' : ℝ), 0 ≤ Y' →
      (∀ l, 1 ≤ l → l ≤ n → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y' * Λ' ^ l) →
      ∀ i ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
        ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (((n : ℝ) + 3) ^ n * (A i k + ∑ p ∈ Finset.range i,
            ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y' ^ q * Λ' ^ (i - p)) *
            (max 1 Y') ^ i))
    (L : ℝ) (hPL : K₄.P ≤ L) (hP2L : 4 * K₄.P ^ 2 ≤ L)
    (hT_sum : ∀ i, 1 ≤ i → i ≤ n →
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
      ((n : ℝ) + 3) ^ n *
        ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) *
            Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
          (CfR Cr K hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
            (i + k) * Lr l ^ i *
              (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              CfR Cr K hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
                (p + (k + q)) * Lr l ^ p *
                (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) * (1 + Dn) ^ (i - p))) ≤
      K₄.P ^ (k + 1) * L ^ i)
    (hU_sum : ∀ i, 1 ≤ i → i ≤ n →
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
      ((n : ℝ) + 3) ^ n *
        ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
          ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
              ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
            (i - p)) * (max 1 Y) ^ i +
          (Xb + Y * Λ ^ i) +
        (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
          (CfR Cr K hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
            (i + k) * Lr l ^ i *
              T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              CfR Cr K hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
                (p + (k + q)) * Lr l ^ p *
                T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) *
                  (1 + Dn) ^ (i - p))) ≤
      K₄.P ^ (k + 1) * L ^ i) :
    Layer.BgTimeDataPlanarR κc (T.pl.P m) (T.nbg m t') K₄ n L := by
  have hr := g.r₀_pos
  have hr4 : 4 ≤ g.r₀ := RingGeom.four_le_r₀ g
  set a := T.pl.tIn m
  set kmax := (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2) with hkmax
  set T₂ := T.pl.t (k₁ + 2)
  set V : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  set W : Set R2 := Ring3D.halfPlane (g.r₀ / 2)
  set W' : Set R2 := Ring3D.halfPlane (5 * g.r₀ / 8)
  have hUD : UniqueDiffOn ℝ (Icc a t') := uniqueDiffOn_Icc hab
  have hera : ∀ t ∈ Icc a t', t ∈ Ico 0 T.pl.Tstar :=
    fun t ht ↦ ⟨ha0.trans ht.1, ht.2.trans_lt (hb.trans hT2)⟩
  have hIcc : Icc a t' ⊆ Icc 0 T₂ := Icc_subset_Icc ha0 hb.le
  have hT2pos : 0 < T₂ := ha0.trans_lt (hab.trans hb)
  have hVo : IsOpen V := Ring3D.s_cyl_4_aux_ce_open _
  have hWo : IsOpen W := Ring3D.s_cyl_4_aux_ce_open _
  have hW'o : IsOpen W' := Ring3D.s_cyl_4_aux_ce_open _
  have hx1 : ∀ x : R2, |x 1| ≤ ‖x‖ := fun x ↦ by simpa using PiLp.norm_apply_le x 1
  have hmem : ∀ {r : ℝ} {x : R2}, ‖x‖ < r → x ∈ Ring3D.halfPlane r :=
    fun h ↦ (abs_lt.1 ((hx1 _).trans_lt h)).1
  have hshift : ∀ {r r' : ℝ} {x y : R2}, x ∈ Ring3D.halfPlane r → ‖y‖ ≤ r' - r →
      y + x ∈ Ring3D.halfPlane r' := fun {r r' x y} hx hy ↦ by
    have h1 := (abs_le.1 ((hx1 y).trans hy)).1
    have h2 : -r < x 1 := hx
    change -r' < (y + x) 1
    rw [PiLp.add_apply]; linarith
  have hmono : ∀ {r r' : ℝ}, r ≤ r' → Ring3D.halfPlane r ⊆ Ring3D.halfPlane r' :=
    fun {r r'} h x (hx : -r < x 1) ↦ show -r' < x 1 by linarith
  have hWV : ∀ s ∈ Icc a t', ∀ x ∈ W, T.nodeRel m s + x ∈ V :=
    fun s hs x hx ↦ hshift hx ((hrel s hs).trans (by linarith))
  have hW'V : ∀ s ∈ Icc a t', ∀ x ∈ W', T.nodeRel m s + x ∈ V :=
    fun s hs x hx ↦ hshift hx ((hrel s hs).trans (by linarith))
  have hballW : Metric.ball (0 : R2) 2 ⊆ W :=
    fun x hx ↦ hmem ((mem_ball_zero_iff.1 hx).trans_le (by linarith))
  have hWsubV : W ⊆ V := hmono (by linarith)
  have hVN : ∀ t ∈ Ico 0 T.pl.Tstar, V ⊆ Layer.halfPlaneN g (T.xc t) ∩
      Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro t ht x hx
    refine ⟨?_, hx⟩
    have h1 : -(3 * g.r₀ / 4) < x 1 := hx
    have h2 := (abs_le.1 ((hx1 (T.xc t)).trans (hxc8 t ht))).1
    change 0 < Ring3D.rr g.r₀ (T.xc t + x)
    simp only [Ring3D.rr, PiLp.add_apply]; linarith
  have hΛpos : 0 < Λ := one_pos.trans_le hΛ
  have hαrows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a t', ‖iteratedDerivWithin q (T.nodeRel m) (Icc a t') t‖ ≤ Y * Λ ^ q :=
    fun q hq1 hqn t ht ↦ (hrelRows q hq1 (by omega) t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ (by omega)) hY)
  have hxcrows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a t', ‖iteratedDerivWithin q T.xc (Icc a t') t‖ ≤ Xb :=
    fun q hq1 hqn t ht ↦ hxcRowsEra q hq1 (by omega) t ht
  have hnodeEq : ∀ s, T.xc s + T.nodeRel m s = T.node m s :=
    fun s ↦ show T.xc s + (T.node m s - T.xc s) = T.node m s by abel
  have hnrows : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ t ∈ Icc a t',
      ‖iteratedDerivWithin q (T.node m) (Icc a t') t‖ ≤ Xb + Y * Λ ^ (q - 1) := by
    intro q hq1 hqn t ht
    have e : T.node m = T.xc + T.nodeRel m := funext fun s ↦ (hnodeEq s).symm
    rw [e, iteratedDerivWithin_add ht hUD (contDiffOn_infty.1 hxcSm q t ht)
      (contDiffOn_infty.1 hrelSm q t ht)]
    exact (norm_add_le _ _).trans
      (add_le_add (hxcRowsEra q hq1 hqn t ht) (hrelRows q hq1 hqn t ht))
  have ht00 : T.pl.t 0 = 0 := hB.t_zero
  have htIn0 : T.pl.tIn 0 = 0 := by unfold Tower.TowerData.tIn; simpa using ht00
  have ha0' : 1 < m → 0 < a :=
    fun h ↦ (htIn0 : T.pl.tIn 1 = 0).symm.trans_lt (hInlt 1 le_rfl h)
  have hcut : ∀ l < m,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.θL l z.1 z.2 else 0)
        (Icc 0 T₂ ×ˢ univ) ∧
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0) (Icc 0 T₂ ×ˢ V) := by
    intro l hlm
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · obtain ⟨hθ, -, hu⟩ :=
        fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT T₂ hT2pos hT2
      rw [htIn0]
      exact ⟨hθ.congr fun z hz ↦ ite_eq_left hz.1.1,
        fun c ↦ (hu c).congr fun z hz ↦ ite_eq_left hz.1.1⟩
    · obtain ⟨hθ, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η
        hNcutR T hT hΘ l hl (k₁ + 2) (by omega) (by omega)
      exact ⟨hθ.mono (prod_mono (fun s hs ↦ hs.2) le_rfl), fun c ↦
        (hu c).mono (prod_mono (fun s hs ↦ hs.2) le_rfl)⟩
  have hshSm : ∀ β : ℝ → R2, ContDiffOn ℝ ∞ β (Icc a t') → ∀ S : Set R2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, β z.1 + z.2) : ℝ × R2)) (Icc a t' ×ˢ S) :=
    fun β hβ _ ↦ contDiffOn_fst.prodMk ((hβ.comp contDiffOn_fst
      fun _ ↦ And.left).add contDiffOn_snd)
  have hcutSh : ∀ l < m, ∀ (F : ℝ → R2 → ℝ) (β : ℝ → R2) (S Vc : Set R2),
      ContDiffOn ℝ ∞ β (Icc a t') →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then F z.1 z.2 else 0)
        (Icc 0 T₂ ×ˢ Vc) →
      (∀ s ∈ Icc a t', ∀ y ∈ S, β s + y ∈ Vc) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 (β z.1 + z.2)) (Icc a t' ×ˢ S) :=
    fun l hlm F β S Vc hβ hF hmaps ↦ (hF.comp (hshSm β hβ S) fun z hz ↦
      ⟨hIcc hz.1, hmaps z.1 hz.1 z.2 hz.2⟩).congr fun z hz ↦
        (ite_eq_left ((hInle l hlm).trans hz.1.1)).symm
  set Aθ : ℕ → ℕ → ℕ → ℝ :=
    fun l p k ↦ CfR Cr K hK χ₀ hχ T l (p + k) * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l (p + k) *
    Lr l ^ p * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + k : ℕ) : ℝ)
  set Au : ℕ → ℕ → ℕ → ℝ :=
    fun l p k ↦ CfR Cr K hK χ₀ hχ T l (p + k) * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l (p + k) *
    Lr l ^ p * T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + k : ℕ) : ℝ)
  have hCf0 : ∀ l q, 0 ≤ CfR Cr K hK χ₀ hχ T l q := fun l q ↦ by
    unfold CfR
    exact ((Classical.choose_spec
        (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P l).β (max (Cr (T.pl.P l).β) 0)
      (le_max_right _ _) χ₀ hχ)).choose_spec.1 q).1
  have hNl : ∀ l, 0 < T.pl.N l := fun l ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l
  have hθP : ∀ l, 0 < (T.pl.P l).thetaPark := fun l ↦ (T.pl.P l).thetaPark_pos
  have hnu0 : ∀ l, 0 ≤ T.pl.nu l := fun l ↦ by
    unfold Tower.TowerData.nu; exact mul_nonneg (hNl l).le (Real.sqrt_nonneg _)
  have hlog : ∀ l, 1 ≤ l → l < m → 0 ≤ Real.log (T.pl.N l) :=
    fun l hl hlm ↦ Real.log_nonneg (hN1 l hl hlm)
  have hAθ0' : ∀ l, 1 ≤ l → l < m → ∀ p k, 0 ≤ Aθ l p k := fun l hl hlm p k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf0 l _)
      (Real.rpow_nonneg (hlog l hl hlm) _)) (pow_nonneg (hLr0 l hl hlm) _)) (hθP l).le)
      (Real.rpow_nonneg (hNl l).le _)
  have hAu0' : ∀ l, 1 ≤ l → l < m → ∀ p k, 0 ≤ Au l p k := fun l hl hlm p k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf0 l _)
      (Real.rpow_nonneg (hlog l hl hlm) _)) (pow_nonneg (hLr0 l hl hlm) _)) (hnu0 l)) (hθP l).le)
      (Real.rpow_nonneg (hNl l).le _)
  set S0 : ℕ → ℕ → ℝ := fun i k ↦
      ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i
  have hcT0 : (0 : ℝ) ≤ ((n : ℝ) + 3) ^ n := by positivity
  have hgenS : ∀ X : ℕ → ℕ → ℝ, (∀ j p, 0 ≤ X j p) → ∀ i k, 0 ≤ ((n : ℝ) + 3) ^ n *
      (X k i + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        X (k + q) p * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i :=
    fun X hX i k ↦ mul_nonneg (mul_nonneg hcT0 (add_nonneg (hX k i) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (hX _ _) (pow_nonneg hY _)) (pow_nonneg hΛpos.le _))))
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hS00 : ∀ i k, 0 ≤ S0 i k := hgenS (fun j _ ↦ C0 j) fun j _ ↦ hC0 j
  have hbaseTh : ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.pl.θL 0 s (T.nodeRel m s + x)) (Icc a t') t) ≤ ENNReal.ofReal (S0 i k) :=
    timeReg_bgTimeData_ring_s_for_3_aux_olderScalarW n kmax _ hTrW (T.pl.θL 0) (T.pl.tIn 0) T₂ a t'
      ha0 hab hb (hInle 0 (by omega)) (hcut 0 (by omega)).1 (fun _ k ↦ C0 k) (fun _ k ↦ hC0 k)
      (fun p hp k hk t ht ↦ (hbase0 p hp k hk t (hera t ht)).1) (T.nodeRel m) hrelSm Λ Y hΛpos hY
      hαrows
  have hbaseU : ∀ c : Fin 2, ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ T.pl.uL 0 s (T.nodeRel m s + x) c) (Icc a t') t) ≤
        ENNReal.ofReal (S0 i k) := fun c ↦
    timeReg_bgTimeData_ring_s_for_3_aux_olderVelW n kmax _ hTrW (fun s y ↦ T.pl.uL 0 s y c)
      (T.pl.tIn 0) T₂ a t' ha0 hab hb (hInle 0 (by omega)) V W hVo hWo ((hcut 0 (by omega)).2 c)
      (fun _ k ↦ C0 k) (fun _ k ↦ hC0 k)
      (fun p hp k hk t ht ↦ (Analysis.cnormOn_mono_set (hVN t (hera t ht)) k _).trans
        ((hbase0 p hp k hk t (hera t ht)).2 c))
      (T.nodeRel m) hrelSm (fun s hs x hx ↦ by rw [add_comm]; exact hWV s hs x hx) Λ Y hΛpos hY
      hαrows
  set SSt : ℕ → ℕ → ℝ := fun i k ↦
      ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
        ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
          ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
        (i - p)) * (max 1 Y) ^ i with hSSt
  have hSSt0 : ∀ i k, 0 ≤ SSt i k := by
    have h1 : ∀ j p, 0 ≤ ((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt (j + q')) * (1 + Xb) ^ p := fun j p ↦
      mul_nonneg (mul_nonneg hcT0 (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hCSt _)) (pow_nonneg (by linarith) _)
    exact hgenS _ h1
  have hsteerU : ∀ (c : Fin 2), ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.vSt s (T.node m s + x) c) (Icc a t') t) ≤ ENNReal.ofReal (SSt i k) := by
    intro c i hi k hk t ht
    simpa only [hnodeEq, hSSt] using timeReg_bgTimeData_ring_s_for_3_aux_twoStageScalar n kmax _
      hcT0 hTr hTrW (fun s y ↦ T.vSt s y c) T₂ a t' ha0 hab hb (hstV c)
      (fun _ k ↦ CSt k) (fun _ k ↦ hCSt k) (fun p hp k hk t ht ↦ hsteer0 p hp k hk t (hera t ht) c)
      T.xc (T.nodeRel m) hxcSm hrelSm Xb hXb hxcrows Λ Y hΛpos hY hαrows i hi k hk t ht
  have hΓsm2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar z.2) (Icc 0 T₂ ×ˢ univ) := by
    rw [hB.GamBar_eq]
    exact ((timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth b).comp
      contDiff_snd).contDiffOn
  set AΓ : ℕ → ℕ → ℝ := fun p k ↦ if p = 0 then CΓ k else 0 with hAΓ
  have hAΓ0 : ∀ p k, 0 ≤ AΓ p k := fun p k ↦ by
    simp only [hAΓ]; split_ifs; exacts [hCΓ0 k, le_rfl]
  have hAΓrows : ∀ p ≤ n, ∀ k ≤ (kmax + n) + n, ∀ t ∈ Icc a t',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun _ y ↦ T.GamBar y) t) ≤
        ENNReal.ofReal (AΓ p k) := by
    intro p hp k hk t _
    have e : SolutionConstruction.Designed.dtj p (fun _ y ↦ T.GamBar y) t =
        fun y ↦ if p = 0 then T.GamBar y else 0 := funext fun y ↦ iteratedDerivWithin_const
    rw [e]
    simp only [hAΓ]
    split_ifs
    exacts [hCΓ k hk, designed_residual_rows_zero_aux_cnorm_zero k]
  have hAΓsum : ∀ j p, (∑ p' ∈ Finset.range (p + 1),
      ∑ q' ∈ Finset.range (p + 1 - p'), AΓ p' (j + q')) = ∑ q' ∈ Finset.range (p + 1),
      CΓ (j + q') := by
    intro j p
    rw [Finset.sum_eq_single 0 (fun p' _ hp' ↦ by
      simp only [hAΓ, ite_eq_right hp', Finset.sum_const_zero]) (fun h ↦
          absurd (Finset.mem_range.2 (by omega)) h)]
    simp only [hAΓ, ite_eq_left rfl, Nat.sub_zero]
  set SΓ : ℕ → ℕ → ℝ := fun i k ↦
      ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (i + 1), CΓ (k + q')) * (1 + Xb) ^ i) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ ((k + q) + q')) * (1 + Xb) ^ p) * Y ^
        q * Λ ^ (i - p)) * (max 1 Y) ^ i with hSΓ
  have hSΓ0 : ∀ i k, 0 ≤ SΓ i k := by
    have h1 : ∀ j p, 0 ≤ ((n : ℝ) + 3) ^ n * (∑ q' ∈ Finset.range (p + 1), CΓ (j + q')) *
        (1 + Xb) ^ p := fun j p ↦
      mul_nonneg (mul_nonneg hcT0 (Finset.sum_nonneg fun _ _ ↦ hCΓ0 _)) (pow_nonneg (by linarith) _)
    exact hgenS _ h1
  have hΓrows : ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.GamBar (T.node m s + x)) (Icc a t') t) ≤ ENNReal.ofReal (SΓ i k) := by
    intro i hi k hk t ht
    simpa only [hnodeEq, hSΓ, hAΓsum] using timeReg_bgTimeData_ring_s_for_3_aux_twoStageScalar n
      kmax _ hcT0 hTr hTrW (fun _ y ↦ T.GamBar y) T₂ a t' ha0 hab hb hΓsm2 AΓ hAΓ0 hAΓrows T.xc
      (T.nodeRel m) hxcSm hrelSm Xb hXb hxcrows Λ Y hΛpos hY hαrows i hi k hk t ht
  have hdotrows : ∀ (c : Fin 2), ∀ i ≤ n, ∀ k : ℕ, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun _ : R2 ↦
        iteratedDerivWithin i (fun s ↦ -(derivWithin (T.node m) (Icc a t') s) c) (Icc a t') t) ≤
        ENNReal.ofReal (Xb + Y * Λ ^ i) := fun c i hi k t ht ↦ by
    simpa only [Nat.add_sub_cancel] using timeReg_bgTimeData_ring_s_tr_5_auxW_nodeVelRows T m c hab
      n hnodeSm (fun q ↦ Xb + Y * Λ ^ (q - 1)) hnrows i hi k t ht
  have hΓsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar (T.node m z.1 + z.2))
      (Icc a t' ×ˢ univ) := hΓsm2.comp (hshSm _ hnodeSm univ) fun z hz ↦ ⟨hIcc hz.1, mem_univ _⟩
  have hStsm' : ∀ (c : Fin 2) (Wx : Set R2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 (T.node m z.1 + z.2) c) (Icc a t' ×ˢ Wx) :=
    fun c Wx ↦ (hstV c).comp (hshSm _ hnodeSm Wx) fun z hz ↦ ⟨hIcc hz.1, mem_univ _⟩
  have hdotsm : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ derivWithin (T.node m) (Icc a t') s c)
      (Icc a t') := contDiffOn_euclidean.1 ((contDiffOn_infty_iff_derivWithin hUD).1 hnodeSm).2
  have holdTh : ∀ l < m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL l z.1 (T.nodeRel m z.1 + z.2))
      (Icc a t' ×ˢ univ) := fun l hlm ↦
    hcutSh l hlm (T.pl.θL l) (T.nodeRel m) univ univ hrelSm (hcut l hlm).1 fun _ _ _ _ ↦ mem_univ _
  have holdU : ∀ (c : Fin 2) (Wx : Set R2), (∀ s ∈ Icc a t', ∀ x ∈ Wx, T.nodeRel m s + x ∈ V) →
      ∀ l < m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL l z.1 (T.nodeRel m z.1 + z.2) c)
        (Icc a t' ×ˢ Wx) := fun c Wx hWx l hlm ↦
    hcutSh l hlm (fun s y ↦ T.pl.uL l s y c) (T.nodeRel m) Wx V hrelSm ((hcut l hlm).2 c) hWx
  set SoldTh : ℕ → ℕ → ℕ → ℝ := fun l i k ↦ ((n : ℝ) + 3) ^ n *
      (Aθ l i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        Aθ l p (k + q) * (1 + Dn) ^ (i - p))
  set SoldU : ℕ → ℕ → ℕ → ℝ := fun l i k ↦ ((n : ℝ) + 3) ^ n *
      (Au l i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        Au l p (k + q) * (1 + Dn) ^ (i - p))
  have hgenS0 : ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      ∀ i k, 0 ≤ ((n : ℝ) + 3) ^ n * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        A p (k + q) * (1 + Dn) ^ (i - p)) :=
    fun A hA i k ↦ mul_nonneg hcT0 (add_nonneg (hA i k) (Finset.sum_nonneg fun p _ ↦
      Finset.sum_nonneg fun q _ ↦
      mul_nonneg (hA _ _) (pow_nonneg (by linarith) _)))
  have hrelLAt : ∀ l, 1 ≤ l → l < m → ∀ s ∈ Icc a t', ContDiffAt ℝ ∞ (T.nodeRel l) s :=
    fun l hl hlm s hs ↦ (hrelSmL l hl hlm).contDiffAt (inter_mem (Ici_mem_nhds
      ((hInlt l hl hlm).trans_le hs.1)) (Iio_mem_nhds (hs.2.trans_lt (hb.trans hT2))))
  have hrelL : ∀ l, 1 ≤ l → l < m → ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a t') :=
    fun l hl hlm s hs ↦ (hrelLAt l hl hlm s hs).contDiffWithinAt
  have hslabRows : ∀ l, 1 ≤ l → l < m → ∀ (F : ℝ → R2 → ℝ) (S Vc : Set R2), IsOpen S → IsOpen Vc →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then F z.1 z.2 else 0) (Icc 0 T₂ ×ˢ Vc) →
      (∀ s ∈ Icc a t', ∀ y ∈ S, T.nodeRel l s + y ∈ Vc) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p ≤ n, ∀ k ≤ kmax + n, ∀ t ∈ Icc a t',
        Analysis.cnormOn S k (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn l ≤ τ then F τ (T.nodeRel l τ + y) else 0) t) ≤ ENNReal.ofReal (A p k)) →
      ∀ p ≤ n, ∀ k ≤ kmax + n, ∀ t ∈ Icc a t',
        Analysis.cnormOn S k (fun y ↦
          iteratedDerivWithin p (fun s ↦ F s (T.nodeRel l s + y)) (Icc a t') t) ≤
          ENNReal.ofReal (A p k) := by
    intro l hl hlm F S Vc hS hVc hcutF hmaps A hA p hp k hk t ht
    have ht0 : 0 < t := (ha0' (by omega)).trans_le ht.1
    have hEq : EqOn (fun y ↦ iteratedDerivWithin p (fun s ↦ F s (T.nodeRel l s + y)) (Icc a t') t)
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn l ≤ τ then F τ (T.nodeRel l τ + y) else 0) t) S := fun y hy ↦ by
      have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦
          if T.pl.tIn l ≤ τ then F τ (T.nodeRel l τ + y) else 0) t := by
        have hFAt := hcutF.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht0 (ht.2.trans_lt hb))
          (hVc.mem_nhds (hmaps t ht y hy)))
        exact hFAt.comp t (contDiffAt_id.prodMk ((hrelLAt l hl hlm t ht).add contDiffAt_const))
      have hev : (fun τ ↦ if T.pl.tIn l ≤ τ then F τ (T.nodeRel l τ + y) else 0) =ᶠ[𝓝 t]
          fun s ↦ F s (T.nodeRel l s + y) := by
        filter_upwards [Ioi_mem_nhds ((hInlt l hl hlm).trans_le ht.1)] with τ hτ
        exact ite_eq_left hτ.le
      change iteratedDerivWithin p (fun s ↦ F s (T.nodeRel l s + y)) (Icc a t') t =
        iteratedDerivWithin p (fun τ ↦ if T.pl.tIn l ≤ τ then F τ (T.nodeRel l τ + y) else 0)
          (Ici 0) t
      rw [iteratedDerivWithin_eq_iteratedDeriv hUD
          (contDiffAt_infty.1 (hcutAt.congr_of_eventuallyEq hev.symm) p) ht,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (contDiffAt_infty.1 hcutAt p)
          ht0.le, hev.iteratedDeriv_eq]
    rw [Evolution.cnormOn_congr hS hEq k]
    exact hA p hp k hk t ht
  have hαlid : ∀ l s (x : R2), T.nodeRel l s + (x + (T.nodeRel m s - T.nodeRel l s)) =
      T.nodeRel m s + x := fun l s x ↦ by abel
  have holdThRows : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.pl.θL l s (T.nodeRel m s + x)) (Icc a t') t) ≤ ENNReal.ofReal (SoldTh l i k) := by
    intro l hl hlm i hi k hk t ht
    have hFrows := hslabRows l hl hlm (T.pl.θL l) univ univ isOpen_univ isOpen_univ (hcut l hlm).1
      (fun _ _ _ _ ↦ mem_univ _) (Aθ l) fun p hp k _ t ht ↦ (Analysis.cnormOn_univ _ _).trans_le
        ((hLf l hl hlm).fieldTh p (by omega) k t (hera t ht) ((hInlt l hl hlm).trans_le ht.1))
    have h := hTrC hab (fun s y ↦ T.pl.θL l s (T.nodeRel l s + y))
      (fun s ↦ T.nodeRel m s - T.nodeRel l s) univ univ isOpen_univ isOpen_univ
      (fun _ _ _ _ ↦ mem_univ _)
      (hcutSh l hlm (T.pl.θL l) _ univ univ (hrelL l hl hlm) (hcut l hlm).1
        fun _ _ _ _ ↦ mem_univ _)
      (hαlSm l hl hlm) (Aθ l) (hAθ0' l hl hlm) hFrows Dn hDn (hαl l hl hlm) i hi k hk t ht
    simpa only [hαlid, Analysis.cnormOn_univ] using h
  have holdURows : ∀ (c : Fin 2) (l : ℕ), 1 ≤ l → l < m → ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ T.pl.uL l s (T.nodeRel m s + x) c) (Icc a t') t) ≤
        ENNReal.ofReal (SoldU l i k) := by
    intro c l hl hlm i hi k hk t ht
    set S : Set R2 := Ring3D.halfPlane (11 * g.r₀ / 16)
    have hSo : IsOpen S := Ring3D.s_cyl_4_aux_ce_open _
    have hmapsV : ∀ s ∈ Icc a t', ∀ y ∈ S, T.nodeRel l s + y ∈ V := fun s hs y hy ↦
      hshift hy ((hrelL16 l hl hlm s hs).trans (by linarith))
    have hFrows := hslabRows l hl hlm (fun s y ↦ T.pl.uL l s y c) S V hSo hVo ((hcut l hlm).2 c)
      hmapsV (Au l) fun p hp k _ t ht ↦
        (Analysis.cnormOn_mono_set (hmono (by linarith)) k _).trans
          ((hLf l hl hlm).fieldV p (by omega) k t (hera t ht) ((hInlt l hl hlm).trans_le ht.1) c)
    have hWS : ∀ s ∈ Icc a t', ∀ x ∈ W, x + (T.nodeRel m s - T.nodeRel l s) ∈ S :=
      fun s hs x hx ↦ by
        rw [add_comm]
        exact hshift hx ((norm_sub_le _ _).trans (by linarith [hrel s hs, hrelL16 l hl hlm s hs]))
    have h := hTrC hab (fun s y ↦ T.pl.uL l s (T.nodeRel l s + y) c)
      (fun s ↦ T.nodeRel m s - T.nodeRel l s) S W hSo hWo hWS
      (hcutSh l hlm (fun s y ↦ T.pl.uL l s y c) _ S V (hrelL l hl hlm) ((hcut l hlm).2 c) hmapsV)
      (hαlSm l hl hlm) (Au l) (hAu0' l hl hlm) hFrows Dn hDn (hαl l hl hlm) i hi k hk t ht
    simpa only [hαlid] using h
  have hSigTh := timeReg_bgTimeData_ring_s_pot_10_aux_sigmaThGen T m hm t' hab n kmax holdTh
    SoldTh (fun l hl hlm ↦ hgenS0 (Aθ l) (hAθ0' l hl hlm)) holdThRows S0 hS00 hbaseTh hΓsm' SΓ
    hSΓ0 hΓrows
  have hSigU := fun c : Fin 2 ↦ timeReg_bgTimeData_ring_s_pot_10_aux_sigmaUGen T m hm t' hab c n
    kmax W hWo (holdU c W hWV) SoldU (fun l hl hlm ↦ hgenS0 (Au l) (hAu0' l hl hlm))
    (holdURows c) S0 hS00 (hbaseU c) (hStsm' c W) SSt hSSt0
    (fun i hi k hk t ht ↦ (Analysis.cnormOn_le_cnorm _ k _).trans (hsteerU c i hi k hk t ht))
    (hdotsm c) (fun i _ ↦ Xb + Y * Λ ^ i) (fun i _ ↦ by positivity)
    (fun i hi k _ t ht ↦ (Analysis.cnormOn_le_cnorm _ k _).trans (hdotrows c i hi k t ht))
  have hThsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m t').Th z.1 z.2) (Icc a t' ×ˢ univ) :=
    (hΓsm'.add (ContDiffOn.sum fun l hl ↦ holdTh l (Finset.mem_range.1 hl))).congr
      fun z hz ↦ (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' z.1 hz.1 z.2).1
  have hThG : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc a t', ∀ k ≤ kmax,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x) (Icc a t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := fun i hi hi1 t ht k hk ↦
    (hSigTh i hi k hk t ht).trans (ENNReal.ofReal_le_ofReal (hT_sum i hi1 hi k hk))
  have hUW : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc a t', ∀ (c : Fin 2), ∀ k ≤ kmax,
      Analysis.cnormOn W k (fun x ↦
        iteratedDerivWithin i (fun s ↦ (T.nbg m t').U s x c) (Icc a t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := fun i hin hi1 t ht c k hk ↦
    (hSigU c i hin k hk t ht).trans (ENNReal.ofReal_le_ofReal
      ((add_right_comm _ _ _).trans_le (hU_sum i hi1 hin k hk)))
  have hTh0G : ∀ t ∈ Icc a t', ∀ k ≤ kmax, Analysis.cnorm k ((T.nbg m t').Th t) ≤
      ENNReal.ofReal (K₄.P ^ (k + 1)) := fun t ht k hk ↦ by
    rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset
      ((hGl.thSupp t ht).trans (RingGeom.closedBall_two_R₀_subset g))]
    exact hGl.thGlobal t ht k hk
  have hUsm : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m t').U z.1 z.2 c)
      (Icc a t' ×ˢ W') := by
    intro c
    have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.vSt z.1 (T.node m z.1 + z.2) c +
        ∑ l ∈ Finset.range m, T.pl.uL l z.1 (T.nodeRel m z.1 + z.2) c) +
          -(derivWithin (T.node m) (Icc a t') z.1 c)) (Icc a t' ×ˢ W') :=
      ((hStsm' c W').add (ContDiffOn.sum fun l hl ↦ holdU c W' hW'V l (Finset.mem_range.1 hl))).add
        ((hdotsm c).comp contDiffOn_fst fun _ ↦ And.left).neg
    refine hsum.congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    have h := (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' s hs x).2.2.1
    change ((T.nbg m t').U s x) c = _
    rw [h]
    simp only [PiLp.sub_apply, PiLp.add_apply,
        BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply]
    ring
  let χ : ContDiffBump (0 : R2) := ⟨g.r₀ / 8, g.r₀ / 4, by positivity, by linarith⟩
  set gU : ℝ → R2 → R2 := fun s x ↦ χ x • (T.nbg m t').U s x with hgU
  have hχsupp : tsupport (fun x ↦ χ x) ⊆ W' := by
    rw [χ.tsupport_eq]
    exact fun x hx ↦ hmem ((mem_closedBall_zero_iff.1 hx : ‖x‖ ≤ g.r₀ / 4).trans_lt (by linarith))
  have hgUsm : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2 c) (Icc a t' ×ˢ univ) := by
    intro c
    apply contDiffOn_of_locally_contDiffOn
    rintro ⟨s, x⟩ ⟨_, -⟩
    by_cases hx : x ∈ W'
    · refine ⟨univ ×ˢ W', isOpen_univ.prod hW'o, ⟨mem_univ _, hx⟩, ?_⟩
      have hsub : (Icc a t' ×ˢ univ) ∩ (univ ×ˢ W') ⊆ Icc a t' ×ˢ W' := fun z hz ↦ ⟨hz.1.1, hz.2.2⟩
      have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * (T.nbg m t').U z.1 z.2 c)
          (Icc a t' ×ˢ W') :=
        (χ.contDiff.comp contDiff_snd).contDiffOn.mul (hUsm c)
      exact (h1.mono hsub).congr (fun z _ ↦ by simp only [hgU, PiLp.smul_apply, smul_eq_mul])
    · have hxn : x ∉ tsupport (fun x ↦ χ x) := fun h ↦ hx (hχsupp h)
      refine ⟨univ ×ˢ (tsupport (fun x ↦ χ x))ᶜ,
          isOpen_univ.prod (isClosed_tsupport _).isOpen_compl, ⟨mem_univ _, hxn⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨s', x'⟩ ⟨-, -, hx'⟩
      have h0 : χ x' = 0 := image_eq_zero_of_notMem_tsupport hx'
      simp only [hgU, PiLp.smul_apply, smul_eq_mul, h0, zero_mul]
  set S₀ : Set R2 := Metric.ball (0 : R2) (1 / 2)
  have hS₀o : IsOpen S₀ := Metric.isOpen_ball
  have h0S₀ : (0 : R2) ∈ S₀ := Metric.mem_ball_self (by norm_num)
  have hS₀W : S₀ ⊆ W := fun x hx ↦ hmem ((mem_ball_zero_iff.1 hx).trans_le (by linarith))
  have hS₀2 : S₀ ⊆ Metric.ball (0 : R2) 2 := Metric.ball_subset_ball (by norm_num)
  have hgUeq : ∀ x ∈ S₀, ∀ s, gU s x = (T.nbg m t').U s x := fun x hx s ↦ by
    have hx' : x ∈ Metric.closedBall (0 : R2) (g.r₀ / 8) :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hx)
    simp only [hgU, χ.one_of_mem_closedBall hx', one_smul]
  have hkmax1 : 1 ≤ kmax := by rw [hkmax]; exact le_add_right (by omega)
  have hL0 : 0 ≤ L := (zero_le_one.trans K₄.P_one).trans hPL
  have hrowU1 : ∀ i ≤ n, ∀ t ∈ Icc a t', ∀ c : Fin 2,
      Analysis.cnormOn S₀ 1 (fun x ↦ iteratedDerivWithin i (fun s ↦ gU s x c) (Icc a t') t) ≤
        ENNReal.ofReal (K₄.P ^ 2 * L ^ i) := by
    intro i hi t ht c
    have heq : EqOn (fun x ↦ iteratedDerivWithin i (fun s ↦ gU s x c) (Icc a t') t)
        (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').U s x c) (Icc a t') t) S₀ :=
      fun x hx ↦ by simp only [hgUeq x hx]
    rw [Evolution.cnormOn_congr hS₀o heq 1]
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [pow_zero, mul_one]
      exact (Analysis.cnormOn_mono_set hS₀2 1 _).trans (hH.taylorU t ht c 1 hkmax1)
    · exact (Analysis.cnormOn_mono_set hS₀W 1 _).trans (hUW i hi hi1 t ht c 1 hkmax1)
  have hrowT1 : ∀ i ≤ n, ∀ t ∈ Icc a t', Analysis.cnormOn S₀ 1 (fun x ↦
      iteratedDerivWithin i (fun s ↦ (T.nbg m t').Th s x) (Icc a t') t) ≤
        ENNReal.ofReal (K₄.P ^ 2 * L ^ i) := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [pow_zero, mul_one]
      exact (Analysis.cnormOn_mono_set hS₀2 1 _).trans (hH.taylorTh t ht 1 hkmax1)
    · exact (Analysis.cnormOn_le_cnorm _ 1 _).trans (hThG i hi hi1 t ht 1 hkmax1)
  have hY0 : ∀ i, 0 ≤ K₄.P ^ 2 * L ^ i := fun i ↦ by positivity
  have hSITE := fun i (hi : i ≤ n) t (ht : t ∈ Icc a t') ↦
    timeReg_bgTimeData_ring_s_pot_10_aux_siteDG a t' hab gU (fun s x ↦ (T.nbg m t').Th s x) hgUsm
      hThsm S₀ h0S₀ i t ht _ _ (hY0 i) (hY0 i) (hrowU1 i hi t ht) (hrowT1 i hi t ht)
  have hDeq : (fun s ↦ fderiv ℝ (gU s) 0) = fun s ↦ (T.nbg m t').D s := funext fun s ↦
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (hS₀o.mem_nhds h0S₀) fun x hx ↦ hgUeq x hx s)
  obtain ⟨hsmD, hsmG, -, -⟩ := hSITE 0 (Nat.zero_le _) a ⟨le_rfl, hab.le⟩
  rw [hDeq] at hsmD
  have hDG : ∀ i ≤ n, ∀ t ∈ Icc a t',
      ‖iteratedDerivWithin i (fun s ↦ (T.nbg m t').D s) (Icc a t') t‖ ≤ 4 * K₄.P ^ 2 * L ^ i ∧
      ‖iteratedDerivWithin i (fun s ↦ (T.nbg m t').G s) (Icc a t') t‖ ≤ 4 * K₄.P ^ 2 * L ^ i := by
    intro i hi t ht
    obtain ⟨-, -, hD, hG⟩ := hSITE i hi t ht
    have h2 : 2 * (K₄.P ^ 2 * L ^ i) ≤ 4 * K₄.P ^ 2 * L ^ i := by linarith [hY0 i]
    rw [hDeq] at hD
    exact ⟨hD.trans h2, hG.trans h2⟩
  exact timeReg_bgTimeData_ring_s_pot_10_aux_assemble κc (T.pl.P m) (T.nbg m t') K₄ n L hPL hP2L
    hH.taylorU hH.taylorTh
    (fun t ht c k hk ↦ (Analysis.cnormOn_mono_set hWsubV k _).trans (hGl.uGlobal t ht c k hk))
    hTh0G (fun i hin hi1 t ht c k hk ↦ (Analysis.cnormOn_mono_set hballW k _).trans
      (hUW i hin hi1 t ht c k hk))
    (fun i hin hi1 t ht k hk ↦ (Analysis.cnormOn_le_cnorm _ k _).trans (hThG i hin hi1 t ht k hk))
    hUW hThG hsmD hsmG hDG

/-- Rows of the background vorticity of layer `m`. -/
theorem timeReg_bgTimeData_ring_s_pot_10_aux_sigmaOmGen {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (hm : 1 ≤ m) (t' : ℝ) (hab : T.pl.tIn m < t')
    (n kTop : ℕ)
    (holdsm : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.omL l z.1 (T.nodeRel m z.1 + z.2))
        (Icc (T.pl.tIn m) t' ×ˢ univ))
    (Sold : ℕ → ℕ → ℕ → ℝ) (hSold0 : ∀ l i k, 0 ≤ Sold l i k)
    (hold : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.pl.omL l s (T.nodeRel m s + x))
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (Sold l i k))
    (h0sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.omL 0 z.1 (T.nodeRel m z.1 + z.2))
      (Icc (T.pl.tIn m) t' ×ˢ univ))
    (X0 : ℕ → ℕ → ℝ) (hX00 : ∀ i k, 0 ≤ X0 i k)
    (hrow0 : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.pl.omL 0 s (T.nodeRel m s + x))
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (X0 i k))
    (hStsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 (T.node m z.1 + z.2))
      (Icc (T.pl.tIn m) t' ×ˢ univ))
    (XSt : ℕ → ℕ → ℝ) (hXSt0 : ∀ i k, 0 ≤ XSt i k)
    (hrowSt : ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ T.omSt s (T.node m s + x))
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (XSt i k)) :
    ∀ i ≤ n, ∀ k ≤ kTop, ∀ t ∈ Icc (T.pl.tIn m) t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Om s x)
        (Icc (T.pl.tIn m) t') t) ≤
        ENNReal.ofReal (XSt i k + (X0 i k +
          ∑ l ∈ Finset.Ico 1 m, Sold l i k)) := by
  intro i hi k hk t ht
  set a := T.pl.tIn m
  set Xl : ℕ → ℝ := fun l ↦ if l = 0 then X0 i k else Sold l i k with hXl
  have hXl0 : ∀ l ∈ Finset.range m, 0 ≤ Xl l := by grind
  have hlay : Analysis.cnormOn univ k (fun x ↦ iteratedDerivWithin i
      (fun s ↦ ∑ l ∈ Finset.range m, T.pl.omL l s (T.nodeRel m s + x)) (Icc a t') t) ≤
        ENNReal.ofReal (∑ l ∈ Finset.range m, Xl l) := by
    refine timeReg_bgTimeData_ring_s_pot_10_aux_sumRowsOn (Finset.range m) (fun l s x ↦
        T.pl.omL l s (T.nodeRel m s + x)) a t' hab
      univ isOpen_univ (fun l hl ↦ ?_) univ subset_rfl i k t ht Xl hXl0 (fun l hl ↦ ?_)
    · rcases Nat.eq_zero_or_pos l with rfl | hl1
      · exact h0sm
      · exact holdsm l hl1 (Finset.mem_range.1 hl)
    · rw [Analysis.cnormOn_univ]
      rcases Nat.eq_zero_or_pos l with rfl | hl1
      · simp only [hXl, ite_eq_left rfl]; exact hrow0 i hi k hk t ht
      · simp only [hXl, ite_eq_right (by omega : l ≠ 0)]; exact hold l hl1
            (Finset.mem_range.1 hl) i hi k hk t ht
  have hlaysm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ l ∈ Finset.range m,
      T.pl.omL l z.1 (T.nodeRel m z.1 + z.2)) (Icc a t' ×ˢ univ) := by
    refine ContDiffOn.sum fun l hl ↦ ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact h0sm
    · exact holdsm l hl1 (Finset.mem_range.1 hl)
  have htot := timeReg_bgTimeData_ring_s_pot_10_aux_addRowsOn (fun s x ↦ T.omSt s (T.node m s + x))
    (fun s x ↦ ∑ l ∈ Finset.range m, T.pl.omL l s (T.nodeRel m s + x)) a t' hab univ isOpen_univ
      hStsm hlaysm univ subset_rfl
    i k t ht (XSt i k) (∑ l ∈ Finset.range m, Xl l) (hXSt0 i k) (Finset.sum_nonneg hXl0)
    (by rw [Analysis.cnormOn_univ]; exact hrowSt i hi k hk t ht) hlay
  have heq : (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Om s x) (Icc a t') t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ T.omSt s (T.node m s + x) + ∑ l ∈ Finset.range m,
        T.pl.omL l s (T.nodeRel m s + x))
        (Icc a t') t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs ↦
        (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' s hs x).2.1) ht
  rw [heq, ← Analysis.cnormOn_univ]
  refine htot.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
  simp only [hXl, ite_eq_left rfl]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]

end SolutionConstruction
end Ring
end EulerBlowup
