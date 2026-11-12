/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates

public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired
import EulerBlowup.SolutionConstruction.LayerRows.Layer.Absorption

/-!
# Rows of the generators at the sites

Helpers for `siteRows_of_nodeRows_ring`: the partial rows of the temperature of the base and of a
layer, the weighted rows of the gradient error `G - Glt` of the node background, and the rows of
the generators at the sites, with the box constants discharged.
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

/-- The amplitude terms with `sqrt (κc Aflat4)` are at most multiples of `envU`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_hAbCK (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n l : ℕ) (hl : 1 ≤ l)
    (hE4 : 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P l).β)
    (hκg : Real.sqrt (κc * T.pl.Aflat4 l) ≤ T.gaugeL Cg l) (Ab : ℝ) (hAb : 0 ≤ Ab) :
    1 ≤ envU Cg T n l ∧
    Ab * Real.sqrt (κc * T.pl.Aflat4 l) ≤ Ab * envU Cg T n l ∧
    2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
      ((T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
        Real.sqrt (κc * T.pl.Aflat4 l) ≤ (2 ^ n * κc⁻¹ * Layer.rowG 18 n) * envU Cg T n l := by
  have hκ := hT.kpos
  obtain ⟨henv1, hpow⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
      hCrle hCg n l hl hE4
  obtain ⟨hgCr0, hgCr, hg1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg l hl
  have hG0 : 0 ≤ T.gaugeL Cg l := by linarith
  have hsq0 : 0 ≤ Real.sqrt (κc * T.pl.Aflat4 l) := Real.sqrt_nonneg _
  have hrowG : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  have h1 := hpow 1 (by norm_num); rw [pow_one] at h1
  have h3 := hpow 3 (by norm_num)
  refine ⟨henv1, mul_le_mul_of_nonneg_left (hκg.trans h1) hAb, ?_⟩
  have hggs : (T.pl.P l).gauge (Cr (T.pl.P l).β) * (T.pl.P l).gauge (Cr (T.pl.P l).β) *
      Real.sqrt (κc * T.pl.Aflat4 l) ≤ T.gaugeL Cg l ^ 3 := by
    calc (T.pl.P l).gauge (Cr (T.pl.P l).β) * (T.pl.P l).gauge (Cr (T.pl.P l).β) *
          Real.sqrt (κc * T.pl.Aflat4 l)
        ≤ T.gaugeL Cg l * T.gaugeL Cg l * T.gaugeL Cg l :=
          mul_le_mul (mul_le_mul hgCr hgCr hgCr0 hG0) hκg hsq0 (mul_nonneg hG0 hG0)
      _ = T.gaugeL Cg l ^ 3 := by ring
  calc 2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
        ((T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) * Real.sqrt (κc * T.pl.Aflat4 l)
      = (2 ^ n * κc⁻¹ * Layer.rowG 18 n) *
        ((T.pl.P l).gauge (Cr (T.pl.P l).β) * (T.pl.P l).gauge (Cr (T.pl.P l).β) *
          Real.sqrt (κc * T.pl.Aflat4 l)) := by ring
    _ ≤ (2 ^ n * κc⁻¹ * Layer.rowG 18 n) * T.gaugeL Cg l ^ 3 :=
      mul_le_mul_of_nonneg_left hggs (by positivity)
    _ ≤ (2 ^ n * κc⁻¹ * Layer.rowG 18 n) * envU Cg T n l :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Rows of the partials of a family from its rows of one more spatial order. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_partialRows2 {a b : ℝ}
    (hab : a < b) (U : Set R2)
    (hU : IsOpen U) (ρ : ℝ) (hρ : 0 < ρ)
    (hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U)
    (F : ℝ → R2 → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U))
    (n : ℕ) (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (A p kk)) :
    ∀ c : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ ∂[c] (F s) x) (Icc a b) t) ≤
        ENNReal.ofReal (A p (kk + 1)) :=
  fun c p hp kk t ht ↦ timeReg_layer_ampRows_ring_s_asm_5_aux_partialRowsK hab U hU ρ hρ hballU
    F hF n kk A hA0
    (fun p' hp' kk' _ t' ht' ↦ hrows p' hp' kk' t' ht') c p hp kk le_rfl t ht

/-- Rows of the partials of the base layer swirl on the disc of radius `r₀ / 2`. -/
theorem siteRows_of_nodeRows_ring_s_asm_5_aux_basePartialRowsTh (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) (Cb : ℕ → ℕ → ℝ) (hCb0 : ∀ p kk, 0 ≤ Cb p kk)
    (hCb : ∀ p ≤ n, ∀ kk : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm kk (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (Cb p kk))
    (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL 0 z.1 z.2)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL 0 s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Cb p (kk + 1)) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  set ρ : ℝ := g.r₀ / 16 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  set a : ℝ := T.pl.t k
  set bb : ℝ := T.pl.t (k + 1)
  have hab : a < bb := hSF.t_strictMono (Nat.lt_succ_self k)
  have ha0 : 0 < a := by have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hbT : bb < T.pl.Tstar := hSF.t_lt (k + 1)
  have htIn : T.pl.tIn 0 < a := by
    change T.pl.t (0 - 1) < a; rw [show (0 : ℕ) - 1 = 0 from rfl, hSF.t_zero]; exact ha0
  have hb2 : bb < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hb2T : T.pl.t (k + 2) < T.pl.Tstar := hSF.t_lt (k + 2)
  set U : Set R2 := (univ : Set R2)
  have hU : IsOpen U := isOpen_univ
  have hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U := fun _ _ ↦ mem_univ _
  obtain ⟨hu, -, -⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 2))
      (ha0.trans (hab.trans hb2)) hb2T
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL 0 z.1 z.2) (Icc a bb ×ˢ U) :=
    hu.mono (Set.prod_mono (Icc_subset_Icc ha0.le hb2.le) (subset_univ _))
  refine ⟨hF, ?_⟩
  intro c' p hp kk t ht
  set A : ℕ → ℕ → ℝ := Cb
  have hA0 : ∀ p' kk', 0 ≤ A p' kk' := hCb0
  have hrows : ∀ p' ≤ n, ∀ (kk' : ℕ), ∀ t' ∈ Icc a bb,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk' (fun x ↦
        iteratedDerivWithin p' (fun s ↦ T.pl.θL 0 s x) (Icc a bb) t') ≤
        ENNReal.ofReal (A p' kk') := by
    intro p' hp' kk' t' ht'
    have ht'0 : 0 < t' := ha0.trans_le ht'.1
    have ht'T : t' < T.pl.Tstar := lt_of_le_of_lt ht'.2 hbT
    have htIn' : T.pl.tIn 0 < t' := htIn.trans_le ht'.1
    have hEq : Set.EqOn (fun x ↦ iteratedDerivWithin p' (fun s ↦ T.pl.θL 0 s x) (Icc a bb) t')
        (SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t')
          (Metric.ball (0 : R2) (8 * ρ)) := by
      intro x _
      have hfsl : ContDiffOn ℝ ∞ (fun s ↦ T.pl.θL 0 s x) (Icc 0 (T.pl.t (k + 2))) :=
        hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
      have hfAt : ContDiffAt ℝ ∞ (fun s ↦ T.pl.θL 0 s x) t' :=
        hfsl.contDiffAt (Icc_mem_nhds ht'0 (ht'.2.trans_lt hb2))
      have hev : (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ x else 0) =ᶠ[nhds t']
          (fun s ↦ T.pl.θL 0 s x) := by
        filter_upwards [Ioi_mem_nhds htIn'] with τ hτ
        exact ite_eq_left (le_of_lt hτ)
      have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ x else 0) t' :=
        hfAt.congr_of_eventuallyEq hev
      have hfAtp : ContDiffAt ℝ (p' : ℕ∞) (fun s ↦ T.pl.θL 0 s x) t' :=
        hfAt.of_le (by exact_mod_cast le_top)
      have hcAtp : ContDiffAt ℝ (p' : ℕ∞) (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ x else 0)
          t' := hcutAt.of_le (by exact_mod_cast le_top)
      have h1 : iteratedDerivWithin p' (fun s ↦ T.pl.θL 0 s x) (Icc a bb) t' =
          iteratedDeriv p' (fun s ↦ T.pl.θL 0 s x) t' := by
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) hfAtp ht']
      have h2 : SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t' x =
          iteratedDeriv p' (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ x else 0) t' := by
        change iteratedDerivWithin p' (fun τ ↦
            if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ x else 0) (Ici 0) t' = _
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcAtp (mem_Ici.2 ht'0.le)]
      change iteratedDerivWithin p' (fun s ↦ T.pl.θL 0 s x) (Icc a bb) t' =
          SolutionConstruction.Designed.dtj p' _ t' x
      rw [h1, h2, hev.symm.iteratedDeriv_eq]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball hEq kk']
    refine (Analysis.cnormOn_mono_set (subset_univ _) kk' _).trans ?_
    rw [Analysis.cnormOn_univ]
    exact hCb p' hp' kk' t' ⟨ht'0.le, ht'T⟩
  exact siteRows_of_nodeRows_ring_s_asm_5_aux_partialRows2 hab U hU ρ hρ hballU (T.pl.θL 0) hF n A
      hA0 hrows c' p hp kk t ht

/-- The gradient error `G - Glt` of the node background as differences of the older layer swirl
gradients and of the base swirl gradient between the node and the centre. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_Erows_ident (T : Tower.TowerData g κc Pr)
    (m : ℕ) (t' s : ℝ)
    (htIn : T.pl.tIn m ≤ s) (hs : s ≤ t') (hcore : fderiv ℝ T.GamBar (T.xc s) = 0)
    (hΓ : DifferentiableAt ℝ T.GamBar (T.xc s + T.nodeRel m s))
    (hθy : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i s) (T.nodeRel m s))
    (hθ0 : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i s) 0)
    (c : Fin 2) :
    ((T.nbg m t').G s - T.pl.Glt m s) c =
      (∑ i ∈ Finset.range m, (∂[c] (T.pl.θL i s) (T.nodeRel m s) - ∂[c] (T.pl.θL i s) 0)) +
        (∂[c] T.GamBar (T.xc s + T.nodeRel m s) - ∂[c] T.GamBar (T.xc s)) := by
  set p := T.nodeRel m s with hp
  have hdθy : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.θL i s) p :=
    fun i hi ↦ hθy i (Finset.mem_range.mp hi)
  have hdθ0 : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.θL i s) 0 :=
    fun i hi ↦ hθ0 i (Finset.mem_range.mp hi)
  have hcoord : ∀ u v : ℝ, (u • (e 0 : R2) + v • e 1) c = if c = 0 then u else v := by
    intro u v
    fin_cases c <;> simp [e]
  have hGn : ((T.nbg m t').G s) c = fderiv ℝ (T.GamFlat m s) p (e c) := by
    have hTh : (T.nbg m t').Th s = fun x ↦ T.GamFlat m s (p + x) := by
      funext x; simp only [Tower.TowerData.nbg, min_eq_left hs, max_eq_left htIn, hp]
    have hpd : ∀ j : Fin 2, pd j ((T.nbg m t').Th s) 0 = fderiv ℝ (T.GamFlat m s) p (e j) := by
      intro j
      simp only [pd, hTh]
      rw [fderiv_comp_add_left, add_zero]
    change (Layer.Background.G (T.nbg m t').toBackground s) c = _
    rw [Layer.Background.G, hpd 0, hpd 1, hcoord]
    fin_cases c <;> simp
  have hGlt : (T.pl.Glt m s) c = ∑ i ∈ Finset.range m, fderiv ℝ (T.pl.θL i s) 0 (e c) := by
    have hThl : (T.pl.bg m s).Th s = fun x ↦ ∑ i ∈ Finset.range m, T.pl.θL i s x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt]
    have hpdl : ∀ j : Fin 2, pd j ((T.pl.bg m s).Th s) 0 = ∑ i ∈ Finset.range m,
        fderiv ℝ (T.pl.θL i s) 0 (e j) := by
      intro j
      simp only [pd, hThl]
      rw [fderiv_fun_sum hdθ0, sum_apply]
    change (Layer.Background.G (T.pl.bg m s) s) c = _
    rw [Layer.Background.G, hpdl 0, hpdl 1, hcoord]
    fin_cases c <;> simp
  have hΓS : DifferentiableAt ℝ (T.GamBarS s) p := by
    have : T.GamBarS s = fun x ↦ T.GamBar (T.xc s + x) := by
      funext x; simp [Tower.TowerData.GamBarS]
    rw [this]
    exact hΓ.comp p ((differentiableAt_const _).add differentiableAt_id)
  have hflat : fderiv ℝ (T.GamFlat m s) p (e c) =
      fderiv ℝ T.GamBar (T.xc s + p) (e c) + ∑ i ∈ Finset.range m,
        fderiv ℝ (T.pl.θL i s) p (e c) := by
    have hTh : T.GamFlat m s = fun x ↦ T.GamBarS s x + ∑ i ∈ Finset.range m, T.pl.θL i s x := by
      rfl
    rw [hTh, fderiv_fun_add hΓS (DifferentiableAt.fun_sum hdθy), fderiv_fun_sum hdθy, add_apply,
      sum_apply]
    congr 1
    have : T.GamBarS s = fun x ↦ T.GamBar (T.xc s + x) := by
      funext x; simp [Tower.TowerData.GamBarS]
    rw [this, fderiv_comp_add_left]
  have hsite0 : ∂[c] T.GamBar (T.xc s) = 0 := by
    unfold PDE.partialDeriv; rw [hcore, zero_apply]
  rw [PiLp.sub_apply, hGn, hGlt, hflat, hsite0, sub_zero, Finset.sum_sub_distrib]
  unfold PDE.partialDeriv
  change _ = _
  have he : ∀ i : Fin 2, (EuclideanSpace.single i (1 : ℝ) : R2) = e i := fun i ↦ rfl
  simp only [he]
  ring

/-- The amplitude rates are smooth with weighted bound `Ab` on the manoeuvre part of each stage. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Ab (NStar Cr Cg : ℝ → ℝ)
    {K : (R2 → ℝ) → (R2 → R2)} {hK : Ring3D.KaxiFacts g.r₀ K}
    {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) (hgen : T.pl.GenRows n)
    (haGs : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc (T.pl.t k) (T.pl.t (k + 1)))) :
    ∃ Ab : ℝ, 0 ≤ Ab ∧ ∀ l, 1 ≤ l → ∀ k, l ≤ k → ∀ (W : ℕ → ℝ), (∀ a, 1 ≤ W a) →
      ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) ∧
      Kit.Weight.Bdd Ab W n (T.pl.aGen l)
        (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) := by
  obtain ⟨Cgen, hCgen, hrows⟩ := timeReg_layer_ring_s_pot_6_aux_genRowsT_24 NStar Cr Cg T hT n hgen
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  refine ⟨Cgen, hCgen, fun l hl k hlk W hW ↦ ?_⟩
  set t₁ : ℝ := max (T.pl.manStart (l + 1)) (T.pl.t k)
  set bb : ℝ := T.pl.t (k + 1)
  have hk1 : 1 ≤ k := hl.trans hlk
  have hms : T.pl.manStart (l + 1) < T.pl.t (l + 1) := by
    have hmm := (hT.state (l + 1) (by omega)).1.man_mem (l + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hmm
    exact hmm.2
  have hmono : T.pl.t (l + 1) ≤ bb := hSF.t_strictMono.monotone (by omega)
  have hab : t₁ < bb := max_lt (hms.trans_le hmono) (hSF.t_strictMono (Nat.lt_succ_self k))
  have ht₁0 : 0 < t₁ := by
    have : 0 < T.pl.t k := by
      have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
    exact this.trans_le (le_max_right _ _)
  have hsub : Icc t₁ bb ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (le_max_right _ _) le_rfl
  have has : ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc t₁ bb) := (haGs l hl k hlk).mono hsub
  refine ⟨has, ?_⟩
  intro a ha s hs
  have hcont : ContinuousOn (fun s ↦
      iteratedDerivWithin a (T.pl.aGen l) (Icc t₁ bb) s) (Icc t₁ bb) :=
    has.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)
  have hint : ∀ u ∈ Ioo t₁ bb, |iteratedDerivWithin a (T.pl.aGen l) (Icc t₁ bb) u| ≤ Cgen := by
    intro u hu
    have hset : Icc t₁ bb =ᶠ[nhds u] Ici (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
      simp only [eq_iff_iff, mem_Icc, mem_Ici]
      exact ⟨fun _ ↦ ht₁0.le.trans hz.1.le, fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_congr_set hset]
    exact hrows l hl k hlk a ha u ⟨(le_max_left _ _).trans hu.1.le, hu.2.le⟩
  have h := Tower.chain_drive_classfacts_aux_closure _ _ _ _ hab hcont hint s hs
  exact h.trans (le_mul_of_one_le_right hCgen (hW a))

/-- The generator row base `Ls` is at most a constant times `envU + ψ₀ σ_flat`. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Ls (T : Tower.TowerData g κc Pr)
    (Cg : ℝ → ℝ) (n : ℕ)
    (Lf : ℕ → ℝ) (C₁ Ab Kb KA KC KK : ℝ) (hC₁ : 0 ≤ C₁) (hKb : 0 ≤ Kb) (hKA : 0 ≤ KA)
    (hKC : 0 ≤ KC) (hKK : 0 ≤ KK)
    (CE Eb CK Pb : ℕ → ℝ)
    (henv1 : ∀ l, 1 ≤ l → 1 ≤ envU Cg T n l) (hσ0 : ∀ l, 0 ≤ T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)
    (hLf : ∀ l, 1 ≤ l → Lf l ≤ Kb * envU Cg T n l)
    (hAbσ : ∀ l, 1 ≤ l → Ab * Real.sqrt (κc * T.pl.Aflat4 l) ≤ KA * envU Cg T n l)
    (hCE : ∀ l, 1 ≤ l → CE l * Eb l * Real.sqrt (κc * T.pl.Aflat4 l) ≤
      KC * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l))
    (hCK : ∀ l, 1 ≤ l → CK l * Pb l * Real.sqrt (κc * T.pl.Aflat4 l) ≤ KK * envU Cg T n l)
    (hAf : ∀ l, 1 ≤ l → ∀ k, l ≤ k → (T.nbg l (T.pl.t (k + 1))).Aflat = T.pl.Aflat4 l) :
    ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      max 1 (max (Lf l) (C₁ * T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) +
          (Ab + CE l * Eb l + CK l * Pb l) * (T.nbg l (T.pl.t (k + 1))).sigma κc ≤
        (1 + Kb + C₁ + KA + KC + KK) * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
  intro l hl k hlk
  have hσ : (T.nbg l (T.pl.t (k + 1))).sigma κc = Real.sqrt (κc * T.pl.Aflat4 l) := by
    change Real.sqrt (κc * (T.nbg l (T.pl.t (k + 1))).Aflat) = _
    rw [hAf l hl k hlk]
  rw [hσ]
  have he := henv1 l hl
  have hs := hσ0 l
  have h1 : max 1 (max (Lf l) (C₁ * T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) ≤
      1 * envU Cg T n l + Kb * envU Cg T n l + C₁ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
    have hb := hLf l hl
    have hKe : 0 ≤ Kb * envU Cg T n l := mul_nonneg hKb (zero_le_one.trans he)
    have hCe : 0 ≤ C₁ * (T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := mul_nonneg hC₁ hs
    refine max_le ?_ (max_le ?_ ?_) <;> nlinarith
  have h2 := hAbσ l hl
  have h3 := hCE l hl
  have h4 := hCK l hl
  have hsplit : (Ab + CE l * Eb l + CK l * Pb l) * Real.sqrt (κc * T.pl.Aflat4 l) =
      Ab * Real.sqrt (κc * T.pl.Aflat4 l) + CE l * Eb l * Real.sqrt (κc * T.pl.Aflat4 l) +
        CK l * Pb l * Real.sqrt (κc * T.pl.Aflat4 l) := by ring
  rw [hsplit]
  nlinarith [mul_nonneg hKA (zero_le_one.trans he), mul_nonneg hKC hs,
      mul_nonneg hKK (zero_le_one.trans he),
    mul_nonneg hKb hs, mul_nonneg hKA hs, mul_nonneg hKK hs,
      mul_nonneg hKC (zero_le_one.trans he), hs, he]

/-- Rows of the partials of a layer swirl. -/
theorem siteRows_of_nodeRows_ring_s_asm_5_aux_layerPartialRowsTh (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) :
    ∃ Crt : ℕ → ℝ, (∀ kk, 0 ≤ Crt kk) ∧ ∀ (i : ℕ), 1 ≤ i → ∀ (L Ls Ls' Lv Lv' : ℝ), 0 ≤ L →
    LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n i L Ls Ls' Lv Lv' →
      ∀ (Nn : ℝ), 0 ≤ Nn →
      (∀ j', 1 ≤ j' → j' ≤ n → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn i < t →
        ‖iteratedDerivWithin j' (T.nodeRel i) (Ici (T.pl.tIn i)) t‖ ≤ Nn) →
      ∀ (k : ℕ), 1 ≤ k → i ≤ k →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
        (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Crt (kk + 1) * (∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
            CfR Cr K hK χ₀ hχ T i (p' + ((kk + 1) + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T
              i (p' + ((kk + 1) + q)) * L ^ p' *
              (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + ((kk + 1) + q) : ℕ) : ℝ)) *
                (1 + Nn) ^ p) := by
  choose Crt hCrt0 hRT using fun kT : ℕ ↦ rowTransportOn_ring n kT
  refine ⟨Crt, hCrt0, ?_⟩
  intro i hi1 L Ls Ls' Lv Lv' hL0 hrowsi Nn hNn hNrows k hk hik
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  set ρ : ℝ := g.r₀ / 16 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  set a : ℝ := T.pl.t k
  set bb : ℝ := T.pl.t (k + 1)
  have hab : a < bb := hSF.t_strictMono (Nat.lt_succ_self k)
  have ha0 : 0 < a := by have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hbT : bb < T.pl.Tstar := hSF.t_lt (k + 1)
  have htIn : T.pl.tIn i < a := hSF.t_strictMono (show i - 1 < k by omega)
  have htIn0 : 0 ≤ T.pl.tIn i := by
    rcases Nat.eq_or_lt_of_le hi1 with h | h
    · change 0 ≤ T.pl.t (i - 1); rw [← h]; simp [hSF.t_zero]
    · change 0 ≤ T.pl.t (i - 1); have := hSF.t_strictMono (show 0 < i - 1 by omega);
          rw [hSF.t_zero] at this; exact this.le
  have hb2 : bb < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hyC : ContDiffOn ℝ ∞ (T.nodeRel i) (Ici (T.pl.tIn i) ∩ Iio T.pl.Tstar) :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth NStar Cr Cg K hK χ₀ hχ T hΘ i htIn0
  have hyS : ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a bb) := hyC.mono fun s hs ↦
      ⟨htIn.le.trans hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hαS : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel i s) (Icc a bb) := hyS.neg
  have hNa : ∀ l, 1 ≤ l → l ≤ n →
      ∀ t' ∈ Icc a bb, ‖iteratedDerivWithin l (fun s ↦ -T.nodeRel i s) (Icc a bb) t'‖ ≤ Nn := by
    intro l hl1 hln t' ht'
    rw [iteratedDerivWithin_fun_neg, norm_neg,
      timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.nodeRel i) htIn.le hab hbT hyC l t' ht']
    exact hNrows l hl1 hln t' ⟨ha0.le.trans ht'.1, lt_of_le_of_lt ht'.2 hbT⟩ (htIn.trans_le ht'.1)
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨hu, -, -⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
    T hT hΘ i hi1 (k + 2) (by omega) (by omega)
  have hFsite : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc a bb ×ˢ (univ : Set R2)) := by
    refine (hu.mono (Set.prod_mono (fun s hs ↦
        (hs.2.trans hb2.le : s ≤ T.pl.t (k + 2))) subset_rfl)).congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    exact (ite_eq_left (htIn.le.trans hs.1)).symm
  refine ⟨hFsite, ?_⟩
  set f : ℝ → R2 → ℝ := fun s y ↦ T.pl.θL i s (T.nodeRel i s + y)
  have hψ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel i z.1 + z.2) : ℝ × R2))
      (Icc a bb ×ˢ (univ : Set R2)) :=
    contDiffOn_fst.prodMk
      ((hyS.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.1 hz).1)).add contDiffOn_snd)
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a bb ×ˢ (univ : Set R2)) :=
    hFsite.comp hψ (fun z hz ↦ ⟨(Set.mem_prod.1 hz).1, mem_univ _⟩)
  set A : ℕ → ℕ → ℝ := fun p' kk' ↦
      CfR Cr K hK χ₀ hχ T i (p' + kk') * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
      (p' + kk') * L ^ p' *
    (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + kk' : ℕ) : ℝ) with hAdef
  have hCf0 : ∀ m', 0 ≤ CfR Cr K hK χ₀ hχ T i m' := fun m' ↦ by
    unfold CfR
    exact ((Classical.choose_spec
        (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β (max (Cr (T.pl.P i).β) 0)
          (le_max_right _ _) χ₀ hχ)).choose_spec.1 m').1
  have htI : a ∈ T.pl.I k := ⟨le_rfl, hab.le⟩
  obtain ⟨_, -, -, _, -, -, -, hNe⟩ :=
    fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk i hi1 hik a htI
  have hN1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog0 : 0 ≤ Real.log (T.pl.N i) := Real.log_nonneg hN1
  have hθp : 0 ≤ (T.pl.P i).thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_nonneg (by unfold LayerParams.N; positivity) _
  have hA0 : ∀ p' kk', 0 ≤ A p' kk' := fun p' kk' ↦ by
    rw [hAdef]; simp only []
    have := hCf0 (p' + kk')
    have : 0 ≤ Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + kk') := Real.rpow_nonneg hlog0 _
    have : 0 ≤ T.pl.N i ^ ((p' + kk' : ℕ) : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hrowsV : ∀ p' ≤ n, ∀ (kk' : ℕ), ∀ t' ∈ Icc a bb,
      Analysis.cnormOn (univ : Set R2) kk' (fun y ↦
        iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t') ≤ ENNReal.ofReal (A p' kk') := by
    intro p' hp' kk' t' ht'
    have ht'0 : 0 < t' := ha0.trans_le ht'.1
    have ht'T : t' < T.pl.Tstar := lt_of_le_of_lt ht'.2 hbT
    have htIn' : T.pl.tIn i < t' := htIn.trans_le ht'.1
    have hEq : Set.EqOn (fun y ↦ iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t')
        (SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t') univ := by
      intro y _
      have hyAt : ContDiffAt ℝ ∞ (T.nodeRel i) t' :=
        hyC.contDiffAt (Filter.inter_mem (Ici_mem_nhds htIn') (Iio_mem_nhds ht'T))
      have hgAt : ContDiffAt ℝ ∞ (fun τ : ℝ ↦ ((τ, T.nodeRel i τ + y) : ℝ × R2)) t' :=
        contDiffAt_id.prodMk (hyAt.add contDiffAt_const)
      have huAt : ContDiffAt ℝ ∞ (fun z : ℝ × R2 ↦
          if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0) (t', T.nodeRel i t' + y) :=
        hu.contDiffAt (prod_mem_nhds (Iic_mem_nhds (ht'.2.trans_lt hb2)) Filter.univ_mem)
      have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦
          if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t' := by
        have h := huAt.comp t' hgAt
        simpa only [Function.comp_def] using h
      have hev : (fun τ ↦ if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) =ᶠ[nhds t']
          (fun s ↦ f s y) := by
        filter_upwards [Ioi_mem_nhds htIn'] with τ hτ
        exact ite_eq_left (le_of_lt hτ)
      have hfAt : ContDiffAt ℝ ∞ (fun s ↦ f s y) t' := hcutAt.congr_of_eventuallyEq hev.symm
      have hfAtp : ContDiffAt ℝ (p' : ℕ∞) (fun s ↦ f s y) t' :=
        hfAt.of_le (by exact_mod_cast le_top)
      have hcAtp : ContDiffAt ℝ (p' : ℕ∞) (fun τ ↦
          if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t' :=
        hcutAt.of_le (by exact_mod_cast le_top)
      have h1 : iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t' =
          iteratedDeriv p' (fun s ↦ f s y) t' := by
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) hfAtp ht']
      have h2 : SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t' y =
          iteratedDeriv p' (fun τ ↦
            if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t' := by
        change iteratedDerivWithin p' (fun τ ↦
            if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) (Ici 0) t' = _
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcAtp (mem_Ici.2 ht'0.le)]
      change iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t' =
          SolutionConstruction.Designed.dtj p' _ t' y
      rw [h1, h2, hev.symm.iteratedDeriv_eq]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr isOpen_univ hEq kk', Analysis.cnormOn_univ]
    have h := hrowsi.fieldTh p' (by omega) kk' t' ⟨ht'0.le, ht'T⟩ htIn'
    rw [hAdef]
    exact h
  have hrows : ∀ p' ≤ n, ∀ (kk₀ : ℕ), ∀ t' ∈ Icc a bb,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk₀ (fun x ↦
        iteratedDerivWithin p' (fun s ↦ T.pl.θL i s x) (Icc a bb) t') ≤
        ENNReal.ofReal (Crt kk₀ * (∑ p'' ∈ Finset.range (p' + 1),
          ∑ q ∈ Finset.range (p' + 1), A p'' (kk₀ + q)) * (1 + Nn) ^ p') := by
    intro p' hp' kk₀ t' ht'
    have hmain := hRT kk₀ hab f (fun s ↦ -T.nodeRel i s) univ (Metric.ball (0 : R2) (8 * ρ))
        isOpen_univ Metric.isOpen_ball
      (fun _ _ _ _ ↦ mem_univ _) hF hαS A hA0 (fun p'' hp'' kk' _ t'' ht'' ↦
        hrowsV p'' hp'' kk' t'' ht'') Nn hNn hNa p' hp' kk₀ le_rfl t' ht'
    have hfun : (fun x ↦ iteratedDerivWithin p' (fun s ↦ f s (x + -T.nodeRel i s)) (Icc a bb) t') =
        fun x ↦ iteratedDerivWithin p' (fun s ↦ T.pl.θL i s x) (Icc a bb) t' := by
      funext x
      have hfg : (fun s ↦ f s (x + -T.nodeRel i s)) = fun s ↦ T.pl.θL i s x := by
        funext s
        change T.pl.θL i s (T.nodeRel i s + (x + -T.nodeRel i s)) = T.pl.θL i s x
        have : T.nodeRel i s + (x + -T.nodeRel i s) = x := by abel
        rw [this]
      rw [hfg]
    rw [hfun] at hmain
    exact hmain
  set B : ℕ → ℕ → ℝ := fun p' kk₀ ↦
      Crt kk₀ * (∑ p'' ∈ Finset.range (p' + 1), ∑ q ∈ Finset.range (p' + 1), A p'' (kk₀ + q)) *
      (1 + Nn) ^ p' with hBdef
  have hB0 : ∀ p' kk₀, 0 ≤ B p' kk₀ := fun p' kk₀ ↦ by
    rw [hBdef]; exact mul_nonneg (mul_nonneg (hCrt0 kk₀) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hA0 _ _)) (pow_nonneg (by linarith) _)
  intro c' p hp kk t ht
  have h := siteRows_of_nodeRows_ring_s_asm_5_aux_partialRows2 hab univ isOpen_univ ρ hρ
      (fun _ _ ↦ mem_univ _) (T.pl.θL i) hFsite n B hB0
    (fun p' hp' kk₀ t' ht' ↦ by rw [hBdef]; exact hrows p' hp' kk₀ t' ht') c' p hp kk t ht
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [hBdef, hAdef]

/-- Weighted rows of the gradient error `G - Glt` on each stage. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_Erows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ)
    (Eθ : ℕ → ℕ → ℕ → ℝ) (hEθ0 : ∀ i p kk, 0 ≤ Eθ i p kk)
    (hθrows : ∀ k, 1 ≤ k → ∀ i ≤ k,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Eθ i p (kk + 1)))
    (Np : ℝ) (hNp0 : 0 ≤ Np)
    (hxcr : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin l T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∃ AΓ : ℝ, 0 ≤ AΓ ∧ ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k + 1 →
      ∀ (Kw : ℝ), Kit.Weight.SubMult Kw (fun i ↦ T.pl.Ufan m k i) → 1 ≤ Kw →
      (∀ l, 1 ≤ T.pl.Ufan m k l) →
      ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.t k) (T.pl.t (k + 1))) →
      (∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.nodeRel m s‖ ≤ g.r₀ / 16) →
      ∀ (My : ℝ), 0 ≤ My → (∀ l, 1 ≤ l → l ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin l (T.nodeRel m) (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ My) →
      ∀ j ≤ n, ∀ δ : ℝ, 0 < δ →
      (∀ c' : Fin 2, Kit.Weight.Bdd δ (fun i ↦ T.pl.Ufan m k i) j (fun s ↦ T.nodeRel m s c')
        (Icc (T.pl.t k) (T.pl.t (k + 1)))) →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg m (T.pl.t (k + 1))).G s - T.pl.Glt m s) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) ∧
       Kit.Weight.Bdd
        ((CE * Kw * (∑ i ∈ Finset.range m, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            Eθ i p (q + 2)) * (1 + My) ^ n +
          CE * (1 + Np + My) ^ n * Kw * AΓ) * δ)
        (fun i ↦ T.pl.Ufan m k i) j (fun s ↦ ((T.nbg m (T.pl.t (k + 1))).G s - T.pl.Glt m s) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
  obtain ⟨Co, hCo0, hOD⟩ := timeReg_layer_ampRows_ring_s_for_2_aux_olderDisp n
  obtain ⟨Cs, _, hSD⟩ := siteRows_of_nodeRows_ring_s_pot_3_aux_steerDisp n
  have hGeq : T.GamBar = b.GamBar := hT.base.GamBar_eq
  have hΓsm : ContDiff ℝ ∞ T.GamBar := by
    rw [hGeq]
    have h :=
      (Tower.base_steady_s_pot_10_aux1 g b T.pl.base (fun _ ↦ (0 : ℝ)) contDiff_const (by simp)).1
    change ContDiff ℝ ∞ (fun y ↦ b.Gbar0 * b.η ‖y‖)
    exact contDiff_const.mul h
  have hΓcs : HasCompactSupport T.GamBar := by
    rw [hGeq]
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) g.R₀) fun x hx ↦ ?_
    have hx' : g.R₀ ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
    change b.Gbar0 * b.η ‖x‖ = 0
    rw [b.η_zero _ hx', mul_zero]
  have hΓfin : ∀ q : ℕ, Analysis.cnorm q T.GamBar ≠ ⊤ :=
    fun q ↦ (Analysis.cnorm_lt_top (hΓsm.of_le (by exact_mod_cast le_top)) hΓcs).ne
  set AG : ℕ → ℕ → ℝ := fun _ q ↦ (Analysis.cnorm (q + 2) T.GamBar).toReal with hAG
  have hAG0 : ∀ p q, 0 ≤ AG p q := fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨max Co Cs, le_max_of_le_left hCo0, ∑ p ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (n + 1), AG p q,
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAG0 p q, ?_⟩
  intro k hk m hm1 hmk Kw hW hKw hW1 hys hysmall My hMy hy1 j hj δ hδ hyδ c
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  set ρ : ℝ := g.r₀ / 16 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  set a : ℝ := T.pl.t k
  set bb : ℝ := T.pl.t (k + 1)
  have hab : a < bb := hSF.t_strictMono (Nat.lt_succ_self k)
  have ha0 : 0 < a := by have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hbT : bb < T.pl.Tstar := hSF.t_lt (k + 1)
  have htInm : T.pl.tIn m ≤ a := by
    change T.pl.t (m - 1) ≤ T.pl.t k
    exact hSF.t_strictMono.monotone (by omega)
  set V : Set R2 := Metric.ball (0 : R2) (8 * ρ) with hVdef
  have hV : IsOpen V := Metric.isOpen_ball
  set y : ℝ → R2 := T.nodeRel m
  set g₁ : ℕ → Fin 2 → ℝ → R2 → ℝ := fun i c s x ↦ ∂[c] (T.pl.θL i s) x with hg₁
  set E : ℕ → ℕ → ℕ → ℝ := Eθ with hEdef
  have hE0 : ∀ i < m, ∀ p kk, 0 ≤ E i p kk := fun i _ p kk ↦ hEθ0 i p kk
  have hθsm : ∀ i < m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc a bb ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc a bb,
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x) (Icc a bb) t) ≤
          ENNReal.ofReal (E i p (kk + 1)) := fun i hi ↦ hθrows k hk i (by omega)
  set A : ℕ → ℕ → ℕ → ℝ := fun i p q ↦ if i < m then E i p (q + 2) else 0 with hAdef
  have hA0 : ∀ i p q, 0 ≤ A i p q := by
    intro i p q; rw [hAdef]; simp only []
    split_ifs with hi
    · exact hE0 i hi p _
    · exact le_rfl
  set g₁ : ℕ → Fin 2 → ℝ → R2 → ℝ := fun i c s x ↦ ∂[c] (T.pl.θL i s) x
  have hslice : ∀ i < m, (∀ t ∈ Icc a bb, ∀ x : R2, DifferentiableAt ℝ (T.pl.θL i t) x) ∧
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ i c z.1 z.2)
        (Icc a bb ×ˢ (univ : Set R2)) := by
    intro i hi
    have hsm := (hθsm i hi).1
    obtain ⟨hder, hsl⟩ := Kit.fderiv_slice_contDiffOn_open (T.pl.θL i) a bb hab univ isOpen_univ hsm
    refine ⟨fun t ht x ↦ (hder t ht x (mem_univ _)).differentiableAt, fun c ↦ ?_⟩
    have h := hsl.clm_apply (contDiffOn_const (c := (EuclideanSpace.single c (1 : ℝ) : R2)))
    exact h
  have hgs : ∀ i < m, ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ i c z.1 z.2) (Icc a bb ×ˢ V) :=
    fun i hi c ↦ ((hslice i hi).2 c).mono (Set.prod_mono subset_rfl (subset_univ _))
  have hArows : ∀ i < m, ∀ c c' : Fin 2, ∀ p ≤ n, ∀ q ≤ n, ∀ t ∈ Icc a bb,
      Analysis.cnormOn V q (fun x ↦
        iteratedDerivWithin p (fun s ↦ ∂[c'] (g₁ i c s) x) (Icc a bb) t) ≤
        ENNReal.ofReal (A i p q) := by
    intro i hi c c' p hp q _ t ht
    have hF := (hslice i hi).2 c
    have h := siteRows_of_nodeRows_ring_s_asm_5_aux_partialRows2 hab univ isOpen_univ ρ hρ
        (fun _ _ ↦ mem_univ _)
      (fun s x ↦ g₁ i c s x) hF n (fun p kk ↦ E i p (kk + 1)) (fun p kk ↦ hE0 i hi p _)
      (fun p' hp' kk t' ht' ↦ (hθsm i hi).2 c p' hp' kk t' ht') c' p hp q t ht
    have hA : A i p q = E i p (q + 1 + 1) := by rw [hAdef]; simp only [hi, ite_true]
    rw [hA]; exact h
  have hyV : ∀ s ∈ Icc a bb, ∀ σ : ℝ, |σ| ≤ 4 → ∀ x ∈ Metric.ball (0 : R2) ρ, x + σ • y s ∈ V := by
    intro s hs σ hσ x hx
    rw [hVdef, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hy := hysmall s hs
    calc ‖x + σ • y s‖ ≤ ‖x‖ + ‖σ • y s‖ := norm_add_le _ _
      _ = ‖x‖ + |σ| * ‖y s‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < ρ + 4 * ρ := by
          have : |σ| * ‖y s‖ ≤ 4 * ρ :=
            mul_le_mul hσ (by rw [hρdef]; exact hy) (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 8 * ρ := by linarith
  have hOD' := hOD hab hW hKw hW1 V ρ hV hρ m g₁ hgs A hA0 hArows y hys hyV My hMy hy1
      j hj δ hδ hyδ c
  set gΓ : Fin 2 → ℝ → R2 → ℝ := fun c _ x ↦ ∂[c] T.GamBar x with hgΓ
  have hΓd : ContDiff ℝ ∞ (fderiv ℝ T.GamBar) := hΓsm.fderiv_right (by simp)
  have hgΓs : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gΓ c z.1 z.2)
      (Icc a bb ×ˢ (univ : Set R2)) := by
    intro c
    have h1 : ContDiff ℝ ∞ (fun x : R2 ↦ fderiv ℝ T.GamBar x (EuclideanSpace.single c (1 : ℝ))) :=
      hΓd.clm_apply contDiff_const
    exact (h1.comp contDiff_snd).contDiffOn
  have hAGrows : ∀ c c' : Fin 2, ∀ p ≤ n, ∀ q ≤ n, ∀ t ∈ Icc a bb,
      Analysis.cnorm q (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (gΓ c s) x) (Icc a bb) t) ≤
        ENNReal.ofReal (AG p q) := by
    intro c c' p _ q _ t _
    rcases Nat.eq_zero_or_pos p with hp0 | hp1
    · subst hp0
      simp only [iteratedDerivWithin_zero, hgΓ]
      calc Analysis.cnorm q (fun x ↦ ∂[c'] (∂[c] T.GamBar) x)
          ≤ Analysis.cnorm (q + 1) (∂[c] T.GamBar) := by
            rw [← Analysis.cnormOn_univ, ← Analysis.cnormOn_univ]
            exact Evolution.cnormOn_partialDeriv_le q _ c'
        _ ≤ Analysis.cnorm (q + 2) T.GamBar := by
            rw [← Analysis.cnormOn_univ, ← Analysis.cnormOn_univ]
            exact Evolution.cnormOn_partialDeriv_le (q + 1) _ c
        _ ≤ ENNReal.ofReal (AG 0 q) := by
          rw [hAG]; exact ENNReal.le_ofReal_iff_toReal_le (hΓfin _)
              ENNReal.toReal_nonneg |>.mpr le_rfl
    · have hz : (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (gΓ c s) x) (Icc a bb) t) =
          fun _ ↦ (0 : ℝ) := by
        funext x
        simp only [hgΓ]
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_const_of_ne (by omega), Pi.zero_apply,
          zero_apply]
      rw [hz]
      refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
      rw [Analysis.iterPartial_zero w]
      simpa using hAG0 p q
  have hSR1 := (hT.state (k + 1) (by omega)).1
  have hxcs : ContDiffOn ℝ ∞ T.xc (Icc a bb) := hSR1.xc_smooth.mono (Icc_subset_Icc_left ha0.le)
  have hSD' := hSD hab hW hKw hW1 gΓ hgΓs AG hAG0 hAGrows T.xc y hxcs hys Np hNp0 (hxcr k hk) My hMy
      hy1 j hj δ hδ hyδ c
  have hf1 : ContDiffOn ℝ ∞ (fun s ↦ ∑ i ∈ Finset.range m, (g₁ i c s (y s) - g₁ i c s 0))
      (Icc a bb) := by
    refine ContDiffOn.sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ g₁ i c s (y s)) (Icc a bb) :=
      ((hslice i hi').2 c).comp (contDiffOn_id.prodMk hys) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have h2 : ContDiffOn ℝ ∞ (fun s ↦ g₁ i c s 0) (Icc a bb) :=
      ((hslice i hi').2 c).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun s hs ↦ ⟨hs, mem_univ _⟩)
    exact h1.sub h2
  have hf2 : ContDiffOn ℝ ∞ (fun s ↦ gΓ c s (T.xc s + y s) - gΓ c s (T.xc s)) (Icc a bb) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ gΓ c s (T.xc s + y s)) (Icc a bb) :=
      (hgΓs c).comp (contDiffOn_id.prodMk (hxcs.add hys)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have h2 : ContDiffOn ℝ ∞ (fun s ↦ gΓ c s (T.xc s)) (Icc a bb) :=
      (hgΓs c).comp (contDiffOn_id.prodMk hxcs) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    exact h1.sub h2
  have hsum := Kit.Weight.Bdd.add hab (hf1.of_le (by exact_mod_cast le_top))
      (hf2.of_le (by exact_mod_cast le_top)) hOD' hSD'
  have hEq : Set.EqOn (fun s ↦ ((T.nbg m (T.pl.t (k + 1))).G s - T.pl.Glt m s) c)
      (fun s ↦ (∑ i ∈ Finset.range m, (g₁ i c s (y s) - g₁ i c s 0)) +
        (gΓ c s (T.xc s + y s) - gΓ c s (T.xc s)))
      (Icc a bb) := by
    intro s hs
    have hs0 : 0 ≤ s := ha0.le.trans hs.1
    have hsT : s < T.pl.Tstar := lt_of_le_of_lt hs.2 hbT
    have hΓdiff : DifferentiableAt ℝ T.GamBar (T.xc s + T.nodeRel m s) :=
      (hΓsm.differentiable (by simp)).differentiableAt
    exact siteRows_of_nodeRows_ring_s_asm_5_aux_Erows_ident T m (T.pl.t (k + 1)) s
        (htInm.trans hs.1) hs.2 (hcore s hs0 hsT).fderiv
      hΓdiff (fun i hi ↦ (hslice i hi).1 s hs _) (fun i hi ↦ (hslice i hi).1 s hs _) c
  refine ⟨(hf1.add hf2).congr hEq, ?_⟩
  intro mo hmo x hx
  rw [iteratedDerivWithin_congr hEq hx]
  refine (hsum mo hmo x hx).trans ?_
  have hW0 : 0 ≤ T.pl.Ufan m k mo := le_trans zero_le_one (hW1 mo)
  refine mul_le_mul_of_nonneg_right ?_ hW0
  have hsumA : (∑ i ∈ Finset.range m, ∑ p ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (n + 1), A i p q) =
      ∑ i ∈ Finset.range m, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        Eθ i p (q + 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hAdef]; simp only [him, ite_true]; rw [hEdef]
  have hS0' : 0 ≤ ∑ i ∈ Finset.range m, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        Eθ i p (q + 2) := by
    rw [← hsumA]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦
        Finset.sum_nonneg fun q _ ↦ hA0 i p q
  rw [hsumA]
  set S : ℝ := ∑ i ∈ Finset.range m, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        Eθ i p (q + 2)
  have hS0 : 0 ≤ S := hS0'
  set SG : ℝ := ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AG p q
  have hSG0 : 0 ≤ SG := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hAG0 p q
  have hKw0 : 0 ≤ Kw := by linarith
  have hNp2 : 0 ≤ (1 + Np + My) ^ n := by positivity
  have hMy2 : 0 ≤ (1 + My) ^ n := by positivity
  have h1 : Co * Kw * S * (1 + My) ^ n * δ ≤ max Co Cs * Kw * S * (1 + My) ^ n * δ := by
    have := le_max_left Co Cs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right this hKw0) hS0) hMy2) hδ.le
  have h2 : Cs * (1 + Np + My) ^ n * Kw * SG * δ ≤ max Co Cs * (1 + Np + My) ^ n * Kw * SG * δ := by
    have := le_max_right Co Cs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right this hNp2) hKw0) hSG0) hδ.le
  calc Co * Kw * S * (1 + My) ^ n * δ + Cs * (1 + Np + My) ^ n * Kw * SG * δ
      ≤ max Co Cs * Kw * S * (1 + My) ^ n * δ + max Co Cs * (1 + Np + My) ^ n * Kw * SG * δ :=
        add_le_add h1 h2
    _ = (max Co Cs * Kw * S * (1 + My) ^ n + max Co Cs * (1 + Np + My) ^ n * Kw * SG) * δ := by ring

/-- Weighted rows of the gradient error with the slow weights `varpiS^a`. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Eb (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ)
    (Eθ : ℕ → ℕ → ℕ → ℝ) (hEθ0 : ∀ i p kk, 0 ≤ Eθ i p kk)
    (hθrows : ∀ k, 1 ≤ k → ∀ i ≤ k,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Eθ i p (kk + 1)))
    (Np : ℝ) (hNp0 : 0 ≤ Np)
    (hxcr : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin l T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np)
    (hϖ1 : ∀ l, 1 ≤ T.pl.varpiS l)
    (hR : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1)) :
    ∃ KE : ℝ, 0 ≤ KE ∧ ∃ AΓ : ℝ, 0 ≤ AΓ ∧ ∃ CU : ℝ, 1 ≤ CU ∧ ∃ Kw : ℝ, 1 ≤ Kw ∧ ∃ CR : ℝ, 0 ≤ CR ∧
      ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ c : Fin 2,
        ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg l (T.pl.t (k + 1))).G s - T.pl.Glt l s) c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) ∧
        Kit.Weight.Bdd
          (CU *
            ((KE * Kw * (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1),
              Eθ i p (q + 2)) *
                (1 + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n +
              KE *
                (1 + Np + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n *
                Kw * AΓ) *
            (CR * (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l +
              T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l))))
          (fun a ↦ T.pl.varpiS l ^ a) n (fun s ↦ ((T.nbg l (T.pl.t (k + 1))).G s - T.pl.Glt l s) c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
  obtain ⟨KE, hKE0, AΓ, hAΓ0, hE⟩ :=
    siteRows_of_nodeRows_ring_s_asm_5_aux_Erows NStar Cr Cg K hK χ₀ hχ η T hT hcore
    n Eθ hEθ0 hθrows Np hNp0 hxcr
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨Ks, hKs⟩ := hFS.U_submult
  choose Cv hCv using hFS.U_varpi
  obtain ⟨CU, hCU⟩ : ∃ x : ℝ, x = max 1 (∑ a ∈ Finset.range (n + 1), |Cv a|) := ⟨_, rfl⟩
  have hCU1 : 1 ≤ CU := by rw [hCU]; exact le_max_left _ _
  have hCU0 : 0 ≤ CU := zero_le_one.trans hCU1
  have hUv : ∀ l k a, l ≤ k → a ≤ n → T.pl.Ufan l k a ≤ CU * T.pl.varpiS l ^ a := by
    intro l k a hlk ha
    have h1 := hCv a l k hlk
    have hϖ0 : 0 ≤ T.pl.varpiS l ^ a := pow_nonneg (zero_le_one.trans (hϖ1 l)) _
    have h2 : Cv a ≤ CU := by
      rw [hCU]
      refine le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _))
      exact Finset.single_le_sum (f := fun a ↦ |Cv a|) (fun a _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (by omega))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hϖ0)
  have hU1 : ∀ l k a, l ≤ k → 1 ≤ T.pl.Ufan l k a := fun l k a hlk ↦
    (one_le_pow₀ (hϖ1 l)).trans (hFS.U_own l k a hlk)
  obtain ⟨Kw, hKw⟩ : ∃ x : ℝ, x = max 1 Ks := ⟨_, rfl⟩
  have hKw1 : 1 ≤ Kw := by rw [hKw]; exact le_max_left _ _
  have hKw0 : 0 ≤ Kw := zero_le_one.trans hKw1
  have hSub : ∀ l k, l ≤ k → Kit.Weight.SubMult Kw (fun a ↦ T.pl.Ufan l k a) := by
    intro l k hlk
    refine ⟨fun a ↦ hFS.U_pos l k a hlk, fun a b' ↦ (hKs l k a b' hlk).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by rw [hKw]; exact le_max_right _ _) (hFS.U_pos l k _ hlk).le
  obtain ⟨C, hC0, hRr⟩ := hR
  refine ⟨KE, hKE0, AΓ, hAΓ0, CU, hCU1, Kw, hKw1, C * Kw + 1, by positivity, ?_⟩
  intro k hk l hl1 hlk c
  set a : ℝ := T.pl.t k
  set bb : ℝ := T.pl.t (k + 1)
  have hab : a < bb := hSF.t_strictMono (Nat.lt_succ_self k)
  have ha0 : 0 < a := by have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hbT : bb < T.pl.Tstar := hSF.t_lt (k + 1)
  have hb2 : bb < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have htIn : T.pl.tIn l < a := hSF.t_strictMono (show l - 1 < k by omega)
  have hml : max l 1 = l := Nat.max_eq_left hl1
  have hmk : max l k = k := Nat.max_eq_right hlk
  have hmk1 : max l (k + 1) = k + 1 := Nat.max_eq_right (by omega)
  set s2 : ℝ := T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l
  set s17 : ℝ := T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l with hs17
  have hNl : 0 < T.pl.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l
  have hN1l : 1 ≤ T.pl.N l := by
    obtain ⟨-, -, -, -, -, -, -, hNe⟩ :=
      fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk l hl1 hlk a ⟨le_rfl, hab.le⟩
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNPl : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N, show l ≠ 0 by omega]
  have hgL0 : 0 ≤ T.gaugeL Cg l := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (hNPl ▸ hN1l)) _
  have hσ0 : 0 ≤ T.pl.sigmaFlat l := by unfold Tower.TowerData.sigmaFlat; positivity
  have hs20 : 0 ≤ s2 := mul_nonneg (Real.rpow_nonneg hNl.le _) hgL0
  have hs170 : 0 ≤ s17 := mul_nonneg (mul_nonneg hσ0 (Real.rpow_nonneg hNl.le _)) hgL0
  have hϖl1 := hϖ1 l
  have hys : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a bb) := by
    have h1 : ContDiffOn ℝ ∞ (T.node l) (Icc a bb) := (hΘ.node l).mono fun s hs ↦
        ⟨htIn.le.trans hs.1, lt_of_le_of_lt hs.2 hbT⟩
    have h2 : ContDiffOn ℝ ∞ T.xc (Icc a bb) := hΘ.xc.mono fun s hs ↦
        ⟨ha0.le.trans hs.1, lt_of_le_of_lt hs.2 hbT⟩
    exact h1.sub h2
  have h0 : ∀ s ∈ Icc a bb, ‖T.nodeRel l s‖ ≤ C * s2 := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have h := (hRr k hk l (by omega) s ⟨hs.1, hlt⟩ (hlt.trans hbT) (htIn.le.trans hs.1)).1
      rwa [hml] at h
    · have h := (hRr (k + 1) (by omega) l (by omega) s ⟨heq.ge, heq ▸ hb2⟩ (heq ▸ hbT)
          (htIn.le.trans hs.1)).1
      rwa [hml] at h
  have hrow : ∀ a', 1 ≤ a' → a' ≤ n + 1 → ∀ s ∈ Icc a bb,
      ‖iteratedDerivWithin a' (T.nodeRel l) (Icc a bb) s‖ ≤ C * s17 * T.pl.Ufan l k (a' - 1) := by
    intro a' ha1 ha2
    have hcont : ContinuousOn (fun s ↦
        ‖iteratedDerivWithin a' (T.nodeRel l) (Icc a bb) s‖) (Icc a bb) :=
      continuous_norm.comp_continuousOn
        (hys.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab))
    have hint : ∀ u ∈ Ioo a bb, |‖iteratedDerivWithin a' (T.nodeRel l) (Icc a bb) u‖| ≤
        C * s17 * T.pl.Ufan l k (a' - 1) := by
      intro u hu
      rw [abs_norm]
      have hset : Icc a bb =ᶠ[nhds u] Ici (T.pl.tIn l) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
        simp only [eq_iff_iff, mem_Icc, mem_Ici]
        exact ⟨fun _ ↦ htIn.le.trans hz.1.le, fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
      rw [iteratedDerivWithin_congr_set hset]
      have h := (hRr k hk l (by omega) u ⟨hu.1.le, hu.2⟩ (hu.2.trans hbT) (htIn.le.trans hu.1.le)).2
          a' ha1 ha2 (fun h ↦ absurd h (by omega))
      rw [hml, hmk] at h
      simpa [hs17, mul_assoc] using h
    intro s hs
    have := Tower.chain_drive_classfacts_aux_closure _ _ _ _ hab hcont hint s hs
    rwa [abs_norm] at this
  set δ : ℝ := (C * Kw + 1) * (s2 + s17) with hδdef
  have hysmall : ∀ s ∈ Icc a bb, ‖T.nodeRel l s‖ ≤ g.r₀ / 16 := by
    intro s hs
    have hd : ‖T.nodeRel l s‖ ≤ 2 * s2 := by
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · have h := siteRows_of_nodeRows_ring_s_asm_5_aux_dist hT k hk l (by omega) s ⟨hs.1, hlt⟩
            (hlt.trans hbT) (htIn.le.trans hs.1)
        rwa [hml] at h
      · have h := siteRows_of_nodeRows_ring_s_asm_5_aux_dist hT (k + 1) (by omega) l (by omega) s
            ⟨heq.ge, heq ▸ hb2⟩ (heq ▸ hbT)
          (htIn.le.trans hs.1)
        rwa [hml] at h
    have hm := timeReg_layer_ampRows_ring_s_cyl_6_aux_scaleMono NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg hΘ.crle hΘ.cg l hl1
    have hc0 := hΘ.core0
    have h1 := b.ell0_le
    have h2 := g.R₀_le
    have : s2 ≤ b.ell0 / 4 := hm.trans hc0
    linarith
  have hsucc : ∀ a', 1 ≤ a' → T.pl.Ufan l k (a' - 1) ≤ Kw * T.pl.Ufan l k a' := by
    intro a' ha'
    have h1 := (hSub l k hlk).mul_le (a' - 1) 1
    rw [show a' - 1 + 1 = a' by omega] at h1
    have h2 : T.pl.Ufan l k (a' - 1) ≤ T.pl.Ufan l k (a' - 1) * T.pl.Ufan l k 1 :=
      le_mul_of_one_le_right (hFS.U_pos l k _ hlk).le (hU1 l k 1 hlk)
    exact h2.trans h1
  have hyδ : ∀ c' : Fin 2, Kit.Weight.Bdd δ (fun a ↦ T.pl.Ufan l k a) n (fun s ↦ T.nodeRel l s c')
      (Icc a bb) := by
    intro c' a' ha' s hs
    rw [← Layer.timeRows_quad_pres_aux_proj hab _ hys a' _ hs c']
    refine (abs_apply_le_norm _ c').trans ?_
    rcases Nat.eq_zero_or_pos a' with h0 | h1
    · subst h0
      rw [iteratedDerivWithin_zero]
      refine (h0 s hs).trans ?_
      have hU0 := hU1 l k 0 hlk
      have : C * s2 ≤ δ := by
        rw [hδdef]; nlinarith [mul_le_mul_of_nonneg_left hKw1 (mul_nonneg hC0 hs20),
            mul_nonneg (mul_nonneg hC0 hKw0) hs170, hs20, hs170]
      calc C * s2 ≤ δ := this
        _ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * T.pl.Ufan l k 0 := mul_le_mul_of_nonneg_left hU0 (by positivity)
    · refine (hrow a' h1 (by omega) s hs).trans ?_
      calc C * s17 * T.pl.Ufan l k (a' - 1) ≤ C * s17 * (Kw * T.pl.Ufan l k a') :=
            mul_le_mul_of_nonneg_left (hsucc a' h1) (mul_nonneg hC0 hs170)
        _ = (C * Kw) * s17 * T.pl.Ufan l k a' := by ring
        _ ≤ δ * T.pl.Ufan l k a' := by
            refine mul_le_mul_of_nonneg_right ?_ (hFS.U_pos l k _ hlk).le
            rw [hδdef]; nlinarith [mul_nonneg (mul_nonneg hC0 hKw0) hs20, hs20, hs170]
  set My : ℝ := (C * Kw + 1) * CU * s17 * T.pl.varpiS l ^ n with hMydef
  have hMy0 : 0 ≤ My := by positivity
  have hy1 : ∀ a', 1 ≤ a' → a' ≤ n →
      ∀ s ∈ Icc a bb, ‖iteratedDerivWithin a' (T.nodeRel l) (Icc a bb) s‖ ≤ My := by
    intro a' ha1 ha2 s hs
    refine (hrow a' ha1 (by omega) s hs).trans ?_
    have hU : T.pl.Ufan l k (a' - 1) ≤ CU * T.pl.varpiS l ^ n := by
      refine (hUv l k (a' - 1) hlk (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hCU0)
      exact pow_le_pow_right₀ hϖl1 (by omega)
    calc C * s17 * T.pl.Ufan l k (a' - 1) ≤
          C * s17 * (CU * T.pl.varpiS l ^ n) := mul_le_mul_of_nonneg_left hU (mul_nonneg hC0 hs170)
      _ ≤ (C * Kw + 1) * s17 * (CU * T.pl.varpiS l ^ n) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hs170) (by positivity)
          nlinarith [mul_nonneg hC0 (sub_nonneg.2 hKw1)]
      _ = My := by rw [hMydef]; ring
  have hNe : Real.exp 1 ≤ T.pl.N l := by
    obtain ⟨-, -, -, -, -, -, -, hNe⟩ :=
      fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk l hl1 hlk a ⟨le_rfl, hab.le⟩
    exact hNe
  have hN1l' : 1 < (T.pl.P l).N := by
    rw [← hNPl]; exact lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hs2pos : 0 < s2 := by
    have hg : 0 < T.gaugeL Cg l := by
      unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
      exact Real.rpow_pos_of_pos (Real.log_pos hN1l') _
    exact mul_pos (Real.rpow_pos_of_pos hNl _) hg
  have hδpos : 0 < δ := by positivity
  obtain ⟨hEs, hEb⟩ := hE k hk l hl1 (by omega) Kw (hSub l k hlk) hKw1 (fun a' ↦ hU1 l k a' hlk) hys
      hysmall My hMy0 hy1
    n le_rfl δ hδpos hyδ c
  refine ⟨hEs, ?_⟩
  have hF0 := Kit.Weight.Bdd.nonneg hEb (hSub l k hlk) (nonempty_Icc.2 hab.le)
  exact Kit.Weight.Bdd.weight_le_mul hEb hF0 (fun m hm ↦ hUv l k m hlk hm)

/-- Rows of the generators at the sites for every node recipe. -/
private theorem siteRows_of_nodeRows_ring_s_asm_5_aux_genW (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ)
    (Eθ : ℕ → ℕ → ℕ → ℝ) (hEθ0 : ∀ i p kk, 0 ≤ Eθ i p kk)
    (hθrows : ∀ k, 1 ≤ k → ∀ i ≤ k,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Eθ i p (kk + 1)))
    (Np : ℝ) (hNp0 : 0 ≤ Np)
    (hxcr : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin l T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np)
    (hϖ1 : ∀ l, 1 ≤ T.pl.varpiS l)
    (hR : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1))
    (hκ : 0 < κc) (hgen : T.pl.GenRows n)
    (haGs : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc (T.pl.t k) (T.pl.t (k + 1))))
    (Lf : ℕ → ℝ)
    (hbg : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1)))) (K₄ : Layer.S4Const),
      T.IsKinOnRing l (T.pl.t (k + 1)) R →
      Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β) →
      Layer.AmpBound (T.pl.P l) R →
      Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄ → T.pl.N (l - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P l) (T.nbg l (T.pl.t (k + 1))) K₄ n (Lf l))
    (hAf : ∀ l, 1 ≤ l → ∀ k, l ≤ k → (T.nbg l (T.pl.t (k + 1))).Aflat = T.pl.Aflat4 l)
    (hA1 : ∀ l, 1 ≤ l → 1 ≤ T.pl.Aflat4 l) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ Ab : ℝ, 0 ≤ Ab ∧
    ∃ KE : ℝ, 0 ≤ KE ∧ ∃ AΓ : ℝ, 0 ≤ AΓ ∧ ∃ CU : ℝ, 1 ≤ CU ∧ ∃ Kw : ℝ, 1 ≤ Kw ∧ ∃ CR : ℝ, 0 ≤ CR ∧
      (∀ l, T.pl.varpiS l ≤ C₁ * T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) ∧
      ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1)))) (K₄ : Layer.S4Const),
        T.IsKinOnRing l (T.pl.t (k + 1)) R →
        Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β) →
        Layer.AmpBound (T.pl.P l) R →
        Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄ →
        T.pl.N (l - 1) ≤ K₄.P →
        ∀ a ≤ n, ∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)),
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
            (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) s‖ ≤
            (Ab +
              (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
                2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
                  ((max 1
                    (2 ^ n * 1 * (2 ^ n * 1 *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
                      2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) /
                    ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n / ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) * (CU *
                      ((KE * Kw * (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1),
                        ∑ q ∈ Finset.range (n + 1),
              Eθ i p (q + 2)) *
                (1 + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n +
              KE *
                (1 + Np + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n *
                Kw * AΓ) *
            (CR * (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l +
              T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l)))) +
              (2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
                ((T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
            (max 1 (max (Lf l) (C₁ * T.pl.psi0 (l + 1) * T.pl.sigmaFlat l))) ^ a := by
  classical
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  have hC₁0 : 0 ≤ C₁ := by
    have h := (hC₁ 0).2
    have hpos := (hFS.pos 0)
    by_contra hneg
    push Not at hneg
    have : C₁ * T.pl.sigmaFlat 0 * T.pl.psi0 1 ≤ 0 := by
      have hs : 0 ≤ T.pl.sigmaFlat 0 := by unfold Tower.TowerData.sigmaFlat; positivity
      have := mul_nonneg hs hpos.1.le
      nlinarith
    linarith [hpos.2]
  obtain ⟨Ab, hAb0, hAbW⟩ :=
    siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Ab NStar Cr Cg T hT n hgen haGs
  obtain ⟨KE, hKE0, AΓ, hAΓ0, CU, hCU1, Kw, hKw1, CR, hCR0, hEb⟩ :=
    siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Eb NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore
      n Eθ hEθ0 hθrows
      Np hNp0 hxcr hϖ1 hR
  refine ⟨C₁, hC₁0, Ab, hAb0, KE, hKE0, AΓ, hAΓ0, CU, hCU1, Kw, hKw1, CR, hCR0,
    fun l ↦ by have := (hC₁ l).2; linarith [mul_comm (T.pl.sigmaFlat l) (T.pl.psi0 (l + 1))], ?_⟩
  intro l hl k hlk R K₄ hKin hH hAmp hGl _ a ha s hs
  set Lg : ℝ := max 1 (max (Lf l) (C₁ * T.pl.psi0 (l + 1) * T.pl.sigmaFlat l))
  have hLg1 : 1 ≤ Lg := le_max_left _ _
  have hLfLg : Lf l ≤ Lg := (le_max_left _ _).trans (le_max_right _ _)
  have hϖLg : T.pl.varpiS l ≤ Lg := by grind
  have hϖ0 : 0 ≤ T.pl.varpiS l := zero_le_one.trans (hϖ1 l)
  set t₁ : ℝ := max (T.pl.manStart (l + 1)) (T.pl.t k)
  have hk1 : 1 ≤ k := hl.trans hlk
  have hms : T.pl.manStart (l + 1) < T.pl.t (l + 1) := by
    have hmm := (hT.state (l + 1) (by omega)).1.man_mem (l + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hmm
    exact hmm.2
  have hmono : T.pl.t (l + 1) ≤ (T.pl.t (k + 1)) := hSF.t_strictMono.monotone (by omega)
  have hslab : T.pl.t k < (T.pl.t (k + 1)) := hSF.t_strictMono (Nat.lt_succ_self k)
  have ht₁b : t₁ < (T.pl.t (k + 1)) := max_lt (hms.trans_le hmono) hslab
  have htIn₁ : T.pl.tIn l ≤ t₁ := by
    have : T.pl.tIn l ≤ T.pl.t k := (hSF.t_strictMono.monotone (show l - 1 ≤ k by omega))
    exact this.trans (le_max_right _ _)
  have hsub : Icc t₁ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (le_max_right _ _) le_rfl
  obtain ⟨has, hA⟩ := hAbW l hl k hlk (fun a ↦ Lg ^ a) (fun a ↦ one_le_pow₀ hLg1)
  have hEw : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ((T.nbg l (T.pl.t (k + 1))).G s - T.pl.Glt l s) c)
      (Icc t₁ (T.pl.t (k + 1))) ∧
      Kit.Weight.Bdd
        (CU *
          ((KE * Kw * (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
              Eθ i p (q + 2)) *
                (1 + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n +
              KE *
                (1 + Np + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n *
                Kw * AΓ) *
            (CR * (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l +
              T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l))))
        (fun a ↦ Lg ^ a) n (fun s ↦ ((T.nbg l (T.pl.t (k + 1))).G s - T.pl.Glt l s) c)
          (Icc t₁ (T.pl.t (k + 1))) := by
    intro c
    obtain ⟨hEs, hEb'⟩ := hEb k hk1 l hl hlk c
    refine ⟨hEs.mono hsub, ?_⟩
    have hF0 := Kit.Weight.Bdd.nonneg hEb' (W := fun a ↦ T.pl.varpiS l ^ a)
      ⟨fun a ↦ pow_pos (lt_of_lt_of_le zero_lt_one (hϖ1 l)) _, fun m m' ↦ by
        rw [← pow_add, one_mul]⟩ (nonempty_Icc.2 hslab.le)
    have hW := Kit.Weight.Bdd.weight_mono hEb' hF0 (W' := fun a ↦ Lg ^ a) (fun m _ ↦
        pow_le_pow_left₀ hϖ0 hϖLg m)
    intro m hm x hx
    rw [iteratedDerivWithin_Icc_subset ht₁b (le_max_right _ _) le_rfl hEs hx]
    exact hW m hm x (hsub hx)
  have hcall := bbarOnWindow3_ring Cr T hκ n l hl k (Lf l)
    (hbg l hl k hlk) R hKin K₄ hH hAmp hGl (hAf l hl k hlk) (hA1 l hl) Lg hLfLg htIn₁
      ht₁b Ab has hA _
    (fun c ↦ (hEw c).1) (fun c ↦ (hEw c).2)
  exact hcall.2 a ha s hs

/-- The generator rows with the box constants discharged. -/
theorem siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Ls_discharged (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (Kc : ℝ) (L : ℕ → ℝ) (hL0 : ∀ i, 1 ≤ i → 0 ≤ L i)
    (Eθ : ℕ → ℕ → ℕ → ℝ) (hEθ0 : ∀ i p kk, 0 ≤ Eθ i p kk)
    (hθrows : ∀ k, 1 ≤ k → ∀ i ≤ k,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL i z.1 z.2)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) ∧
      ∀ c' : Fin 2, ∀ p ≤ n, ∀ (kk : ℕ), ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (T.pl.θL i s) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Eθ i p (kk + 1)))
    (Chat : ℝ) (hChat : 0 ≤ Chat) (Fθ : ℕ → ℝ)
    (hEle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ i p kk ≤
      Chat * Fθ i * (1 + L i) ^ n * (T.pl.P i).thetaPark * T.pl.N i ^ (((3 * n + 3 : ℕ)) : ℝ))
    (Jθ : ℝ) (hJθ : 0 ≤ Jθ) (hFθ : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l →
      Fθ i ≤ Jθ * T.pl.N l ^ (1 / 5 : ℝ))
    (Cb : ℕ → ℕ → ℝ) (hCb0 : ∀ p kk, 0 ≤ Cb p kk)
    (hEbase : ∀ p ≤ n, ∀ kk ≤ n + 2, Eθ 0 p kk ≤ Cb p kk)
    (Np : ℝ) (hNp0 : 0 ≤ Np)
    (hxcr : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin l T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np)
    (hϖ1 : ∀ l, 1 ≤ T.pl.varpiS l)
    (hR : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1))
    (hκ : 0 < κc) (hgen : T.pl.GenRows n)
    (haGs : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc (T.pl.t k) (T.pl.t (k + 1))))
    (Lf : ℕ → ℝ)
    (hbg : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1)))) (K₄ : Layer.S4Const),
      T.IsKinOnRing l (T.pl.t (k + 1)) R →
      Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β) →
      Layer.AmpBound (T.pl.P l) R →
      Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄ → T.pl.N (l - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P l) (T.nbg l (T.pl.t (k + 1))) K₄ n (Lf l))
    (hAf : ∀ l, 1 ≤ l → ∀ k, l ≤ k → (T.nbg l (T.pl.t (k + 1))).Aflat = T.pl.Aflat4 l)
    (hA1 : ∀ l, 1 ≤ l → 1 ≤ T.pl.Aflat4 l)
    (hKc : 1 ≤ Kc) (hLcap : ∀ i, 1 ≤ i → L i ≤ Kc * envU Cg T n i)
    (Kb : ℝ) (hKb : 0 ≤ Kb) (hLf : ∀ l, 1 ≤ l → Lf l ≤ Kb * envU Cg T n l)
    (hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i)
    (hκg : ∀ l, 1 ≤ l → Real.sqrt (κc * T.pl.Aflat4 l) ≤ T.gaugeL Cg l)
    (hE4 : ∀ l, 1 ≤ l → 4 * Cg (T.pl.P l).β ≤ EregS7 Pr Cg n (T.pl.P l).β) :
    ∃ Lg bbar : ℕ → ℝ, ∃ Kg : ℝ, 1 ≤ Kg ∧ (∀ l, 0 ≤ Lg l) ∧ (∀ l, 0 ≤ bbar l) ∧
      (∀ l, 1 ≤ l → ∀ k, l ≤ k →
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1)))) (K₄ : Layer.S4Const),
        T.IsKinOnRing l (T.pl.t (k + 1)) R →
        Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β) →
        Layer.AmpBound (T.pl.P l) R →
        Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄ →
        T.pl.N (l - 1) ≤ K₄.P →
        ∀ a ≤ n, ∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)),
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
            (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) s‖ ≤
            bbar l * Lg l ^ a) ∧
      (∀ l, 1 ≤ l → ∀ k, l ≤ k → Lg l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc ≤
        Kg * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) := by
  obtain ⟨C₁, hC₁0, Ab, hAb0, KE, hKE0, AΓ, hAΓ0, CU, hCU1, Kw, hKw1, CR, hCR0, _, hgw⟩ :=
    siteRows_of_nodeRows_ring_s_asm_5_aux_genW NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore
      n Eθ hEθ0 hθrows
      Np hNp0 hxcr hϖ1 hR hκ hgen haGs Lf hbg hAf hA1
  obtain ⟨Jc, _, _⟩ := exists_cfR_mul_log_rpow_le_N_rpow_one_fifth NStar Cr Cg K hK χ₀ hχ η hΘ.nreg
      hΘ.regR T hT hCrle (2 * n + 2)
  obtain ⟨KC, hKC0, hCE⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_hCET NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle hΘ.cg n
    CU Kw KE AΓ Np CR Kc Jθ (zero_le_one.trans hCU1) (zero_le_one.trans hKw1) hKE0 hAΓ0 hNp0 hCR0
      hKc hJθ Cb hCb0 Eθ hEθ0 Chat hChat Fθ L
    (fun i hi ↦ ⟨hL0 i hi, hLcap i hi⟩) hEle hEbase hκg hFθ
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hrowG0 : 0 ≤ Layer.rowG 18 n := by unfold Layer.rowG; positivity
  set Lg : ℕ → ℝ := fun l ↦ max 1 (max (Lf l) (C₁ * T.pl.psi0 (l + 1) * T.pl.sigmaFlat l))
  set CE : ℕ → ℝ := fun l ↦
      (2 ^ n * 1 * (2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
        2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) *
                  ((max 1
                    (2 ^ n * 1 * (2 ^ n * 1 *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) +
                      2 ^ n * 1 * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) *
                      (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1)) /
                    ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n / ((2 :
                      ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) with hCEdef
  set Eb : ℕ → ℝ := fun l ↦
      (CU *
        ((KE * Kw * (∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
              Eθ i p (q + 2)) *
                (1 + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n +
              KE *
                (1 + Np + CR * CU * (T.pl.sigmaFlat l * T.pl.N l ^
                  (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * T.pl.varpiS l ^ n) ^ n *
                Kw * AΓ) *
            (CR * (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l +
              T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) *
                T.gaugeL Cg l)))) with hEbdef
  set CK : ℕ → ℝ := fun l ↦
      2 ^ n * 1 * κc⁻¹ * (Layer.rowG 18 n * (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1) with hCKdef
  set Pb : ℕ → ℝ := fun l ↦ (T.pl.P l).gauge (Cr (T.pl.P l).β) * 1 with hPbdef
  set bbar : ℕ → ℝ := fun l ↦ Ab + CE l * Eb l + CK l * Pb l with hbbardef
  have hgauge0 : ∀ l, 1 ≤ l → 0 ≤ (T.pl.P l).gauge (Cr (T.pl.P l).β) := by
    intro l hl
    have hNPl : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N, show l ≠ 0 by omega]
    unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg (Real.log_nonneg (hNPl ▸ hN1 l hl)) _
  have hgL0 : ∀ l, 1 ≤ l → 0 ≤ T.gaugeL Cg l := by
    intro l hl
    have hNPl : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N, show l ≠ 0 by omega]
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_nonneg
        (Real.log_nonneg (hNPl ▸ hN1 l hl)) _
  have hσ0 : ∀ l, 0 ≤ T.pl.psi0 (l + 1) * T.pl.sigmaFlat l := fun l ↦
    mul_nonneg (hFS.pos l).1.le (by unfold Tower.TowerData.sigmaFlat; positivity)
  have hSl0 : ∀ l, 0 ≤ ∑ i ∈ Finset.range l, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      Eθ i p (q + 2) := fun l ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      hEθ0 i p (q + 2)
  have hEb0 : ∀ l, 1 ≤ l → 0 ≤ Eb l := by
    intro l hl
    simp only [hEbdef]
    have := hSl0 l; have := hgL0 l hl
    have hs17 : 0 ≤ T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l :=
      mul_nonneg (mul_nonneg (by unfold Tower.TowerData.sigmaFlat; positivity)
        (Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l).le _)) (hgL0 l hl)
    have hs2 : 0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l :=
      mul_nonneg (Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l).le _)
        (hgL0 l hl)
    have hϖ : 0 ≤ T.pl.varpiS l ^ n := pow_nonneg (zero_le_one.trans (hϖ1 l)) _
    positivity
  have hCE0 : ∀ l, 1 ≤ l → 0 ≤ CE l := by
    intro l hl
    simp only [hCEdef]
    have hg := hgauge0 l hl
    positivity
  have hCK0 : ∀ l, 1 ≤ l → 0 ≤ CK l := by
    intro l hl; simp only [hCKdef]; have := hgauge0 l hl; have := hκ.le; positivity
  have hPb0 : ∀ l, 1 ≤ l → 0 ≤ Pb l := by
    intro l hl; simp only [hPbdef]; have := hgauge0 l hl; positivity
  refine ⟨Lg, fun l ↦ if 1 ≤ l then bbar l else 0, 1 + Kb + C₁ + Ab + KC +
      2 ^ n * κc⁻¹ * Layer.rowG 18 n, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ 2 ^ n * κc⁻¹ * Layer.rowG 18 n := by have := hκ.le; positivity
    linarith
  · intro l; exact le_trans zero_le_one (le_max_left _ _)
  · intro l
    dsimp only
    split_ifs with hl
    · simp only [hbbardef]
      have := hCE0 l hl; have := hEb0 l hl; have := hCK0 l hl; have := hPb0 l hl
      positivity
    · exact le_rfl
  · intro l hl k hlk R K₄ hKin hH hAmp hGl hNP a ha s hs
    dsimp only
    rw [ite_eq_left hl]
    exact hgw l hl k hlk R K₄ hKin hH hAmp hGl hNP a ha s hs
  · intro l hl k hlk
    dsimp only
    rw [ite_eq_left hl]
    have h := siteRows_of_nodeRows_ring_s_asm_5_aux_genW_Ls T Cg n Lf C₁ Ab Kb Ab KC
        (2 ^ n * κc⁻¹ * Layer.rowG 18 n) hC₁0 hKb hAb0 hKC0
      (by have := hκ.le; positivity) CE Eb CK Pb
      (fun l hl ↦
        (siteRows_of_nodeRows_ring_s_cyl_6_auxv_hAbCK NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle
          hΘ.cg n l hl (hE4 l hl)
        (hκg l hl) Ab hAb0).1)
      hσ0 hLf
      (fun l hl ↦
        (siteRows_of_nodeRows_ring_s_cyl_6_auxv_hAbCK NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle
          hΘ.cg n l hl (hE4 l hl)
        (hκg l hl) Ab hAb0).2.1)
      (fun l hl ↦ hCE l hl)
      (fun l hl ↦
        (siteRows_of_nodeRows_ring_s_cyl_6_auxv_hAbCK NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle
          hΘ.cg n l hl (hE4 l hl)
        (hκg l hl) Ab hAb0).2.2)
      hAf l hl k hlk
    exact h

end SolutionConstruction
end Ring
end EulerBlowup
