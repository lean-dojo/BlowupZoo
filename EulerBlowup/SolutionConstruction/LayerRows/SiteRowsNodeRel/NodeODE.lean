/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.BoxTerms
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates

public import EulerBlowup.SolutionConstruction.LayerRows.BgTimeData
import CAS.CEGA

/-!
# The equation of the relative node position

Helpers for `siteRows_of_nodeRows_ring`. The relative node position `nodeRel m` solves an equation
whose velocity is the steering velocity plus the older layer velocities
(`siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv`), with the older centre velocities split off
(`siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_split`). A bootstrap on each stage bounds its
displacement (`siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelB`,
`siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelPack`). We also prove Hadamard's lemma with smooth
time dependence (`siteRows_of_nodeRows_ring_s_asm_5_aux_hadamard`) and uniform bounds on the
graded node rows.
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

/-- The base layer velocity is smooth on each stage near the centre, with rows for its partials on
the disc of radius `r₀ / 2`. -/
theorem siteRows_of_nodeRows_ring_s_for_2_aux_basePartialRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hxc : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 4)
    (n : ℕ)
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
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL 0 z.1 z.2 c)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ Metric.ball (0 : R2) (8 * (g.r₀ / 16)))) ∧
    ∃ A : ℕ → ℕ → ℝ, (∀ p kk, 0 ≤ A p kk) ∧
      ∀ c c' : Fin 2, ∀ p ≤ n, ∀ kk ≤ n, ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 16))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (fun z ↦ T.pl.uL 0 s z c) x)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (A p (kk + 1)) := by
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
  set U : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  have hc1 : Continuous fun x : R2 ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hU : IsOpen U := isOpen_lt continuous_const hc1
  have hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U := by
    intro x hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ ≤ 9 * ρ := by simpa using hx
    change -(3 * g.r₀ / 4) < x 1
    have := neg_abs_le (x 1); rw [hρdef] at h2; linarith
  have hballN : ∀ t ∈ Ico 0 T.pl.Tstar, Metric.ball (0 : R2) (8 * ρ) ⊆ Layer.halfPlaneN g (T.xc t) ∩
      Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro t ht x hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ < 8 * ρ := by simpa using hx
    have hx1 := neg_abs_le (x 1)
    have hc := hxc t ht
    have hc1' : |T.xc t 1| ≤ ‖T.xc t‖ := abs_apply_le_norm _ 1
    have hxc1 := neg_abs_le (T.xc t 1)
    refine ⟨?_, ?_⟩
    · change 0 < g.rad (T.xc t + x)
      change 0 < g.r₀ + (T.xc t + x) 1
      rw [PiLp.add_apply]; rw [hρdef] at h2; linarith
    · change -(3 * g.r₀ / 4) < x 1
      rw [hρdef] at h2; linarith
  obtain ⟨-, -, hu⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 2))
      (ha0.trans (hab.trans hb2)) hb2T
  have hF : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL 0 z.1 z.2 c)
      (Icc a bb ×ˢ U) := fun c ↦
    (hu c).mono (Set.prod_mono (Icc_subset_Icc ha0.le hb2.le) subset_rfl)
  have hballsub : Metric.ball (0 : R2) (8 * ρ) ⊆ U :=
    (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hballU
  refine ⟨fun c ↦ (hF c).mono (Set.prod_mono subset_rfl hballsub), ?_⟩
  choose Cb hCb0 hCb using hbase
  refine ⟨fun p kk ↦ if hp : p ≤ n then Cb p (hp.trans (Nat.le_succ n)) kk else 0, fun p kk ↦ by
    grind, ?_⟩
  intro c c' p hp kk hkk t ht
  set A : ℕ → ℕ → ℝ := fun p' kk' ↦
      if hp' : p' ≤ n then Cb p' (hp'.trans (Nat.le_succ n)) kk' else 0
  have hA0 : ∀ p' kk', 0 ≤ A p' kk' := fun p' kk' ↦ by grind
  have hrows : ∀ p' ≤ n, ∀ kk' ≤ n + 1, ∀ t' ∈ Icc a bb,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk' (fun x ↦
        iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t') ≤
        ENNReal.ofReal (A p' kk') := by
    intro p' hp' kk' _ t' ht'
    have ht'0 : 0 < t' := ha0.trans_le ht'.1
    have ht'T : t' < T.pl.Tstar := lt_of_le_of_lt ht'.2 hbT
    have htIn' : T.pl.tIn 0 < t' := htIn.trans_le ht'.1
    have hEq : Set.EqOn (fun x ↦ iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t')
        (SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) t')
          (Metric.ball (0 : R2) (8 * ρ)) := by
      intro x hx
      have hxU : x ∈ U := hballsub hx
      have hfsl : ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s x c) (Icc 0 (T.pl.t (k + 2))) :=
        (hu c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hxU⟩)
      have hfAt : ContDiffAt ℝ ∞ (fun s ↦ T.pl.uL 0 s x c) t' :=
        hfsl.contDiffAt (Icc_mem_nhds ht'0 (ht'.2.trans_lt hb2))
      have hev : (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) =ᶠ[nhds t']
          (fun s ↦ T.pl.uL 0 s x c) := by
        filter_upwards [Ioi_mem_nhds htIn'] with τ hτ
        exact ite_eq_left (le_of_lt hτ)
      have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) t' :=
        hfAt.congr_of_eventuallyEq hev
      have hfAtp : ContDiffAt ℝ (p' : ℕ∞) (fun s ↦ T.pl.uL 0 s x c) t' :=
        hfAt.of_le (by exact_mod_cast le_top)
      have hcAtp : ContDiffAt ℝ (p' : ℕ∞) (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0)
          t' := hcutAt.of_le (by exact_mod_cast le_top)
      have h1 : iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t' =
          iteratedDeriv p' (fun s ↦ T.pl.uL 0 s x c) t' := by
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) hfAtp ht']
      have h2 : SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) t' x =
          iteratedDeriv p' (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) t' := by
        change iteratedDerivWithin p' (fun τ ↦
            if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) (Ici 0) t' = _
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcAtp (mem_Ici.2 ht'0.le)]
      change iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t' =
          SolutionConstruction.Designed.dtj p' _ t' x
      rw [h1, h2, hev.symm.iteratedDeriv_eq]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball hEq kk']
    refine (Analysis.cnormOn_mono_set (hballN t' ⟨ht'0.le, ht'T⟩) kk' _).trans ?_
    have h := (hCb p' (hp'.trans (Nat.le_succ n)) kk' t' ⟨ht'0.le, ht'T⟩).2.2 c
    have hA : A p' kk' = Cb p' (hp'.trans (Nat.le_succ n)) kk' := by grind
    rw [hA]; exact h
  exact timeReg_layer_ampRows_ring_s_asm_5_aux_partialRowsK hab U hU ρ hρ hballU
      (fun s x ↦ T.pl.uL 0 s x c) (hF c) n n A hA0 hrows c' p hp kk hkk t ht

/-- Hadamard's lemma with smooth time dependence: after extending `F` smoothly to the whole plane,
`F s x - F s 0 = ∑ x_c H_c s x` on the disc of radius `8ρ`, where `H_c` is the average of `∂_c F`
along the segment from `0` to `x` and `H_c s 0 = ∂_c F s 0`. -/
theorem siteRows_of_nodeRows_ring_s_asm_5_aux_hadamard {a b : ℝ} (hab : a < b) (U : Set R2)
    (hU : IsOpen U) (ρ : ℝ) (hρ : 0 < ρ)
    (hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U)
    (F : ℝ → R2 → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U)) :
    ∃ Ft : ℝ → R2 → ℝ, ∃ H : Fin 2 → ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ft z.1 z.2) (Icc a b ×ˢ univ) ∧
      (∀ s, ∀ x ∈ Metric.ball (0 : R2) (17 * ρ / 2), Ft s x = F s x) ∧
      (∀ c' s x, H c' s x = ∫ θ in (0 : ℝ)..1, ∂[c'] (Ft s) (θ • x)) ∧
      (∀ c', ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c'] (Ft z.1) z.2) (Icc a b ×ˢ univ)) ∧
      (∀ c', ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H c' z.1 z.2) (Icc a b ×ˢ univ)) ∧
      (∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (8 * ρ), F s x - F s 0 =
        ∑ c' : Fin 2, x c' * H c' s x) ∧
      (∀ c', ∀ s ∈ Icc a b, H c' s 0 = ∂[c'] (F s) 0) := by
  obtain ⟨Ft, hFt, hagree, hagree0, -⟩ :=
    timeReg_layer_ampRows_ring_s_asm_2_aux_globalise U hU ρ hρ hballU F hF
  set H : Fin 2 → ℝ → R2 → ℝ := fun c' s x ↦ ∫ θ in (0 : ℝ)..1, ∂[c'] (Ft s) (θ • x)
  obtain ⟨_, hsl⟩ := Kit.fderiv_slice_contDiffOn_open Ft a b hab univ isOpen_univ hFt
  have hG : ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c'] (Ft z.1) z.2) (Icc a b ×ˢ univ) :=
    fun c' ↦
    hsl.clm_apply (contDiffOn_const (c := (EuclideanSpace.single c' (1 : ℝ) : R2)))
  have hH : ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H c' z.1 z.2) (Icc a b ×ˢ univ) := by
    intro c'
    have hmap : ContDiffOn ℝ ∞ (fun z : (ℝ × R2) × ℝ ↦ (z.1.1, z.2 • z.1.2))
        ((Icc a b ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))).contDiffOn
    have hI : ContDiffOn ℝ ∞ (fun z : (ℝ × R2) × ℝ ↦ ∂[c'] (Ft z.1.1) (z.2 • z.1.2))
        ((Icc a b ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
      (hG c').comp hmap (fun z hz ↦ ⟨hz.1.1, mem_univ _⟩)
    have hcore := Kit.parametricPrimitive_core_contDiffOn 0 1 a b zero_le_one
      (fun r x θ ↦ ∂[c'] (Ft r) (θ • x)) hI
    have hone : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((1 : ℝ), z)) (Icc a b ×ˢ univ) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h := hcore.comp hone (fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hz⟩)
    exact h
  refine ⟨Ft, H, hFt, hagree, fun _ _ _ ↦ rfl, hG, hH, ?_, ?_⟩
  · intro s hs x hx
    have hball : Metric.ball (0 : R2) (8 * ρ) ⊆ Metric.ball (0 : R2) (17 * ρ / 2) :=
      Metric.ball_subset_ball (by linarith)
    have hFts : ContDiff ℝ ∞ (Ft s) := by
      have h := hFt.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := (univ : Set R2)))
        (fun x _ ↦ ⟨hs, mem_univ ((fun x : R2 ↦ ((s : ℝ), id x)) x).2⟩)
      exact contDiffOn_univ.mp h
    have hdiff : ∀ y, DifferentiableAt ℝ (Ft s) y :=
      fun y ↦ (hFts.differentiable (by simp)).differentiableAt
    have hcontc : ∀ c : Fin 2, Continuous (fun θ : ℝ ↦ ∂[c] (Ft s) (θ • x)) := by
      intro c
      have h :=
        (hG c).comp ((contDiff_const.prodMk (contDiff_id.smul contDiff_const)).contDiffOn
            (s := (univ : Set ℝ)))
        (fun θ _ ↦ (⟨hs, mem_univ _⟩ : ((fun θ : ℝ ↦ ((s : ℝ), θ • x)) θ) ∈
          Icc a b ×ˢ (univ : Set R2)))
      exact (contDiffOn_univ.mp h).continuous
    have hic : ∀ c : Fin 2, IntervalIntegrable (fun θ : ℝ ↦ x c * ∂[c] (Ft s) (θ • x))
        MeasureTheory.volume 0 1 :=
      fun c ↦ (continuous_const.mul (hcontc c)).intervalIntegrable _ _
    have hφ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ ↦ Ft s (θ • x)) (∑ c : Fin 2,
        x c * ∂[c] (Ft s) (θ • x)) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ ↦ θ • x) x θ := by simpa using (hasDerivAt_id θ).smul_const x
      have h2 := ((hdiff (θ • x)).hasFDerivAt).comp_hasDerivAt θ h1
      have heq : fderiv ℝ (Ft s) (θ • x) x = ∑ c : Fin 2, x c * ∂[c] (Ft s) (θ • x) :=
        fderiv_apply_eq_sum_smul_partialDeriv (Ft s) (θ • x) x
      rw [heq] at h2
      exact h2
    have hcont : Continuous (fun θ : ℝ ↦ ∑ c : Fin 2, x c * ∂[c] (Ft s) (θ • x)) :=
      continuous_finsetSum _ fun c _ ↦ continuous_const.mul (hcontc c)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ))
        (b := 1) (fun θ _ ↦ hφ θ)
      (hcont.intervalIntegrable _ _)
    simp only [one_smul, zero_smul] at hFTC
    have hsumInt : (∫ θ in (0 : ℝ)..1, ∑ c : Fin 2, x c * ∂[c] (Ft s) (θ • x)) =
        ∑ c : Fin 2, x c * H c s x := by cas
    rw [← hagree s x (hball hx), ← hagree s 0 (Metric.mem_ball_self (by linarith)), ← hFTC, hsumInt]
  · intro c' s hs
    change (∫ θ in (0 : ℝ)..1, ∂[c'] (Ft s) (θ • (0 : R2))) = _
    simp only [smul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    have h := hagree0 s hs [c']
    simpa [iteratedPartialDeriv_word] using h

/-- On the interior of `[a, b] ⊆ [0, ∞)` the iterated derivatives within `[a, b]` and within
`[0, ∞)` agree. -/
private theorem siteRows_of_nodeRows_ring_s_unq_1_aux_congrIci {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (ha0 : 0 ≤ a) (f : ℝ → F)
    (l : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) : iteratedDerivWithin l f (Icc a b) x =
      iteratedDerivWithin l f (Ici 0) x := by
  apply iteratedDerivWithin_congr_set
  have h1 : Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  filter_upwards [h1] with z hz
  simp only [eq_iff_iff, mem_Icc, mem_Ici]
  exact ⟨fun _ ↦ le_trans ha0 hz.1.le, fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩

/-- If `y' = E` on `[a, b]` and `E` has weighted bound `B`, then the `m`-th derivative of `y` within
`[tIn, ∞)` is at most `2 B W (m - 1)` on `[a, b)`. -/
private theorem siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelOut {a b Tstar tIn : ℝ} (hab : a < b)
    (htIn : tIn ≤ a) (hbT : b < Tstar) (n : ℕ) (y : ℝ → R2)
    (hyC : ContDiffOn ℝ ∞ y (Ici tIn ∩ Iio Tstar)) (E : Fin 2 → ℝ → ℝ)
    (hy' : ∀ c : Fin 2, ∀ s ∈ Icc a b, HasDerivWithinAt (fun s ↦ y s c) (E c s) (Icc a b) s)
    (W : ℕ → ℝ) (B : ℝ) (hE : ∀ c, Kit.Weight.Bdd B W n (E c) (Icc a b)) :
    ∀ u ∈ Ico a b, ∀ m, 1 ≤ m → m ≤ n + 1 → ‖iteratedDerivWithin m y (Ici tIn) u‖ ≤
      2 * B * W (m - 1) := by
  intro u hu m hm1 hmn
  have huI : u ∈ Icc a b := ⟨hu.1, hu.2.le⟩
  have hU := uniqueDiffOn_Icc hab
  have hyS : ContDiffOn ℝ ∞ y (Icc a b) := hyC.mono fun s hs ↦
      ⟨mem_Ici.2 (by linarith [hs.1]), mem_Iio.2 (by linarith [hs.2])⟩
  have h12 : iteratedDerivWithin m y (Ici tIn) u = iteratedDerivWithin m y (Icc a b) u := by
    by_cases hlt : tIn < u
    · have hnhds : Ici tIn ∩ Iio Tstar ∈ 𝓝 u :=
        Filter.inter_mem (Ici_mem_nhds hlt) (Iio_mem_nhds (by linarith [hu.2]))
      have hyu : ContDiffAt ℝ ∞ y u := hyC.contDiffAt hnhds
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
          (hyu.of_le (by exact_mod_cast le_top)) (by linarith [hu.1] : tIn ≤ u),
        iteratedDerivWithin_eq_iteratedDeriv hU (hyu.of_le (by exact_mod_cast le_top)) huI]
    · have hta : tIn = a := le_antisymm htIn (by linarith [not_lt.mp hlt, hu.1])
      apply iteratedDerivWithin_congr_set
      have h1 : Iio b ∈ 𝓝 u := Iio_mem_nhds hu.2
      filter_upwards [h1] with z hz
      simp only [eq_iff_iff, mem_Ici, mem_Icc, mem_Iio] at hz ⊢
      rw [hta]
      exact ⟨fun h ↦ ⟨h, hz.le⟩, fun h ↦ h.1⟩
  rw [h12]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : m' ≤ n := by omega
  have hcoord : ∀ c : Fin 2, |(iteratedDerivWithin (m' + 1) y (Icc a b) u) c| ≤ B * W m' := by
    intro c
    rw [Layer.timeRows_quad_pres_aux_proj hab _ hyS (m' + 1) _ huI c, iteratedDerivWithin_succ']
    have hcg : ∀ s ∈ Icc a b, derivWithin (fun s ↦ y s c) (Icc a b) s = E c s := fun s hs ↦
      (hy' c s hs).derivWithin (hU s hs)
    rw [iteratedDerivWithin_congr hcg huI]
    exact hE c m' hm' u huI
  have hnorm : ‖iteratedDerivWithin (m' + 1) y (Icc a b) u‖ ≤
      |(iteratedDerivWithin (m' + 1) y (Icc a b) u) 0| +
          |(iteratedDerivWithin (m' + 1) y (Icc a b) u) 1| := by
    have h := EuclideanSpace.norm_eq (iteratedDerivWithin (m' + 1) y (Icc a b) u)
    rw [h, Fin.sum_univ_two]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg ((iteratedDerivWithin (m' + 1) y (Icc a b) u) 0),
        abs_nonneg ((iteratedDerivWithin (m' + 1) y (Icc a b) u) 1)]
  change ‖iteratedDerivWithin (m' + 1) y (Icc a b) u‖ ≤ 2 * B * W (m' + 1 - 1)
  rw [Nat.add_sub_cancel]
  linarith [hcoord 0, hcoord 1]

/-- The ODE of the relative node position `nodeRel m` on stage `k`: its velocity is the steering
velocity plus the older layer velocity differences minus the weighted centre velocities of the
younger layers. -/
private theorem siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hmk : m ≤ k + 1) :
    ∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivWithinAt (T.nodeRel m)
        (T.vStS t' (T.nodeRel m t') +
          (∑ i ∈ Finset.range m, (T.pl.uL i t' (T.nodeRel m t') - T.cwt i t' • T.pl.uL i t' 0))
          - ∑ i ∈ Finset.Ico m (k + 2), T.cwt i t' • T.pl.uL i t' 0)
        (Icc (T.pl.tIn m) (T.pl.t (k + 1))) t' := by
  intro t' ht'
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hD, hrun⟩ := hT.run k hk
  have hNK := hrun.nodeKin
  have htInm : T.pl.tIn m ≤ T.pl.t k := hSF.t_strictMono.monotone (show m - 1 ≤ k by omega)
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  have htera : t' ∈ Icc (T.pl.tIn m) (T.pl.t (k + 1)) := ⟨htInm.trans ht'.1, ht'.2⟩
  have ht0' : 0 ≤ t' := ht0.trans ht'.1
  have hnode : HasDerivWithinAt (T.node m) (T.Vlt m t' (T.nodeRel m t'))
      (Icc (T.pl.tIn m) (T.pl.t (k + 1))) t' :=
    hNK.nodes m (by omega) t' htera ht0'
  have hins : ∀ i ∈ Finset.range (k + 2), T.pl.tIn i ≤ t' := fun i hi ↦
    (hSF.t_strictMono.monotone (show i - 1 ≤
      k by have := Finset.mem_range.mp hi; omega)).trans ht'.1
  have hsite0 := hNK.centre t' ⟨ht0', ht'.2⟩
  have hsite : HasDerivWithinAt T.xc (∑ i ∈ Finset.range (k + 2), T.cwt i t' • T.pl.uL i t' 0)
      (Icc (T.pl.tIn m) (T.pl.t (k + 1))) t' := by
    have heq : (∑ i ∈ Finset.range (k + 2), if T.pl.tIn i ≤
        t' then T.cwt i t' • T.pl.uL i t' 0 else 0) =
        ∑ i ∈ Finset.range (k + 2), T.cwt i t' • T.pl.uL i t' 0 :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left (hins i hi)
    rw [← heq]
    exact hsite0.mono (Icc_subset_Icc
        (hSF.t_zero ▸ hSF.t_strictMono.monotone (Nat.zero_le _)) le_rfl)
  have h := hnode.sub hsite
  have hfun : (T.node m - T.xc) = T.nodeRel m := by funext s; rfl
  rw [hfun] at h
  refine h.congr_deriv ?_
  have hsplit : ∑ i ∈ Finset.range (k + 2), T.cwt i t' • T.pl.uL i t' 0 =
      ∑ i ∈ Finset.range m, T.cwt i t' • T.pl.uL i t' 0 + ∑ i ∈ Finset.Ico m (k + 2),
        T.cwt i t' • T.pl.uL i t' 0 := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m)
        (by omega : m ≤ k + 2), Finset.range_eq_Ico]
  unfold Tower.TowerData.Vlt
  rw [hsplit, Finset.sum_sub_distrib]
  abel

/-- Bootstrap of the relative node position on one stage: from the ODE, a weighted bound on the
forcing `Vf` and a bound `A_j δ` on the velocity differences, the derivatives of `nodeRel l` are at
most `2 (A_n B_n B_n + Vb) W (m - 1)` for the bootstrap sequence `Bseq`. -/
private theorem siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelB {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (n k l : ℕ) {a b : ℝ} (hab : a < b) (hb : b = T.pl.t (k + 1))
    (hbT : b < T.pl.Tstar) (htIn : T.pl.tIn l ≤ a)
    (W : ℕ → ℝ) {Kw : ℝ} (hW : Kit.Weight.SubMult Kw W) (hW0 : 1 ≤ W 0)
    (ϖ : ℝ) (hϖ : 0 < ϖ) (hshift : ∀ m, ϖ * W m ≤ W (m + 1))
    (hyC : ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar))
    (Vf : ℝ → R2) (hVfC : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Vf s c) (Icc a b))
    (hN1 : ∀ t' ∈ Icc a b, HasDerivWithinAt (T.nodeRel l)
        (T.vStS t' (T.nodeRel l t') +
          (∑ i ∈ Finset.range l, (T.pl.uL i t' (T.nodeRel l t') - T.pl.uL i t' 0))
          - Vf t') (Icc (T.pl.tIn l) (T.pl.t (k + 1))) t')
    (hvSt0 : ∀ s ∈ Icc a b, T.vSt s (T.xc s) = 0)
    (δ0 : ℝ) (hδ0 : 0 < δ0) (hdist : ∀ s ∈ Icc a b, ‖T.nodeRel l s‖ ≤ δ0)
    (Vb : ℝ)
    (hV : ∀ c : Fin 2, Kit.Weight.Bdd Vb W n (fun s ↦ Vf s c) (Icc a b))
    (A : ℕ → ℝ → ℝ)
    (hD : ∀ j ≤ n, ∀ δ : ℝ, 0 < δ →
      (∀ c : Fin 2, Kit.Weight.Bdd δ W j (fun s ↦ T.nodeRel l s c) (Icc a b)) →
      ∀ c : Fin 2, Kit.Weight.Bdd (A j δ * δ) W j
        (fun s ↦ (T.vSt s (T.xc s + T.nodeRel l s) - T.vSt s (T.xc s)) c +
          ∑ i ∈ Finset.range l, (T.pl.uL i s (T.nodeRel l s) - T.pl.uL i s 0) c) (Icc a b))
    (Bseq : ℕ → ℝ) (hB0 : δ0 ≤ Bseq 0)
    (hBstep : ∀ j ≤ n, (A j (Bseq j) * Bseq j + Vb) / ϖ ≤ Bseq (j + 1) ∧ δ0 ≤ Bseq (j + 1)) :
    ∀ u ∈ Ico a b, ∀ m, 1 ≤ m → m ≤ n + 1 →
      ‖iteratedDerivWithin m (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
        2 * (A n (Bseq n) * Bseq n + Vb) * W (m - 1) := by
  have hU := uniqueDiffOn_Icc hab
  set y : ℝ → R2 := T.nodeRel l with hy
  set D : Fin 2 → ℝ → ℝ := fun c s ↦ (T.vSt s (T.xc s + y s) - T.vSt s (T.xc s)) c +
    ∑ i ∈ Finset.range l, (T.pl.uL i s (y s) - T.pl.uL i s 0) c with hDdef
  set V : Fin 2 → ℝ → ℝ := fun c s ↦ Vf s c with hVdef
  have hy' : ∀ c : Fin 2, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ y s c) (D c s - V c s) (Icc a b) s := by
    intro c s hs
    have h := (hN1 s hs).mono (show Icc a b ⊆ Icc (T.pl.tIn l) (T.pl.t (k + 1)) from
      fun z hz ↦ ⟨htIn.trans hz.1, hb ▸ hz.2⟩)
    have hc := ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivWithinAt s h
    have hval : (EuclideanSpace.proj c : R2 →L[ℝ] ℝ)
        (T.vStS s (T.nodeRel l s) +
          (∑ i ∈ Finset.range l, (T.pl.uL i s (T.nodeRel l s) - T.pl.uL i s 0))
          - Vf s) = D c s - V c s := by
      rw [hDdef, hVdef]
      change (T.vStS s (T.nodeRel l s) +
          (∑ i ∈ Finset.range l, (T.pl.uL i s (T.nodeRel l s) - T.pl.uL i s 0))
          - Vf s) c = _
      have hs1 : ∀ (F : ℕ → R2) (I : Finset ℕ), (∑ i ∈ I, F i) c = ∑ i ∈ I, F i c := fun F I ↦ by
        norm_num
      simp only [PiLp.sub_apply, PiLp.add_apply, hs1, Tower.TowerData.vStS,
          hvSt0 s hs, sub_zero, hy]
    rw [hval] at hc
    exact hc
  have hVC : ∀ c, ContDiffOn ℝ ∞ (V c) (Icc a b) := fun c ↦ by rw [hVdef]; exact hVfC c
  have hyS : ContDiffOn ℝ ∞ y (Icc a b) := hyC.mono fun s hs ↦
      ⟨mem_Ici.2 (htIn.trans hs.1), mem_Iio.2 (by linarith [hs.2])⟩
  have hDC : ∀ c, ContDiffOn ℝ ∞ (D c) (Icc a b) := by
    intro c
    have hyc : ContDiffOn ℝ ∞ (fun s ↦ y s c) (Icc a b) :=
      (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hyS
    have hd : ContDiffOn ℝ ∞ (fun s ↦ derivWithin (fun s ↦ y s c) (Icc a b) s) (Icc a b) :=
      hyc.derivWithin hU (by exact_mod_cast le_top)
    refine ((hd.add (hVC c)).congr fun s hs ↦ ?_)
    change D c s = derivWithin (fun s ↦ y s c) (Icc a b) s + V c s
    rw [(hy' c s hs).derivWithin (hU s hs)]; ring
  have hy0 : ∀ c : Fin 2, ∀ s ∈ Icc a b, |y s c| ≤ δ0 := fun c s hs ↦ by
    have h := PiLp.norm_apply_le (y s) c
    rw [Real.norm_eq_abs] at h
    exact h.trans (hdist s hs)
  obtain ⟨-, hE⟩ := siteRows_of_nodeRows_ring_s_pot_12_aux_recursionT hW hW0 ϖ hϖ hshift hab n y D V
      hy' δ0 hδ0 hy0 hDC hVC
    Vb hV A hD Bseq hB0 hBstep
  exact siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelOut hab htIn hbT n y hyC
      (fun c s ↦ D c s - V c s) hy' _ _ hE

/-- The one-stage bootstrap `siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelB` packaged over all
stages and layers: the displacement is at most `C N^(-2+2β) P` and its derivatives at most
`C E W (a - 1)`. -/
theorem siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelPack {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (n d : ℕ)
    (aL : ℕ → ℕ → ℝ) (ha : ∀ k l, 1 ≤ k → l ≤ k + d → T.pl.t k ≤ aL k l ∧ aL k l < T.pl.t (k + 1))
    (hTstar : ∀ k, 1 ≤ k → T.pl.t (k + 1) < T.pl.Tstar)
    (htIn : ∀ k l, 1 ≤ k → l ≤ k + d → T.pl.tIn l ≤ aL k l)
    (W : ℕ → ℕ → ℕ → ℝ) (Kw : ℝ) (hW : ∀ k l, 1 ≤ k → l ≤ k + d → Kit.Weight.SubMult Kw (W l k))
    (hW0 : ∀ k l, 1 ≤ k → l ≤ k + d → 1 ≤ W l k 0)
    (ϖ : ℕ → ℝ) (hϖ : ∀ l, 0 < ϖ l)
    (hshift : ∀ k l, 1 ≤ k → l ≤ k + d → ∀ m, ϖ l * W l k m ≤ W l k (m + 1))
    (hyC : ∀ l, ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar))
    (Vf : ℕ → ℕ → ℝ → R2) (hVfC : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Vf k l s c) (Icc (aL k l) (T.pl.t (k + 1))))
    (hN1 : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d → ∀ t' ∈ Icc (aL k l) (T.pl.t (k + 1)),
      HasDerivWithinAt (T.nodeRel l)
        (T.vStS t' (T.nodeRel l t') +
          (∑ i ∈ Finset.range l, (T.pl.uL i t' (T.nodeRel l t') - T.pl.uL i t' 0))
          - Vf k l t') (Icc (T.pl.tIn l) (T.pl.t (k + 1))) t')
    (hvSt0 : ∀ k, 1 ≤ k → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.vSt s (T.xc s) = 0)
    (C0 : ℝ) (hC0 : 0 < C0) (hdist : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d →
      ∀ s ∈ Icc (aL k l) (T.pl.t (k + 1)),
      ‖T.nodeRel l s‖ ≤ C0 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)))
    (hδpos : ∀ l, 0 < C0 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
      T.gaugeL Cg (max l 1)))
    (Vb : ℕ → ℕ → ℝ)
    (hV : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d → ∀ c : Fin 2, Kit.Weight.Bdd (Vb l k) (W l k) n
      (fun s ↦ Vf k l s c) (Icc (aL k l) (T.pl.t (k + 1))))
    (A : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hD : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d → ∀ j ≤ n, ∀ δ : ℝ, 0 < δ →
      (∀ c : Fin 2, Kit.Weight.Bdd δ (W l k) j (fun s ↦ T.nodeRel l s c)
        (Icc (aL k l) (T.pl.t (k + 1)))) →
      ∀ c : Fin 2, Kit.Weight.Bdd (A l k j δ * δ) (W l k) j
        (fun s ↦ (T.vSt s (T.xc s + T.nodeRel l s) - T.vSt s (T.xc s)) c +
          ∑ i ∈ Finset.range l, (T.pl.uL i s (T.nodeRel l s) - T.pl.uL i s 0) c) (Icc (aL k l)
            (T.pl.t (k + 1))))
    (Bseq : ℕ → ℕ → ℕ → ℝ)
    (hB0 : ∀ l k, C0 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
      T.gaugeL Cg (max l 1)) ≤ Bseq l k 0)
    (hBstep : ∀ l k, ∀ j ≤ n, (A l k j (Bseq l k j) * Bseq l k j + Vb l k) / ϖ l ≤
      Bseq l k (j + 1) ∧
      C0 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) ≤
        Bseq l k (j + 1))
    (E : ℕ → ℕ → ℝ) (C : ℝ) (hCC0 : C0 ≤ C)
    (hfin : ∀ l k, 2 * (A l k n (Bseq l k n) * Bseq l k n + Vb l k) ≤ C * E l k) :
    ∀ k, 1 ≤ k → ∀ l, l ≤ k + d → ∀ u ∈ Ico (aL k l) (T.pl.t (k + 1)), u < T.pl.Tstar →
    T.pl.tIn l ≤ u →
      ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) ∧
      ∀ a, 1 ≤ a → a ≤ n + 1 →
        ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
          C * E l k * W l k (a - 1) := by
  intro k hk l hl u hu _ _
  obtain ⟨hak, hab⟩ := ha k l hk hl
  have huI : u ∈ Icc (aL k l) (T.pl.t (k + 1)) := ⟨hu.1, hu.2.le⟩
  have hsc0 : 0 ≤ T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1) := by
    have h := hδpos l
    by_contra hneg
    push Not at hneg
    have : C0 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC0.le hneg.le
    linarith
  refine ⟨(hdist k hk l hl u huI).trans (mul_le_mul_of_nonneg_right hCC0 hsc0), ?_⟩
  intro a ha1 han
  have hmain := siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelB T n k l hab rfl (hTstar k hk)
      (htIn k l hk hl) (W l k) (hW k l hk hl) (hW0 k l hk hl) (ϖ l) (hϖ l)
    (hshift k l hk hl) (hyC l) (Vf k l) (hVfC k hk l hl) (hN1 k hk l hl)
    (fun s hs ↦ hvSt0 k hk s ⟨hak.trans hs.1, hs.2⟩)
    _ (hδpos l) (hdist k hk l hl) (Vb l k) (hV k hk l hl) (A l k) (hD k hk l hl) (Bseq l k)
        (hB0 l k) (hBstep l k)
    u hu a ha1 han
  refine hmain.trans ?_
  have hU0 : 0 ≤ W l k (a - 1) := by
    have hsub := hW k l hk hl
    exact (hsub.pos (a - 1)).le
  exact mul_le_mul_of_nonneg_right (hfin l k) hU0

/-- The forcing constant `CfN` that absorbs the centre term into the `N^(-2+17β/8)` node
velocity. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_CfN (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ CfN : ℝ, 0 ≤ CfN ∧ ∀ l : ℕ, ∀ Vbl : ℝ,
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) →
      T.pl.varpiS l *
        (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1))) + Vbl ≤
        CfN * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
          T.gaugeL Cg (max l 1)) := by
  exact varpiS_mul_seed_add_le_mul_sigmaFlat_rpow NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle Cv hCv
    (fun β ↦ -2 + 17 / 8 * β) fun β hβ _ ↦ by linarith

/-- The forcing constant `CfN` that absorbs the centre term into the `N^(-7/4)` node velocity. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_CfN74 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ CfN : ℝ, 0 ≤ CfN ∧ ∀ l : ℕ, ∀ Vbl : ℝ,
      Vbl ≤ Cv * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
        T.gaugeL Cg (max l 1)) →
      T.pl.varpiS l *
        (2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1))) + Vbl ≤
        CfN * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
          T.gaugeL Cg (max l 1)) := by
  exact varpiS_mul_seed_add_le_mul_sigmaFlat_rpow NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle Cv hCv
    (fun _ ↦ -(7 / 4 : ℝ)) fun β _ hβle ↦ by linarith

/-- The node ODE of `siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv` with the older centre
velocities split into `u_i(nodeRel) - u_i(0)` and `(1 - cwt i) u_i(0)`. -/
private theorem siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_split (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hmk : m ≤ k + 1) :
    ∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivWithinAt (T.nodeRel m)
        (T.vStS t' (T.nodeRel m t') +
          (∑ i ∈ Finset.range m, (T.pl.uL i t' (T.nodeRel m t') - T.pl.uL i t' 0))
          + (∑ i ∈ Finset.range m, (1 - T.cwt i t') • T.pl.uL i t' 0)
          - ∑ i ∈ Finset.Ico m (k + 2), T.cwt i t' • T.pl.uL i t' 0)
        (Icc (T.pl.tIn m) (T.pl.t (k + 1))) t' := by
  intro t' ht'
  refine (siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv NStar Cr Cg T
      hT k hk m hmk t' ht').congr_deriv ?_
  have hterm : ∀ i ∈ Finset.range m, T.pl.uL i t' (T.nodeRel m t') - T.cwt i t' • T.pl.uL i t' 0 =
      (T.pl.uL i t' (T.nodeRel m t') - T.pl.uL i t' 0) + (1 - T.cwt i t') • T.pl.uL i t' 0 := by
    intro i _; rw [sub_smul, one_smul]; abel
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  abel

/-- The node ODE when the older weights `cwt m` equal `1` on the stage: only the layers from `m` to
`k` and the weighted layer `k + 1` contribute centre velocities. -/
private theorem siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_old (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hcwt1 : ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.cwt m u = 1)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hmk : m ≤ k + 1) :
    ∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivWithinAt (T.nodeRel m)
        (T.vStS t' (T.nodeRel m t') +
          (∑ i ∈ Finset.range m, (T.pl.uL i t' (T.nodeRel m t') - T.pl.uL i t' 0))
          - (∑ i ∈ Finset.Ico m (k + 1), T.pl.uL i t' 0) - T.cwt (k + 1) t' • T.pl.uL (k + 1) t' 0)
        (Icc (T.pl.tIn m) (T.pl.t (k + 1))) t' := by
  intro t' ht'
  have hw : ∀ i, i ≤ k → T.cwt i t' = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; simp [Tower.TowerData.cwt]
    · exact hcwt1 k hk i hpos hi t' ht'
  refine (siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_split NStar Cr Cg T
      hT k hk m hmk t' ht').congr_deriv ?_
  have hdef : ∑ i ∈ Finset.range m, (1 - T.cwt i t') • T.pl.uL i t' 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [hw i him, sub_self, zero_smul]
  have hyoung : ∑ i ∈ Finset.Ico m (k + 2), T.cwt i t' • T.pl.uL i t' 0 =
      ∑ i ∈ Finset.Ico m (k + 1), T.pl.uL i t' 0 + T.cwt (k + 1) t' • T.pl.uL (k + 1) t' 0 := by
    rw [Finset.sum_Ico_succ_top (by omega : m ≤ k + 1)]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hw i (by have := (Finset.mem_Ico.mp hi).2; omega), one_smul]
  rw [hdef, hyoung, add_zero]
  abel

/-- The same node ODE for the ring PDE interface, where the weights `cwt` are `1` on the older
layers. -/
theorem siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_old' (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hmk : m ≤ k + 1) :
    ∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivWithinAt (T.nodeRel m)
        (T.vStS t' (T.nodeRel m t') +
          (∑ i ∈ Finset.range m, (T.pl.uL i t' (T.nodeRel m t') - T.pl.uL i t' 0))
          - (∑ i ∈ Finset.Ico m (k + 1), T.pl.uL i t' 0) - T.cwt (k + 1) t' • T.pl.uL (k + 1) t' 0)
        (Icc (T.pl.tIn m) (T.pl.t (k + 1))) t' := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  refine siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_old NStar Cr Cg T hT ?_ k hk m hmk
  intro k' _ m' hm1 hm'k u hu
  have htm : T.pl.t m' ≤ u := (hSF.t_strictMono.monotone hm'k).trans hu.1
  have huT : u < T.pl.Tstar := hu.2.trans_lt (hSF.t_lt (k' + 1))
  exact cwt_old_eq_one_ring NStar Cr Cg K hK χ₀ hχ η T hT m' hm1 u htm huT

/-- The logarithmic factors `∑_j CfR_{ij} (log N_i)^CfR_{ij}` of the older layers are at most a
constant times `N_l^(1/5)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_6_auxv_FsumBound (Cr : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (n : ℕ) (Jc : ℝ)
    (hCf : ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l → ∀ j ≤ 3 * n + 4,
      CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j ≤
        Jc * T.pl.N l ^ (1 / 5 : ℝ)) :
    ∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l →
      ∑ j ∈ Finset.range (3 * n + 5), CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^
        CfR Cr K hK χ₀ hχ T i j ≤
        (((3 * n + 5 : ℕ) : ℝ) * Jc) * T.pl.N l ^ (1 / 5 : ℝ) := by
  intro l hl i hi hil
  calc ∑ j ∈ Finset.range (3 * n + 5), CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^
        CfR Cr K hK χ₀ hχ T i j
      ≤ ∑ _ ∈ Finset.range (3 * n + 5), Jc * T.pl.N l ^ (1 / 5 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hCf l hl i hi hil j (by have := Finset.mem_range.mp hj; omega)
    _ = (((3 * n + 5 : ℕ) : ℝ) * Jc) * T.pl.N l ^ (1 / 5 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 1000000 in
-- 399741 heartbeats: 7 `nlinarith`, 14 `positivity`; 193-line proof, 16-line statement
/-- The graded node rows, before and after the crossing time, are bounded uniformly in the layer. -/
private theorem siteRows_of_nodeRows_ring_s_tr_5_aux_gradedRows_leV2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kn : ℝ) (hKn : 0 ≤ Kn) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m, 1 ≤ m → n ≤ Tower.m0β (T.pl.P m).β → ∀ j', j' ≤ n + 1 →
      Kn * (envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) *
        (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1) ≤ M ∧
      Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) *
        (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (3 / 4 * (T.pl.P m).β))) ^ (j' - 1) ≤ M := by
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  set A : ℝ := U + Real.sqrt κc * Cs with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  set Rk : ℝ := max 1 (Kn * A)
  have hRk1 : 1 ≤ Rk := le_max_left _ _
  refine ⟨Kn * (2 * A) * Rk ^ n, by positivity, fun m hm hguard j' hj' ↦ ?_⟩
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  obtain ⟨-, -, hg1, hG0⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  set G : ℝ := T.gaugeL Cg m with hGdef
  have hβ := (T.pl.P m).β_pos
  have hβle := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < N := by linarith
  have hGN : G ≤ N ^ (β / 4) := by rw [hGdef]; unfold TowerData.gaugeL; exact hP
  have henv : envU Cg T n m ≤ U * N ^ (β / 8) := by
    have := hU m hm 1 (by omega); rwa [pow_one] at this
  have hE4 := Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg n (T.pl.P m).β
  have henv0 : 0 ≤ envU Cg T n m :=
    le_trans zero_le_one (Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg n m hm hE4).1
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by
    have hs := hsize m hm
    have hXp : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
    have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hXp.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hN0, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := by nlinarith
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hXp.le
      _ = Real.sqrt κc * Cs * N ^ (3 / 2 * β) := by ring
  have h8 : N ^ (β / 8) ≤ N ^ (3 / 2 * β) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hX32 : 0 ≤ N ^ (3 / 2 * β) := Real.rpow_nonneg hN0.le _
  have hRnd : envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ A * N ^ (3 / 2 * β) := by
    have h1 : envU Cg T n m ≤ U * N ^ (3 / 2 * β) :=
      henv.trans (mul_le_mul_of_nonneg_left h8 (by linarith))
    have h2 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ 1 * (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) :=
      mul_le_mul hψle1 hσle hσ0 zero_le_one
    rw [hAdef]; nlinarith
  have hRnd0 : 0 ≤ envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := by positivity
  have hpowR : (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1) ≤
      Rk ^ n * N ^ (3 / 2 * β * n) := by
    have h1 : Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ≤
        Rk * N ^ (3 / 2 * β) := by
      calc Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ≤
            Kn * (A * N ^ (3 / 2 * β)) := mul_le_mul_of_nonneg_left hRnd hKn
        _ = (Kn * A) * N ^ (3 / 2 * β) := by ring
        _ ≤ Rk * N ^ (3 / 2 * β) := mul_le_mul_of_nonneg_right (le_max_right _ _) hX32
    have h2 : (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1) ≤
        (Rk * N ^ (3 / 2 * β)) ^ (j' - 1) :=
      pow_le_pow_left₀ (mul_nonneg hKn hRnd0) h1 _
    have h3 : (Rk * N ^ (3 / 2 * β)) ^ (j' - 1) ≤ (Rk * N ^ (3 / 2 * β)) ^ n :=
      pow_le_pow_right₀
        (by nlinarith [Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 3 / 2 * β by positivity)])
        (by omega)
    have h4 : (Rk * N ^ (3 / 2 * β)) ^ n = Rk ^ n * N ^ (3 / 2 * β * n) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 2 * β)) n, ← Real.rpow_mul hN0.le]
    exact h2.trans (h3.trans h4.le)
  have hpowR0 : 0 ≤ (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1) :=
    pow_nonneg (mul_nonneg hKn hRnd0) _
  have hX58 : 0 ≤ N ^ (3 / 4 * β) := Real.rpow_nonneg hN0.le _
  have hRG0 : 0 ≤ (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β) :=
    mul_nonneg hRnd0 hX58
  have hpowRG : (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β))) ^
      (j' - 1) ≤ Rk ^ n * N ^ (9 / 4 * β * n) := by
    have h1 : Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β)) ≤
        Rk * N ^ (9 / 4 * β) := by
      have e : N ^ (3 / 2 * β) * N ^ (3 / 4 * β) = N ^ (9 / 4 * β) := by
        rw [← Real.rpow_add hN0]; ring_nf
      calc Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β)) ≤
            Kn * ((A * N ^ (3 / 2 * β)) * N ^ (3 / 4 * β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRnd hX58) hKn
        _ = (Kn * A) * (N ^ (3 / 2 * β) * N ^ (3 / 4 * β)) := by ring
        _ ≤ Rk * (N ^ (3 / 2 * β) * N ^ (3 / 4 * β)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = Rk * N ^ (9 / 4 * β) := by rw [e]
    have h2 := pow_le_pow_left₀ (mul_nonneg hKn hRG0) h1 (j' - 1)
    have h3 : (Rk * N ^ (9 / 4 * β)) ^ (j' - 1) ≤ (Rk * N ^ (9 / 4 * β)) ^ n :=
      pow_le_pow_right₀
        (by nlinarith [Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 9 / 4 * β by positivity)])
        (by omega)
    have h4 : (Rk * N ^ (9 / 4 * β)) ^ n = Rk ^ n * N ^ (9 / 4 * β * n) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (9 / 4 * β)) n, ← Real.rpow_mul hN0.le]
    exact h2.trans (h3.trans h4.le)
  have hpowRG0 :
      0 ≤ (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β))) ^
      (j' - 1) := pow_nonneg (mul_nonneg hKn hRG0) _
  have hm0 := timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul β hβ
  have hnb : (n : ℝ) * β ≤ 1 / 8 := by
    have h1 : (n : ℝ) ≤ (Tower.m0β β : ℝ) := by exact_mod_cast hguard
    nlinarith
  have hkill : N ^ (-2 + 9 / 2 * β) * N ^ (3 / 2 * β * n) ≤ 1 := by
    have hlin : -2 + 9 / 2 * β + 3 / 2 * β * (n : ℝ) ≤ 0 := by linarith
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hlin
  have hSndP : envU Cg T n m * N ^ (-2 + 2 * β) * G + T.pl.sigmaFlat m * N ^ (-2 + 7 / 4 * β) * G ≤
      A * N ^ (-2 + 9 / 2 * β) := by
    have hG' : G ≤ N ^ (β / 4) := hGN
    have h1 : envU Cg T n m * N ^ (-2 + 2 * β) * G ≤
        U * (N ^ (3 / 2 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4)) := by
      calc envU Cg T n m * N ^ (-2 + 2 * β) * G ≤
            (U * N ^ (3 / 2 * β)) * N ^ (-2 + 2 * β) * N ^ (β / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (henv.trans (mul_le_mul_of_nonneg_left h8 (by linarith))) (Real.rpow_nonneg hN0.le _))
              hG' hG0 (by positivity)
        _ = _ := by ring
    have h2 : T.pl.sigmaFlat m * N ^ (-2 + 7 / 4 * β) * G ≤
        (Real.sqrt κc * Cs) * (N ^ (3 / 2 * β) * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4)) := by
      calc T.pl.sigmaFlat m * N ^ (-2 + 7 / 4 * β) * G ≤ (Real.sqrt κc * Cs * N ^ (3 / 2 * β)) * N ^
            (-2 + 7 / 4 * β) * N ^ (β / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hσle (Real.rpow_nonneg hN0.le _)) hG' hG0
              (by positivity)
        _ = _ := by ring
    have e1 : N ^ (3 / 2 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4) ≤ N ^ (-2 + 9 / 2 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le
          hN1 (by linarith)
    have e2 : N ^ (3 / 2 * β) * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4) ≤ N ^ (-2 + 9 / 2 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le
          hN1 (by linarith)
    have hU0 : 0 ≤ U := by linarith
    have hC0 : 0 ≤ Real.sqrt κc * Cs := by positivity
    calc _ ≤ U * (N ^ (3 / 2 * β) * N ^ (-2 + 2 * β) * N ^ (β / 4)) + (Real.sqrt κc * Cs) *
          (N ^ (3 / 2 * β) * N ^ (-2 + 7 / 4 * β) * N ^ (β / 4)) := add_le_add h1 h2
      _ ≤ U * N ^ (-2 + 9 / 2 * β) + (Real.sqrt κc * Cs) * N ^ (-2 + 9 / 2 * β) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hU0) (mul_le_mul_of_nonneg_left e2 hC0)
      _ = A * N ^ (-2 + 9 / 2 * β) := by rw [hAdef]; ring
  have hSndG : (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (-2 + 11 / 4 * β) * G ^
      2 ≤ A * N ^ (-2 + 19 / 4 * β) := by
    have hG2 : G ^ 2 ≤ N ^ (β / 4) * N ^ (β / 4) := by
      rw [sq]; exact mul_le_mul hGN hGN hG0 (Real.rpow_nonneg hN0.le _)
    have e3 : N ^ (3 / 2 * β) * N ^ (-2 + 11 / 4 * β) * (N ^ (β / 4) * N ^ (β / 4)) =
        N ^ (-2 + 19 / 4 * β) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
    calc (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (-2 + 11 / 4 * β) * G ^ 2
        ≤ (A * N ^ (3 / 2 * β)) * N ^ (-2 + 11 / 4 * β) * (N ^ (β / 4) * N ^ (β / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hRnd (Real.rpow_nonneg hN0.le _)) hG2
            (pow_nonneg hG0 2) (by positivity)
      _ = A * N ^ (-2 + 19 / 4 * β) := by rw [← e3]; ring
  have hkillG : N ^ (-2 + 19 / 4 * β) * N ^ (9 / 4 * β * n) ≤ 1 := by
    have hlin : -2 + 19 / 4 * β + 9 / 4 * β * (n : ℝ) ≤ 0 := by linarith
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hlin
  have hfinG : ∀ S : ℝ, 0 ≤ S → S ≤ A * N ^ (-2 + 19 / 4 * β) →
      Kn * S * (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β))) ^
        (j' - 1) ≤ Kn * (2 * A) * Rk ^ n := by
    intro S _ hS
    calc Kn * S *
          (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β))) ^
          (j' - 1)
        ≤ Kn * (A * N ^ (-2 + 19 / 4 * β)) * (Rk ^ n * N ^ (9 / 4 * β * n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS hKn) hpowRG hpowRG0 (by positivity)
      _ = Kn * A * Rk ^ n * (N ^ (-2 + 19 / 4 * β) * N ^ (9 / 4 * β * n)) := by ring
      _ ≤ Kn * A * Rk ^ n * 1 := mul_le_mul_of_nonneg_left hkillG (by positivity)
      _ ≤ Kn * (2 * A) * Rk ^ n := by
        nlinarith [pow_nonneg (le_trans zero_le_one hRk1) n, mul_nonneg hKn hA0]
  have hfin : ∀ S : ℝ, 0 ≤ S → S ≤ A * N ^ (-2 + 9 / 2 * β) →
      Kn * S * (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1) ≤
        Kn * (2 * A) * Rk ^ n := by
    intro S _ hS
    calc Kn * S * (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1)
        ≤ Kn * (A * N ^ (-2 + 9 / 2 * β)) * (Rk ^ n * N ^ (3 / 2 * β * n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS hKn) hpowR hpowR0 (by positivity)
      _ = Kn * A * Rk ^ n * (N ^ (-2 + 9 / 2 * β) * N ^ (3 / 2 * β * n)) := by ring
      _ ≤ Kn * A * Rk ^ n * 1 := mul_le_mul_of_nonneg_left hkill (by positivity)
      _ ≤ Kn * (2 * A) * Rk ^ n := by
        nlinarith [pow_nonneg (le_trans zero_le_one hRk1) n, mul_nonneg hKn hA0]
  have hS1 : 0 ≤ envU Cg T n m * N ^ (-2 + 2 * β) * G + T.pl.sigmaFlat m * N ^
      (-2 + 7 / 4 * β) * G :=
    add_nonneg (mul_nonneg (mul_nonneg henv0 (Real.rpow_nonneg hN0.le _)) hG0)
      (mul_nonneg (mul_nonneg hσ0 (Real.rpow_nonneg hN0.le _)) hG0)
  have hS2 : 0 ≤ (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^
      (-2 + 11 / 4 * β) * G ^ 2 :=
    mul_nonneg (mul_nonneg hRnd0 (Real.rpow_nonneg hN0.le _)) (pow_nonneg hG0 2)
  exact ⟨hfin _ hS1 hSndP, hfinG _ hS2 hSndG⟩

/-- The derivatives of `nodeRel m` up to order `n` are bounded uniformly in `m` and in time. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelRows_uniformV2u (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * (envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
            T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) *
          (Kn * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) *
          (Kn * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
            (3 / 4 * (T.pl.P m).β))) ^ (j' - 1)))
    (hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) :
    ∃ Nn : ℝ, 0 ≤ Nn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ Nn := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  obtain ⟨M, hM0, hM⟩ := siteRows_of_nodeRows_ring_s_tr_5_aux_gradedRows_leV2u NStar Cr Cg K hK χ₀
      hχ η T hT hNreg hCrle hCg n Kn (le_trans zero_le_one hKn)
  have hcr : ∀ m j', ∃ C : ℝ, 1 ≤ m → 1 ≤ j' → j' ≤ n → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C := by
    intro m j'
    by_cases h : 1 ≤ m ∧ 1 ≤ j' ∧ j' ≤ n
    · obtain ⟨C, hC⟩ := hnodeRelCrude m h.1 j' h.2.1 h.2.2; exact ⟨C, fun _ _ _ ↦ hC⟩
    · exact ⟨0, fun hm hj1 hj ↦ absurd ⟨hm, hj1, hj⟩ h⟩
  choose Ccr hCcr using hcr
  set Hd : ℝ := ∑ m ∈ Finset.range l₀, ∑ j' ∈ Finset.range (n + 1), |Ccr m j'| with hHd
  have hHd0 : 0 ≤ Hd := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M + Hd, add_nonneg hM0 hHd0, fun m hm j' hj1 hjn t ht htin ↦ ?_⟩
  rcases Nat.lt_or_ge m l₀ with hlt | hge
  · have h1 := hCcr m j' hm hj1 hjn t ht htin
    have h2 : |Ccr m j'| ≤ Hd := by
      rw [hHd]
      have hin : |Ccr m j'| ≤ ∑ j'' ∈ Finset.range (n + 1), |Ccr m j''| :=
        Finset.single_le_sum (f := fun j'' ↦ |Ccr m j''|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      exact hin.trans (Finset.single_le_sum (f := fun m' ↦
          ∑ j'' ∈ Finset.range (n + 1), |Ccr m' j''|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt))
    linarith [le_abs_self (Ccr m j')]
  · have hguard : n ≤ Tower.m0β (T.pl.P m).β := hl₀ m hge
    have hg := hnodeRel m hm j' hj1 (by omega) (by omega) t ht htin
    obtain ⟨hP, hG⟩ := hM m hm hguard j' (by omega)
    rcases le_or_gt (T.pl.t m) t with hpark | hgrow
    · linarith [hg.1 hpark]
    · linarith [hg.2 hgrow]

/-- A finite sum of velocities with rows `Ls_i^l Lv_i` has weighted bound `Vb` when the sums of
these rows are at most `Vb W l`. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_siteVelBddLoc {a b : ℝ}
    (hab : a < b) (ha0 : 0 ≤ a)
    (n : ℕ) (I : Finset ℕ)
    (u : ℕ → ℝ → R2) (Ls Lv : ℕ → ℝ)
    (hrows : ∀ i ∈ I, ∀ j' ≤ n, ∀ t ∈ Ioo a b,
      ‖iteratedDerivWithin j' (u i) (Ici 0) t‖ ≤ Ls i ^ j' * Lv i)
    (hsm : ∀ i ∈ I, ContDiffOn ℝ ∞ (u i) (Icc a b)) (Vb : ℝ) (W : ℕ → ℝ)
    (hsum : ∀ l ≤ n, ∑ i ∈ I, Ls i ^ l * Lv i ≤ Vb * W l) :
    ∀ c : Fin 2, Kit.Weight.Bdd Vb W n (fun s ↦ ∑ i ∈ I, u i s c) (Icc a b) := by
  intro c l hl
  have hU := uniqueDiffOn_Icc hab
  have hsmc : ∀ i ∈ I, ContDiffOn ℝ ∞ (fun s ↦ u i s c) (Icc a b) := fun i hi ↦
    (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hsm i hi)
  have hVs : ContDiffOn ℝ ∞ (fun s ↦ ∑ i ∈ I, u i s c) (Icc a b) :=
    ContDiffOn.sum fun i hi ↦ hsmc i hi
  have hsumD : ∀ x ∈ Icc a b, iteratedDerivWithin l (fun s ↦ ∑ i ∈ I, u i s c) (Icc a b) x =
      ∑ i ∈ I, iteratedDerivWithin l (fun s ↦ u i s c) (Icc a b) x := by
    intro x hx
    exact iteratedDerivWithin_fun_sum (f := fun i s ↦ u i s c) hx hU
      (fun i hi ↦ ((hsmc i hi) x hx).of_le (by exact_mod_cast le_top))
  have hcont : ContinuousOn (fun x ↦
      iteratedDerivWithin l (fun s ↦ ∑ i ∈ I, u i s c) (Icc a b) x) (Icc a b) :=
    hVs.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hU
  refine Tower.chain_drive_classfacts_aux_closure _ _ _ _ hab hcont (fun x hx ↦ ?_)
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  rw [hsumD x hxI]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans (hsum l hl))
  rw [← Layer.timeRows_quad_pres_aux_proj hab _ (hsm i hi) l _ hxI c,
      siteRows_of_nodeRows_ring_s_unq_1_aux_congrIci ha0 (u i) l hx]
  have hn : |(iteratedDerivWithin l (u i) (Ici 0) x) c| ≤
      ‖iteratedDerivWithin l (u i) (Ici 0) x‖ := by
    have := PiLp.norm_apply_le (iteratedDerivWithin l (u i) (Ici 0) x) c
    rwa [Real.norm_eq_abs] at this
  exact hn.trans (hrows i hi l hl x hx)

end SolutionConstruction
end Ring
end EulerBlowup
