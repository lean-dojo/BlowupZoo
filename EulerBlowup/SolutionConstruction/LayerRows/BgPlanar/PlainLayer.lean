/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.PlainRows
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio
import CAS.CEGA
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Time rows of a layer of known structure

The time rows of a layer whose structure is known (`timeReg_plain_of_struct_ring`): the time
derivatives of its cut-off swirl, vorticity and velocity have `C^k` bounds, from row transport for a
field switched on at its entry time and read along a moving point. We also prove lemmas for
`timeReg_bgTimeData_ring`: the planar time data `BgTimeDataPlanarR` of a background are assembled
from rows of its fields and gradients, and rows of finite sums of families are the sums of the rows.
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

/-- The zero function has every `C^k` bound. -/
private theorem timeReg_plain_of_struct_ring_s_for_2_aux_cnormOn_zero (S : Set R2) (k : ℕ)
    (C : ℝ) (hC : 0 ≤ C) :
    Analysis.cnormOn S k (fun _ : R2 ↦ (0 : ℝ)) ≤ ENNReal.ofReal C := by
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro w _ x _
  rw [Analysis.iterPartial_zero w]; simpa using hC

/-- Row transport for a field switched on at time `tIn` and read along a moving point. -/
private theorem timeReg_plain_of_struct_ring_s_for_2_aux_transport {a' b' tIn tK : ℝ}
    (hab : a' < b')
    (h0 : 0 ≤ tIn) (htIn : tIn < a') (hbK : b' < tK)
    (Gs : ℝ → R2 → ℝ) (z : ℝ → R2) (Vs Vn W : Set R2) (hVn : IsOpen Vn) (hW : IsOpen W)
    (hGs : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ if tIn ≤ q.1 then Gs q.1 q.2 else 0) (Iic tK ×ˢ Vs))
    (hz : ContDiffOn ℝ ∞ z (Ioo tIn tK))
    (hVnVs : ∀ s ∈ Ioo tIn tK, ∀ y ∈ Vn, z s + y ∈ Vs)
    (hWVn : ∀ s ∈ Icc a' b', ∀ x ∈ W, x + -z s ∈ Vn) (hWVs : W ⊆ Vs)
    (j' k : ℕ) (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k', 0 ≤ A p k')
    (hrows : ∀ p ≤ j', ∀ k' ≤ k + j', ∀ s ∈ Icc a' b',
      Analysis.cnormOn Vn k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if tIn ≤ τ then Gs τ (z τ + y) else 0) s) ≤
        ENNReal.ofReal (A p k'))
    (Na : ℝ) (hNa : 0 ≤ Na) (hzrows : ∀ l, 1 ≤ l → l ≤ j' →
      ∀ s ∈ Icc a' b', ‖iteratedDerivWithin l z (Ici tIn) s‖ ≤ Na) :
    ∀ t ∈ Icc a' b',
      Analysis.cnormOn W k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if tIn ≤ τ then Gs τ y else 0) t) ≤
        ENNReal.ofReal (Classical.choose (rowTransportOn_ring j' k) *
          (∑ p ∈ Finset.range (j' + 1), ∑ q ∈ Finset.range (j' + 1), A p (k + q)) *
            (1 + Na) ^ j') := by
  intro t ht
  obtain ⟨_, hTr⟩ := Classical.choose_spec (rowTransportOn_ring j' k)
  have hJ : ∀ s ∈ Icc a' b', s ∈ Ioo tIn tK ∧ 0 ≤ s :=
    fun s hs ↦ ⟨⟨htIn.trans_le hs.1, hs.2.trans_lt hbK⟩, h0.trans (htIn.le.trans hs.1)⟩
  have hGs' : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ Gs q.1 q.2) (Ioo tIn tK ×ˢ Vs) := by
    refine (hGs.mono (Set.prod_mono (fun s hs ↦ le_of_lt (And.right hs)) le_rfl)).congr
      fun q hq ↦ ?_
    exact (ite_eq_left (le_of_lt (Set.mem_prod.1 hq).1.1)).symm
  obtain ⟨f, hf⟩ : ∃ f : ℝ → R2 → ℝ, f = fun s y ↦ Gs s (z s + y) := ⟨_, rfl⟩
  have hfera : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ f q.1 q.2) (Ioo tIn tK ×ˢ Vn) := by
    rw [hf]
    have hshift : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ ((q.1, z q.1 + q.2) : ℝ × R2))
        (Ioo tIn tK ×ˢ Vn) :=
      contDiffOn_fst.prodMk
        (((hz.comp contDiffOn_fst fun q hq ↦ (Set.mem_prod.1 hq).1)).add contDiffOn_snd)
    exact hGs'.comp hshift fun q hq ↦
        ⟨(Set.mem_prod.1 hq).1, hVnVs q.1 (Set.mem_prod.1 hq).1 q.2 (Set.mem_prod.1 hq).2⟩
  have hfj : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ f q.1 q.2) (Icc a' b' ×ˢ Vn) :=
    hfera.mono (Set.prod_mono (fun s hs ↦ (hJ s hs).1) le_rfl)
  have hα : ContDiffOn ℝ ∞ (fun s ↦ -z s) (Icc a' b') := (hz.mono fun s hs ↦ (hJ s hs).1).neg
  have hopenE : IsOpen (Ioo tIn tK) := isOpen_Ioo
  have hsliceN : ∀ y ∈ Vn, ∀ s ∈ Icc a' b',
      ContDiffAt ℝ ∞ (fun τ ↦ if tIn ≤ τ then Gs τ (z τ + y) else 0) s := by
    intro y hy s hs
    have h1 : ContDiffOn ℝ ∞ (fun τ ↦ f τ y) (Ioo tIn tK) :=
      hfera.comp (contDiffOn_id.prodMk contDiffOn_const) fun τ hτ ↦ Set.mk_mem_prod hτ hy
    have h2 : ContDiffAt ℝ ∞ (fun τ ↦ f τ y) s := h1.contDiffAt (hopenE.mem_nhds (hJ s hs).1)
    rw [hf] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (hJ s hs).1.1] with τ hτ
    exact ite_eq_left (le_of_lt hτ)
  have hsliceS : ∀ x ∈ Vs, ∀ s ∈ Icc a' b',
      ContDiffAt ℝ ∞ (fun τ ↦ if tIn ≤ τ then Gs τ x else 0) s := by
    intro x hx s hs
    have h1 : ContDiffOn ℝ ∞ (fun τ ↦ Gs τ x) (Ioo tIn tK) :=
      hGs'.comp (contDiffOn_id.prodMk contDiffOn_const) fun τ hτ ↦ Set.mk_mem_prod hτ hx
    have h2 : ContDiffAt ℝ ∞ (fun τ ↦ Gs τ x) s := h1.contDiffAt (hopenE.mem_nhds (hJ s hs).1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (hJ s hs).1.1] with τ hτ
    exact ite_eq_left (le_of_lt hτ)
  have hzAt : ∀ s ∈ Icc a' b', ContDiffAt ℝ ∞ z s :=
    fun s hs ↦ hz.contDiffAt (hopenE.mem_nhds (hJ s hs).1)
  have hrowsJ : ∀ p ≤ j', ∀ k' ≤ k + j', ∀ s ∈ Icc a' b',
      Analysis.cnormOn Vn k' (fun y ↦ iteratedDerivWithin p (fun τ ↦ f τ y) (Icc a' b') s) ≤
        ENNReal.ofReal (A p k') := by
    intro p hp k' hk' s hs
    have heq : Set.EqOn (fun y ↦ iteratedDerivWithin p (fun τ ↦ f τ y) (Icc a' b') s)
        (SolutionConstruction.Designed.dtj p (fun τ y ↦ if tIn ≤ τ then Gs τ (z τ + y) else 0) s)
          Vn := by
      intro y hy
      change iteratedDerivWithin p (fun τ ↦ f τ y) (Icc a' b') s =
        iteratedDerivWithin p (fun τ ↦ if tIn ≤ τ then Gs τ (z τ + y) else 0) (Ici 0) s
      have hcg : Set.EqOn (fun τ ↦ f τ y) (fun τ ↦ if tIn ≤ τ then Gs τ (z τ + y) else 0)
          (Icc a' b') := by
        intro τ hτ; rw [hf]; exact (ite_eq_left (htIn.le.trans hτ.1)).symm
      rw [iteratedDerivWithin_congr hcg hs,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
          ((hsliceN y hy s hs).of_le (by exact_mod_cast le_top)) hs,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
          ((hsliceN y hy s hs).of_le (by exact_mod_cast le_top)) (hJ s hs).2]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hVn heq k']
    exact hrows p hp k' hk' s hs
  have hαrows : ∀ l, 1 ≤ l → l ≤ j' →
      ∀ s ∈ Icc a' b', ‖iteratedDerivWithin l (fun s ↦ -z s) (Icc a' b') s‖ ≤ Na := by
    intro l hl1 hl2 s hs
    have hzl : ContDiffAt ℝ l z s := (hzAt s hs).of_le (by exact_mod_cast le_top)
    rw [show (fun s ↦ -z s) = -z from rfl, iteratedDerivWithin_neg, norm_neg,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hzl hs,
      ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici tIn) hzl (le_of_lt (hJ s hs).1.1)]
    exact hzrows l hl1 hl2 s hs
  have hT := hTr hab f (fun s ↦ -z s) Vn W hVn hW hWVn hfj hα A hA0 hrowsJ Na hNa hαrows j'
      le_rfl k le_rfl t ht
  have heq : Set.EqOn (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s (x + -z s)) (Icc a' b') t)
      (SolutionConstruction.Designed.dtj j' (fun τ y ↦ if tIn ≤ τ then Gs τ y else 0) t) W := by
    intro x hx
    change iteratedDerivWithin j' (fun s ↦ f s (x + -z s)) (Icc a' b') t =
      iteratedDerivWithin j' (fun τ ↦ if tIn ≤ τ then Gs τ x else 0) (Ici 0) t
    have hcg : Set.EqOn (fun s ↦ f s (x + -z s)) (fun τ ↦ if tIn ≤ τ then Gs τ x else 0)
        (Icc a' b') := by
      intro τ hτ; rw [hf]
      change Gs τ (z τ + (x + -z τ)) = if tIn ≤ τ then Gs τ x else 0
      rw [ite_eq_left (htIn.le.trans hτ.1), show z τ + (x + -z τ) = x by abel]
    rw [iteratedDerivWithin_congr hcg ht,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        ((hsliceS x (hWVs hx) t ht).of_le (by exact_mod_cast le_top)) ht,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        ((hsliceS x (hWVs hx) t ht).of_le (by exact_mod_cast le_top)) (hJ t ht).2]
  rw [← BoussinesqBlowup.Evolution.cnormOn_congr hW heq k]
  exact hT

/-- Time rows of a layer whose structure is known: the time derivatives of its cut-off swirl,
vorticity and velocity have `C^k` bounds, the velocity near the centre on the half-plane. -/
theorem timeReg_plain_of_struct_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n m : ℕ) (hm : 1 ≤ m) (L Ls Ls' Lv Lv' : ℝ)
    (hrows : LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv')
    (hnd : ∀ j', 1 ≤ j' → j' ≤ n → ∃ Z : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ Z)
    (hnd0 : ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → ‖T.nodeRel m t‖ ≤ g.r₀ / 16) :
    ∀ j' ≤ n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.omL m τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (5 * g.r₀ / 8)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn m ≤ τ then T.pl.uL m τ y i else 0) t) ≤
          ENNReal.ofReal C := by
  intro j' hj' k
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hSF.t_strictMono.monotone
  have ha0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hmono (Nat.zero_le _)
  have htinm : T.pl.tIn m < T.pl.t m := by
    change T.pl.t (m - 1) < T.pl.t m; exact hSF.t_strictMono (by omega)
  obtain ⟨Bθ, hBθ⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun p k' ↦
      CfR Cr K hK χ₀ hχ T m (p + k') * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
      (p + k') * L ^ p *
    (T.pl.P m).thetaPark * T.pl.N m ^ ((p + k' : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Bω, hBω⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun p k' ↦
      CfR Cr K hK χ₀ hχ T m (p + k') * Real.log (T.pl.N m) ^ CfR Cr K hK χ₀ hχ T m
      (p + k') * L ^ p *
    T.pl.nu m * (T.pl.P m).thetaPark * T.pl.N m ^ ((p + k' : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun p k' ↦ |Bθ p k'| + |Bω p k'| := ⟨_, rfl⟩
  have hA0 : ∀ p k', 0 ≤ A p k' := fun p k' ↦ by rw [hA]; positivity
  have hAθ : ∀ p k', Bθ p k' ≤ A p k' := fun p k' ↦ by
    rw [hA]; have := le_abs_self (Bθ p k'); linarith [abs_nonneg (Bω p k')]
  have hAω : ∀ p k', Bω p k' ≤ A p k' := fun p k' ↦ by
    rw [hA]; have := le_abs_self (Bω p k'); linarith [abs_nonneg (Bθ p k')]
  have hndj : ∀ l : ℕ, ∃ Z : ℝ, 1 ≤ l → l ≤ j' → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin l (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ Z := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ j'
    · obtain ⟨Z, hZ⟩ := hnd l hl.1 (hl.2.trans hj'); exact ⟨Z, fun _ _ ↦ hZ⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hl⟩
  choose Zf hZf using hndj
  obtain ⟨Na, hNa⟩ : ∃ x : ℝ, x = ∑ l ∈ Finset.range (j' + 1), |Zf l| := ⟨_, rfl⟩
  have hNa0 : 0 ≤ Na := by rw [hNa]; exact Finset.sum_nonneg fun l _ ↦ abs_nonneg _
  have hZle : ∀ l, 1 ≤ l → l ≤ j' → Zf l ≤ Na := fun l _ h2 ↦ by
    rw [hNa]; exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun l ↦ |Zf l|) (fun l _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (by omega)))
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = Classical.choose (rowTransportOn_ring j' k) *
      (∑ p ∈ Finset.range (j' + 1), ∑ q ∈ Finset.range (j' + 1), A p (k + q)) * (1 + Na) ^ j' :=
        ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    have h1 := (Classical.choose_spec (rowTransportOn_ring j' k)).1
    have : 0 ≤ ∑ p ∈ Finset.range (j' + 1), ∑ q ∈ Finset.range (j' + 1), A p (k + q) :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 _ _
    positivity
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t (T.pl.tIn m) with hlt | heq | hgt
  · have hz : ∀ (G : ℝ → R2 → ℝ), SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then G τ y else 0)
        t = fun _ ↦ 0 :=
      fun G ↦ funext fun y ↦ SolutionConstruction.timeReg_plain_of_struct_aux_below G
        (T.pl.tIn m) t hlt j' y
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hz (fun τ y ↦ T.pl.θL m τ y)]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hz (fun τ y ↦ T.pl.omL m τ y)]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hz (fun τ y ↦ T.pl.uL m τ y i)];
          exact timeReg_plain_of_struct_ring_s_for_2_aux_cnormOn_zero _ k C hC0
  · subst heq
    obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
    obtain ⟨hθ, hω, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK
        χ₀ hχ η hΘ.cutR
      T hT hΘ m hm (m + 1) (by omega) (by omega)
    have hb : T.pl.tIn m < T.pl.t (m + 1) := htinm.trans (hSF.t_strictMono (Nat.lt_succ_self _))
    have hsl : ∀ (F : ℝ × R2 → ℝ) (S : Set R2), ContDiffOn ℝ ∞ F (Iic (T.pl.t (m + 1)) ×ˢ S) →
        ∀ y ∈ S,
        ContDiffOn ℝ ∞ (fun τ ↦ F (τ, y)) (Iic (T.pl.t (m + 1))) := fun F S hF y hy ↦
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hy⟩)
    have hz : ∀ (G : ℝ → R2 → ℝ) (S : Set R2),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then G z.1 z.2 else 0)
          (Iic (T.pl.t (m + 1)) ×ˢ S) →
        ∀ y ∈ S, SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn m ≤ τ then G τ y else 0)
          (T.pl.tIn m) y = 0 := by
      intro G S hG y hy
      exact SolutionConstruction.timeReg_plain_of_struct_aux_at _ (T.pl.tIn m)
          (T.pl.t (m + 1)) ha0 hb
          (hsl _ S hG y hy)
        (fun τ hτ ↦ ite_eq_right (not_le.2 hτ)) j'
    have hzu : ∀ (G : ℝ → R2 → ℝ),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then G z.1 z.2 else 0)
        (Iic (T.pl.t (m + 1)) ×ˢ univ) →
        SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn m ≤ τ then G τ y else 0) (T.pl.tIn m) =
          fun _ ↦ 0 :=
      fun G hG ↦ funext fun y ↦ hz G univ hG y (mem_univ _)
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hzu (fun τ y ↦ T.pl.θL m τ y) hθ]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hzu (fun τ y ↦ T.pl.omL m τ y) hω]; exact Analysis.cnorm_zero_le k C hC0
    · have hc1 : Continuous fun x : R2 ↦
          x 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
      have hopen : IsOpen (Layer.halfPlaneN g (T.xc (T.pl.tIn m)) ∩
          Ring3D.halfPlane (5 * g.r₀ / 8)) := by
        apply IsOpen.inter
        · change IsOpen {x : R2 | 0 < g.r₀ + (T.xc (T.pl.tIn m) + x) 1}
          exact isOpen_lt continuous_const
              (continuous_const.add (hc1.comp (continuous_const.add continuous_id)))
        · exact isOpen_lt continuous_const hc1
      have heq :
          Set.EqOn (SolutionConstruction.Designed.dtj j' (fun τ y ↦
            if T.pl.tIn m ≤ τ then T.pl.uL m τ y i else 0) (T.pl.tIn m))
          (fun _ ↦ (0 : ℝ)) (Layer.halfPlaneN g (T.xc (T.pl.tIn m)) ∩
            Ring3D.halfPlane (5 * g.r₀ / 8)) :=
        fun y hy ↦ hz (fun τ y ↦ T.pl.uL m τ y i) _ (hu i) y (by
          have h2 : -(5 * g.r₀ / 8) < y 1 := hy.2
          change -(3 * g.r₀ / 4) < y 1
          have := g.r₀_pos; linarith)
      rw [BoussinesqBlowup.Evolution.cnormOn_congr hopen heq]
      exact timeReg_plain_of_struct_ring_s_for_2_aux_cnormOn_zero _ k C hC0
  · obtain ⟨n₁, hn₁⟩ := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT t ht
    obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, k₂ = max (n₁ + 1) (max 2 m) := ⟨_, rfl⟩
    have hk₂2 : 2 ≤ k₂ := by rw [hk₂]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hmk₂ : m ≤ k₂ := by rw [hk₂]; exact (le_max_right _ _).trans (le_max_right _ _)
    have htk₂ : t < T.pl.t k₂ := lt_of_lt_of_le hn₁ (hmono (by rw [hk₂]; exact le_max_left _ _))
    have hk₂T : T.pl.t k₂ < T.pl.Tstar := hSF.t_lt k₂
    obtain ⟨a', ha'⟩ : ∃ x : ℝ, x = (T.pl.tIn m + t) / 2 := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ x : ℝ, x = (t + T.pl.t k₂) / 2 := ⟨_, rfl⟩
    have ha'1 : T.pl.tIn m < a' := by rw [ha']; linarith
    have ha't : a' < t := by rw [ha']; linarith
    have htb' : t < b' := by rw [hb']; linarith
    have hb'k : b' < T.pl.t k₂ := by rw [hb']; linarith
    have hab : a' < b' := ha't.trans htb'
    have htJ : t ∈ Icc a' b' := ⟨ha't.le, htb'.le⟩
    have hJera : ∀ s ∈ Icc a' b', s ∈ Ico 0 T.pl.Tstar ∧ T.pl.tIn m < s := fun s hs ↦
      ⟨⟨ha0.trans (ha'1.le.trans hs.1), (hs.2.trans_lt hb'k).trans hk₂T⟩, ha'1.trans_le hs.1⟩
    obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
    obtain ⟨hθ, hω, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK
        χ₀ hχ η hΘ.cutR
      T hT hΘ m hm k₂ hk₂2 hmk₂
    have hz : ContDiffOn ℝ ∞ (T.nodeRel m) (Ioo (T.pl.tIn m) (T.pl.t k₂)) := by
      have h1 : ContDiffOn ℝ ∞ (T.node m) (Ioo (T.pl.tIn m) (T.pl.t k₂)) :=
        (hΘ.node m).mono fun s hs ↦ ⟨le_of_lt hs.1, hs.2.trans hk₂T⟩
      exact h1.sub (hΘ.xc.mono fun s hs ↦ ⟨ha0.trans (le_of_lt hs.1), hs.2.trans hk₂T⟩)
    have hzrows : ∀ l, 1 ≤ l → l ≤ j' →
        ∀ s ∈ Icc a' b', ‖iteratedDerivWithin l (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤ Na :=
      fun l hl1 hl2 s hs ↦ (hZf l hl1 hl2 s (hJera s hs).1 (hJera s hs).2.le).trans (hZle l hl1 hl2)
    have hz0 : ∀ s ∈ Ioo (T.pl.tIn m) (T.pl.t k₂), ‖T.nodeRel m s‖ ≤ g.r₀ / 16 := fun s hs ↦
      hnd0 s ⟨ha0.trans (le_of_lt hs.1), hs.2.trans hk₂T⟩ (le_of_lt hs.1)
    have hr0 : 0 < g.r₀ := g.r₀_pos
    have hc1 : Continuous fun x : R2 ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    have hHP : ∀ c : ℝ, IsOpen (Ring3D.halfPlane c) := fun c ↦ isOpen_lt continuous_const hc1
    have hcoord : ∀ (v y : R2), (v + y) 1 = v 1 + y 1 := fun v y ↦ rfl
    have hz1 : ∀ s ∈ Ioo (T.pl.tIn m) (T.pl.t k₂), |T.nodeRel m s 1| ≤ g.r₀ / 16 := fun s hs ↦ by
      have h := PiLp.norm_apply_le (T.nodeRel m s) 1
      rw [Real.norm_eq_abs] at h
      exact h.trans (hz0 s hs)
    have hRθ : ∀ p ≤ j', ∀ k' ≤ k + j', ∀ s ∈ Icc a' b',
        Analysis.cnormOn univ k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn m ≤ τ then T.pl.θL m τ (T.nodeRel m τ + y) else 0) s) ≤
          ENNReal.ofReal (A p k') := by
      intro p hp k' _ s hs
      rw [Analysis.cnormOn_univ]
      exact (hrows.fieldTh p (by omega) k' s (hJera s hs).1 (hJera s hs).2).trans
          (ENNReal.ofReal_le_ofReal (by rw [hBθ] at hAθ; exact hAθ p k'))
    have hRω : ∀ p ≤ j', ∀ k' ≤ k + j', ∀ s ∈ Icc a' b',
        Analysis.cnormOn univ k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn m ≤ τ then T.pl.omL m τ (T.nodeRel m τ + y) else 0) s) ≤
          ENNReal.ofReal (A p k') := by
      intro p hp k' _ s hs
      rw [Analysis.cnormOn_univ]
      exact (hrows.fieldOm p (by omega) k' s (hJera s hs).1 (hJera s hs).2).trans
          (ENNReal.ofReal_le_ofReal (by rw [hBω] at hAω; exact hAω p k'))
    have hRu : ∀ i : Fin 2, ∀ p ≤ j', ∀ k' ≤ k + j', ∀ s ∈ Icc a' b',
        Analysis.cnormOn (Ring3D.halfPlane (11 * g.r₀ / 16)) k'
          (SolutionConstruction.Designed.dtj p (fun τ y ↦
            if T.pl.tIn m ≤ τ then T.pl.uL m τ (T.nodeRel m τ + y) i else 0) s) ≤
            ENNReal.ofReal (A p k') := by
      intro i p hp k' _ s hs
      refine (Analysis.cnormOn_mono_set (S := Ring3D.halfPlane (11 * g.r₀ / 16))
          (T := Ring3D.halfPlane (3 * g.r₀ / 4)) (fun y (hy : -(11 * g.r₀ / 16) < y 1) ↦
          show -(3 * g.r₀ / 4) < y 1 by linarith) k' _).trans ?_
      exact (hrows.fieldV p (by omega) k' s (hJera s hs).1 (hJera s hs).2 i).trans
          (ENNReal.ofReal_le_ofReal (by rw [hBω] at hAω; exact hAω p k'))
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · have h := timeReg_plain_of_struct_ring_s_for_2_aux_transport hab ha0 ha'1 hb'k
          (fun τ y ↦ T.pl.θL m τ y) (T.nodeRel m)
        univ univ univ isOpen_univ isOpen_univ hθ hz (fun _ _ _ _ ↦ mem_univ _)
          (fun _ _ _ _ ↦ mem_univ _) (fun _ h ↦ h)
        j' k A hA0 hRθ Na hNa0 hzrows t htJ
      rw [Analysis.cnormOn_univ] at h; rw [hC]; exact h
    · have h := timeReg_plain_of_struct_ring_s_for_2_aux_transport hab ha0 ha'1 hb'k
          (fun τ y ↦ T.pl.omL m τ y) (T.nodeRel m)
        univ univ univ isOpen_univ isOpen_univ hω hz (fun _ _ _ _ ↦ mem_univ _)
          (fun _ _ _ _ ↦ mem_univ _) (fun _ h ↦ h)
        j' k A hA0 hRω Na hNa0 hzrows t htJ
      rw [Analysis.cnormOn_univ] at h; rw [hC]; exact h
    · have hopenW : IsOpen (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (5 * g.r₀ / 8)) := by
        apply IsOpen.inter
        · change IsOpen {x : R2 | 0 < g.r₀ + (T.xc t + x) 1}
          exact isOpen_lt continuous_const
              (continuous_const.add (hc1.comp (continuous_const.add continuous_id)))
        · exact hHP _
      have hVnVs : ∀ s ∈ Ioo (T.pl.tIn m) (T.pl.t k₂), ∀ y ∈ Ring3D.halfPlane (11 * g.r₀ / 16),
          T.nodeRel m s + y ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
        intro s hs y hy
        have hy' : -(11 * g.r₀ / 16) < y 1 := hy
        have h1 := hz1 s hs
        change -(3 * g.r₀ / 4) < (T.nodeRel m s + y) 1
        rw [hcoord]; have := neg_abs_le (T.nodeRel m s 1); linarith
      have hWVn : ∀ s ∈ Icc a' b',
          ∀ x ∈ Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (5 * g.r₀ / 8),
          x + -T.nodeRel m s ∈ Ring3D.halfPlane (11 * g.r₀ / 16) := by
        intro s hs x hx
        have hx' : -(5 * g.r₀ / 8) < x 1 := hx.2
        have h1 := hz1 s ⟨(hJera s hs).2, hs.2.trans_lt hb'k⟩
        change -(11 * g.r₀ / 16) < (x + -T.nodeRel m s) 1
        rw [hcoord, show (-T.nodeRel m s) 1 = -(T.nodeRel m s 1) from rfl]
        have := le_abs_self (T.nodeRel m s 1); linarith
      have hWVs : Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (5 * g.r₀ / 8) ⊆
          Ring3D.halfPlane (3 * g.r₀ / 4) :=
        fun x hx ↦ show -(3 * g.r₀ / 4) < x 1 by have h : -(5 * g.r₀ / 8) < x 1 := hx.2; linarith
      have h := timeReg_plain_of_struct_ring_s_for_2_aux_transport hab ha0 ha'1 hb'k
          (fun τ y ↦ T.pl.uL m τ y i) (T.nodeRel m)
        (Ring3D.halfPlane (3 * g.r₀ / 4)) (Ring3D.halfPlane (11 * g.r₀ / 16))
          (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (5 * g.r₀ / 8))
        (hHP _) hopenW (hu i) hz hVnVs hWVn hWVs j' k A hA0 (hRu i) Na hNa0 hzrows t htJ
      rw [hC]; exact h

/-- Assembles the planar time data `BgTimeDataPlanarR` of a background from rows of its fields and
of its gradients `D` and `G`. -/
theorem timeReg_bgTimeData_ring_s_pot_10_aux_assemble {g : RingGeom} (κ : ℝ)
    (p : Layer.LayerParams)
    (B : Layer.NodeBackground g) (K : Layer.S4Const)
    (n : ℕ) (L : ℝ) (hPL : K.P ≤ L) (hP2L : 4 * K.P ^ 2 ≤ L)
    (hU0 : ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x c) ≤
        ENNReal.ofReal (K.P ^ (k + 1)))
    (hTh0 : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Th t) ≤ ENNReal.ofReal (K.P ^ (k + 1)))
    (hU0H : ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) k (fun x ↦ B.U t x c) ≤
        ENNReal.ofReal (K.P ^ (k + 1)))
    (hTh0G : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnorm k (B.Th t) ≤ ENNReal.ofReal (K.P ^ (k + 1)))
    (hUi : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2),
      ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i))
    (hThi : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i))
    (hUiH : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2),
      ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i))
    (hThiG : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i))
    (hsmD : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc B.tIn B.τ))
    (hsmG : ContDiffOn ℝ ∞ (fun s ↦ B.G s) (Icc B.tIn B.τ))
    (hDG : ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i (fun s ↦ B.D s) (Icc B.tIn B.τ) t‖ ≤ 4 * K.P ^ 2 * L ^ i ∧
      ‖iteratedDerivWithin i (fun s ↦ B.G s) (Icc B.tIn B.τ) t‖ ≤ 4 * K.P ^ 2 * L ^ i) :
    Layer.BgTimeDataPlanarR κ p B K n L := by
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hUball : ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2),
      ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht c k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) = fun x ↦
          B.U t x c := by
        rfl
      rw [e, pow_zero, mul_one]; exact hU0 t ht c k hk
    · exact hUi i hi hipos t ht c k hk
  have hTball : ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) = B.Th t := by
        rfl
      rw [e, pow_zero, mul_one]; exact hTh0 t ht k hk
    · exact hThi i hi hipos t ht k hk
  have hUhalf : ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2),
      ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht c k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) = fun x ↦
          B.U t x c := by
        rfl
      rw [e, pow_zero, mul_one]; exact hU0H t ht c k hk
    · exact hUiH i hi hipos t ht c k hk
  have hTglob : ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) = B.Th t := by
        rfl
      rw [e, pow_zero, mul_one]; exact hTh0G t ht k hk
    · exact hThiG i hi hipos t ht k hk
  have hup : ∀ (k i : ℕ), K.P ^ (k + 1) * L ^ i ≤ L ^ (k + 1 + i) := fun k i ↦
    calc K.P ^ (k + 1) * L ^ i ≤ L ^ (k + 1) * L ^ i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hPL _) (pow_nonneg hL0 _)
      _ = L ^ (k + 1 + i) := (pow_add L (k + 1) i).symm
  have hup2 : ∀ i : ℕ, 4 * K.P ^ 2 * L ^ i ≤ L ^ (i + 1) := fun i ↦
    calc 4 * K.P ^ 2 * L ^ i ≤ L * L ^ i := mul_le_mul_of_nonneg_right hP2L (pow_nonneg hL0 _)
      _ = L ^ (i + 1) := by ring
  have hPsq : K.P ^ 2 ≤ L := by nlinarith [sq_nonneg K.P]
  exact
    { P_le := hPL
      P2_le := hPsq
      dtU := fun i hi t ht c k hk ↦
          (hUball i hi t ht c k hk).trans (ENNReal.ofReal_le_ofReal (hup k i))
      dtTh := fun i hi t ht k hk ↦
          (hTball i hi t ht k hk).trans (ENNReal.ofReal_le_ofReal (hup k i))
      dtU' := hUball
      dtTh' := hTball
      dtThG := hTglob
      dtUH := hUhalf
      smoothD := hsmD
      dtD := fun i hi t ht ↦ (hDG i hi t ht).1.trans (hup2 i)
      smoothG := hsmG
      dtG := fun i hi t ht ↦ (hDG i hi t ht).2.trans (hup2 i)
      dtG' := fun i hi t ht ↦ (hDG i hi t ht).2 }

/-- The velocity gradient and swirl gradient at 0 of a jointly smooth background inherit its
rows. -/
theorem timeReg_bgTimeData_ring_s_pot_10_aux_siteDG (a b : ℝ) (hab : a < b)
    (gU : ℝ → R2 → R2)
    (gT : ℝ → R2 → ℝ)
    (hgU : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2 c) (Icc a b ×ˢ univ))
    (hgT : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gT z.1 z.2) (Icc a b ×ˢ univ))
    (S : Set R2) (h0 : (0 : R2) ∈ S) (i : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (Y Y' : ℝ)
    (hY : 0 ≤ Y) (hY' : 0 ≤ Y')
    (hrowU : ∀ c : Fin 2, Analysis.cnormOn S 1 (fun x ↦
      iteratedDerivWithin i (fun s ↦ gU s x c) (Icc a b) t) ≤ ENNReal.ofReal Y)
    (hrowT : Analysis.cnormOn S 1 (fun x ↦ iteratedDerivWithin i (fun s ↦ gT s x) (Icc a b) t) ≤
      ENNReal.ofReal Y') :
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gU s) 0) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun s ↦ (pd 0 (gT s) 0) • (e 0 : R2) + (pd 1 (gT s) 0) • e 1) (Icc a b) ∧
    ‖iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0) (Icc a b) t‖ ≤ 2 * Y ∧
    ‖iteratedDerivWithin i (fun s ↦ (pd 0 (gT s) 0) • (e 0 : R2) + (pd 1 (gT s) 0) • e 1) (Icc a b)
      t‖ ≤ 2 * Y' := by
  have hU' : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hgUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2) (Icc a b ×ˢ univ) := by fun_prop
  obtain ⟨hgUd, hgUf⟩ := Kit.fderiv_slice_contDiffOn gU a b hgUsm
  obtain ⟨_, hgTf⟩ := Kit.fderiv_slice_contDiffOn gT a b hgT
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a b) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDU : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gU s) 0) (Icc a b) := hgUf.comp hline hlineM
  have hDT : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gT s) 0) (Icc a b) := hgTf.comp hline hlineM
  have hentU : ∀ j c : Fin 2,
      iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0 (e j) c) (Icc a b) t =
      ∂[j] (fun y ↦ iteratedDerivWithin i (fun s ↦ gU s y c) (Icc a b) t) 0 := by
    intro j c
    have hcoord : ∀ s ∈ Icc a b, fderiv ℝ (gU s) 0 (e j) c = ∂[j] (fun y ↦ gU s y c) 0 := by
      intro s hs
      have hd : DifferentiableAt ℝ (gU s) 0 := (hgUd s hs 0).differentiableAt
      have h1 : fderiv ℝ (fun y ↦ gU s y c) 0 = (EuclideanSpace.proj c).comp (fderiv ℝ (gU s) 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp (0 : R2) hd.hasFDerivAt).fderiv
      change _ = fderiv ℝ (fun y ↦ gU s y c) 0 (EuclideanSpace.single j (1 : ℝ))
      rw [h1]; rfl
    rw [iteratedDerivWithin_congr (f := fun s ↦ fderiv ℝ (gU s) 0 (e j) c) hcoord ht]
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm a b hab (fun z ↦ gU z.1 z.2 c)
        (hgU c) j i t ht 0
  have hentT : ∀ j : Fin 2, iteratedDerivWithin i (fun s ↦ pd j (gT s) 0) (Icc a b) t =
      ∂[j] (fun y ↦ iteratedDerivWithin i (fun s ↦ gT s y) (Icc a b) t) 0 := fun j ↦
    Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm a b hab (fun z ↦ gT z.1 z.2) hgT j i t ht 0
  have hbU : ∀ j c : Fin 2,
      |∂[j] (fun y ↦ iteratedDerivWithin i (fun s ↦ gU s y c) (Icc a b) t) 0| ≤ Y :=
    fun j c ↦ Evolution.abs_iterPartial_le_of_cnormOn hY (hrowU c) [j] (by simp) 0 h0
  have hbT : ∀ j : Fin 2, |∂[j] (fun y ↦
      iteratedDerivWithin i (fun s ↦ gT s y) (Icc a b) t) 0| ≤ Y' :=
    fun j ↦ Evolution.abs_iterPartial_le_of_cnormOn hY' hrowT [j] (by simp) 0 h0
  have hDTj : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd j (gT s) 0) (Icc a b) := fun j ↦
    (hDT.clm_apply contDiffOn_const).congr fun s _ ↦ rfl
  have hGsm : ContDiffOn ℝ ∞ (fun s ↦
      (pd 0 (gT s) 0) • (e 0 : R2) + (pd 1 (gT s) 0) • e 1) (Icc a b) :=
    ((hDTj 0).smul contDiffOn_const).add ((hDTj 1).smul contDiffOn_const)
  refine ⟨hDU, hGsm, ?_, ?_⟩
  · have hDUc : ContDiffWithinAt ℝ i (fun s ↦ fderiv ℝ (gU s) 0) (Icc a b) t :=
      (hDU.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht
    refine SolutionConstruction.timeReg_bgTimeData_aux_A2ii_opnorm _ _ hY (fun j c ↦ ?_)
    have hL : iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0 (e j) c) (Icc a b) t =
        (iteratedDerivWithin i (fun s ↦ fderiv ℝ (gU s) 0) (Icc a b) t) (e j) c :=
      BoussinesqBlowup.Layer.timeRows_Xt_aux_clm
        ((EuclideanSpace.proj c).comp (ContinuousLinearMap.apply ℝ R2 (e j))) hDUc hU' ht
    rw [← hL, hentU j c]
    exact hbU j c
  · have hDTjc : ∀ j : Fin 2, ContDiffWithinAt ℝ i (fun s ↦ pd j (gT s) 0) (Icc a b) t := fun j ↦
      ((hDTj j).of_le (by exact_mod_cast le_top)).contDiffWithinAt ht
    have hDTe : ∀ j : Fin 2, ContDiffWithinAt ℝ i (fun s ↦
        pd j (gT s) 0 • (e j : R2)) (Icc a b) t :=
      fun j ↦ (hDTjc j).smul contDiffWithinAt_const
    rw [show (fun s ↦ pd 0 (gT s) 0 • (e 0 : R2) + pd 1 (gT s) 0 • (e 1 : R2)) =
        (fun s ↦ pd 0 (gT s) 0 • (e 0 : R2)) + fun s ↦ pd 1 (gT s) 0 • (e 1 : R2) from rfl,
      iteratedDerivWithin_add ht hU' (hDTe 0) (hDTe 1),
      iteratedDerivWithin_smul_const ht hU' (hDTjc 0),
        iteratedDerivWithin_smul_const ht hU' (hDTjc 1), hentT 0, hentT 1]
    refine (norm_smul_e_add_smul_e_le _ _).trans ?_
    linarith [hbT 0, hbT 1]

/-- Rows of a finite sum of families are the sums of the rows. -/
theorem timeReg_bgTimeData_ring_s_pot_10_aux_sumRowsOn {ι : Type*} (I : Finset ι)
    (F : ι → ℝ → R2 → ℝ) (a b : ℝ) (hab : a < b)
    (V : Set R2) (hV : IsOpen V)
    (hF : ∀ l ∈ I, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F l z.1 z.2) (Icc a b ×ˢ V))
    (S : Set R2) (hSV : S ⊆ V) (i k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (X : ι → ℝ)
    (hX : ∀ l ∈ I, 0 ≤ X l)
    (hrow : ∀ l ∈ I, Analysis.cnormOn S k (fun x ↦
      iteratedDerivWithin i (fun s ↦ F l s x) (Icc a b) t) ≤ ENNReal.ofReal (X l)) :
    Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin i (fun s ↦ ∑ l ∈ I, F l s x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ l ∈ I, X l) := by
  classical
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsl : ∀ l ∈ I, ∀ x ∈ V, ContDiffOn ℝ ∞ (fun s ↦ F l s x) (Icc a b) := fun l hl x hx ↦
    (hF l hl).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hx⟩)
  have hxs : ∀ l ∈ I, ContDiffOn ℝ ∞ (fun x : R2 ↦
      iteratedDerivWithin i (fun s ↦ F l s x) (Icc a b) t) V := by
    intro l hl
    have hprod : UniqueDiffOn ℝ (Icc a b ×ˢ V) := hU.prod hV.uniqueDiffOn
    have key : ∀ i : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        iteratedDerivWithin i (fun s ↦ F l s z.2) (Icc a b) z.1) (Icc a b ×ˢ V) := by
      intro i
      induction i with
      | zero => simpa only [iteratedDerivWithin_zero] using hF l hl
      | succ i ih =>
        have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fderivWithin ℝ
            (fun z : ℝ × R2 ↦ iteratedDerivWithin i (fun s ↦ F l s z.2) (Icc a b) z.1)
              (Icc a b ×ˢ V) z ((1 : ℝ), (0 : R2)))
            (Icc a b ×ˢ V) := (ih.fderivWithin hprod (by simp)).clm_apply contDiffOn_const
        refine hD.congr ?_
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        rw [iteratedDerivWithin_succ]
        have hslice : HasFDerivWithinAt (fun s' : ℝ ↦ ((s', x) : ℝ × R2))
            (ContinuousLinearMap.inl ℝ ℝ R2) (Icc a b) s :=
          (hasFDerivAt_prodMk_left s x).hasFDerivWithinAt
        have hG : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦
            iteratedDerivWithin i (fun s ↦ F l s z.2) (Icc a b) z.1)
            (Icc a b ×ˢ V) (s, x) := (ih.differentiableOn (by simp)) (s, x) ⟨hs, hx⟩
        have hcomp := hG.hasFDerivWithinAt.comp s hslice (fun s' hs' ↦ mk_mem_prod hs' hx)
        have hdw : derivWithin (fun s' ↦
            iteratedDerivWithin i (fun s ↦ F l s x) (Icc a b) s') (Icc a b) s =
            (fderivWithin ℝ (fun z : ℝ × R2 ↦
              iteratedDerivWithin i (fun s ↦ F l s z.2) (Icc a b) z.1) (Icc a b ×ˢ V) (s, x))
              ((ContinuousLinearMap.inl ℝ ℝ R2) 1) := by
          have := hcomp.hasDerivWithinAt
          simp only [ContinuousLinearMap.comp_apply] at this
          exact this.derivWithin (hU s hs)
        rw [hdw]
        simp [ContinuousLinearMap.inl_apply]
    exact (key i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨ht, hx⟩)
  have heq : EqOn (fun x ↦ iteratedDerivWithin i (fun s ↦ ∑ l ∈ I, F l s x) (Icc a b) t)
      (fun x ↦ ∑ l ∈ I, iteratedDerivWithin i (fun s ↦ F l s x) (Icc a b) t) V := fun x hx ↦
    SolutionConstruction.timeReg_bgTimeData_aux_A2ii_dsum I (fun l s ↦ F l s x) hU ht
      (fun l hl ↦ ((hsl l hl x hx) t ht).of_le (by exact_mod_cast le_top))
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  have hxV := hSV hx
  rw [Evolution.iterPartial_congr hV heq w hxV,
      Evolution.iteratedPartialDeriv_sum_eqOn hV I hxs w hxV]
  calc (‖∑ l ∈ I, iteratedPartialDeriv w (fun x ↦
      iteratedDerivWithin i (fun s ↦ F l s x) (Icc a b) t) x‖₊ : ℝ≥0∞)
      = ENNReal.ofReal ‖∑ l ∈ I,
        iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin i (fun s ↦ F l s x) (Icc a b) t) x‖ :=
        (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑ l ∈ I, X l) :=
      ENNReal.ofReal_le_ofReal
          (((Real.norm_eq_abs _).le.trans (Finset.abs_sum_le_sum_abs _ _)).trans
        (Finset.sum_le_sum fun l hl ↦
          Evolution.abs_iterPartial_le_of_cnormOn (hX l hl) (hrow l hl) w hw x hx))

/-- Rows of a sum of two families are the sums of the rows. -/
theorem timeReg_bgTimeData_ring_s_pot_10_aux_addRowsOn (F G : ℝ → R2 → ℝ)
    (a b : ℝ) (hab : a < b)
    (V : Set R2) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ V))
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ V))
    (S : Set R2) (hSV : S ⊆ V) (i k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (X Y : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hrowF : Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) ≤
      ENNReal.ofReal X)
    (hrowG : Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc a b) t) ≤
      ENNReal.ofReal Y) :
    Analysis.cnormOn S k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x + G s x) (Icc a b) t) ≤
      ENNReal.ofReal (X + Y) := by
  have h := timeReg_bgTimeData_ring_s_pot_10_aux_sumRowsOn (Finset.univ : Finset Bool)
      (fun c ↦ if c then F else G) a b hab V hV
    (fun c _ ↦ by cases c <;> simpa) S hSV i k t ht (fun c ↦ if c then X else Y)
      (fun c _ ↦ by cases c <;> simpa)
    (fun c _ ↦ by cases c <;> simpa)
  have e1 :
      (fun x ↦ iteratedDerivWithin i (fun s ↦ ∑ c ∈ (Finset.univ : Finset Bool),
        (if c then F else G) s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ F s x + G s x) (Icc a b) t := by norm_num
  have e2 : (∑ c ∈ (Finset.univ : Finset Bool), (if c then X else Y)) = X + Y := by simp
  rw [e1, e2] at h; exact h

end SolutionConstruction
end Ring
end EulerBlowup
