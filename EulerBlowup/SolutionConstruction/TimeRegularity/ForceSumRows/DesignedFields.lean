/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.SolutionConstruction.TimeRegularity.ForceRowsBase.NodeComponent
import EulerBlowup.SolutionConstruction.TimeRegularity.Readout

public import EulerBlowup.SolutionConstruction.TimeRegularity.Succ
import CAS.CEGA

/-!
# The designed fields of Lemma 7.51 on the ring

Before any `τ < Tstar` only finitely many layers are switched on, so the designed swirl, vorticity,
velocity and forces are jointly smooth and the layer and steering vorticities are admissible
sources (`contDiffOn_designed_fields_ring`). The layer residuals `fGamma`, `fOmega` and the
steering residuals are jointly smooth, and the residuals of a layer vanish before its birth time. A
sequence eventually bounded by `C N_m^(-1/16)` is summable
(`forceSumRows_exist_order_s_tr_3_aux_summable16`), and time rows pass to fields transported by a
moving centre and to quotients by the distance to the axis
(`forceSumRows_exist_order_s_tr_3_aux_fixedRowsJ`, `forceSumRows_exist_order_s_tr_3_aux_quotJ`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Uniform time rows of the designed layer swirl `GamL m` and vorticity `omL m`. -/
private theorem lemma751R_fields_slit32_aux_rowsGO (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) (m j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j (Designed.GamL T m) t) ≤
          ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) ≤
          ENNReal.ofReal C := by
  have hR := timeRegR_all NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0
      hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0
      hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  obtain ⟨C0, hC00, hRT⟩ := rowTransport_ring j k
  have hrows : ∀ p q : ℕ, ∃ A : ℝ, 0 ≤ A ∧ (p ≤ j → ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm q (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0) t) ≤
        ENNReal.ofReal A ∧
      Analysis.cnorm q (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.omL m τ y else 0) t) ≤
        ENNReal.ofReal A) := by
    intro p q
    by_cases hp : p ≤ j
    · rcases Nat.eq_zero_or_pos m with hm0 | hm
      · subst hm0
        have hA := (hR j).base p (by omega) q
        exact ⟨_, CbaseRT_nonneg _ _ _ _ _ _ _ _ _, fun _ t ht ↦ ⟨(hA t ht).1, (hA t ht).2.1⟩⟩
      · obtain ⟨A, hA0, hA⟩ := (hR j).layers_plain m hm p hp q
        exact ⟨A, hA0, fun _ t ht ↦ ⟨(hA t ht).1, (hA t ht).2.1⟩⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hp⟩
  choose A hA0 hA using hrows
  have hnode : ∀ l : ℕ, ∃ N : ℝ, 0 ≤ N ∧
      (1 ≤ l → l ≤ j → ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ N) := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ j
    · have hN := (hR j).node l hl.1 (by omega)
      refine ⟨max (XBar T l) 0, le_max_right _ _, fun _ _ t ht ↦ (hN t ht).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hl⟩
  choose N hN0 hN using hnode
  set Na : ℝ := ∑ l ∈ Finset.range (j + 1), N l with hNa
  have hNa0 : 0 ≤ Na := Finset.sum_nonneg fun l _ ↦ hN0 l
  have hNl : ∀ l, 1 ≤ l → l ≤ j → N l ≤ Na := fun l hl1 hl2 ↦
    Finset.single_le_sum (fun l _ ↦ hN0 l) (Finset.mem_range.2 (by omega))
  set S : ℝ := ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p (k + q)
  refine ⟨C0 * S * (1 + Na) ^ j,
      mul_nonneg (mul_nonneg hC00 hS0) (pow_nonneg (by linarith) _), fun t ht ↦ ?_⟩
  set bb : ℝ := (t + T.pl.Tstar) / 2 with hbb
  set τ' : ℝ := (bb + T.pl.Tstar) / 2 with hτ'
  have hbb0 : 0 < bb := by rw [hbb]; linarith [ht.1, ht.2]
  have htbb : t < bb := by rw [hbb]; linarith [ht.2]
  have hbbτ : bb < τ' := by rw [hτ']; linarith [ht.2]
  have hτT : τ' < T.pl.Tstar := by rw [hτ']; linarith [ht.2]
  have htI : t ∈ Icc 0 bb := ⟨ht.1, htbb.le⟩
  obtain ⟨hfθ, hfω⟩ := forceRows_ring_succ_aux_siteSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ'
      hτT
  have hsubτ : Icc 0 bb ×ˢ (univ : Set R2) ⊆ Icc 0 τ' ×ˢ univ :=
    prod_mono (Icc_subset_Icc le_rfl hbbτ.le) subset_rfl
  have hxcτ : ContDiffOn ℝ ∞ T.xc (Icc 0 τ') := (hR 0).node_smooth.mono fun s hs ↦
      ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩
  have hα : ContDiffOn ℝ ∞ (fun s ↦ -T.xc s) (Icc 0 bb) :=
    (hxcτ.mono (Icc_subset_Icc le_rfl hbbτ.le)).neg
  have hαrows : ∀ l, 1 ≤ l → l ≤ j →
      ∀ s ∈ Icc 0 bb, ‖iteratedDerivWithin l (fun s ↦ -T.xc s) (Icc 0 bb) s‖ ≤ Na := by
    intro l hl1 hl2 s hs
    rw [iteratedDerivWithin_fun_neg, norm_neg,
        forceRows_ring_succ_aux_b_icc_ici T.xc bb τ' hbb0 hbbτ hxcτ l s hs]
    exact (hN l hl1 hl2 s ⟨hs.1, lt_of_le_of_lt hs.2 (hbbτ.trans hτT)⟩).trans (hNl l hl1 hl2)
  have key : ∀ (f : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc 0 τ' ×ˢ univ) →
      (∀ p ≤ j, ∀ q ≤ k + j, ∀ s ∈ Icc 0 bb,
        Analysis.cnorm q (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc 0 bb) s) ≤
          ENNReal.ofReal (A p q)) →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ f s (x + -T.xc s)) (Ici 0) t) ≤
        ENNReal.ofReal (C0 * S * (1 + Na) ^ j) := by
    intro f hf hfr
    have h := hRT hbb0 f (fun s ↦ -T.xc s) (hf.mono hsubτ) hα A hA0 hfr Na hNa0 hαrows j
        le_rfl k le_rfl t htI
    have hcomp : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ f s (x + -T.xc s)) (Icc 0 τ') := by
      intro x
      have hg : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (s, x + -T.xc s)) (Icc 0 τ') :=
        contDiffOn_id.prodMk (contDiffOn_const.add hxcτ.neg)
      exact hf.comp hg fun s hs ↦ ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin j (fun s ↦ f s (x + -T.xc s)) (Ici 0) t) =
        fun x ↦ iteratedDerivWithin j (fun s ↦ f s (x + -T.xc s)) (Icc 0 bb) t := by
      funext x; rw [forceRows_ring_succ_aux_b_icc_ici _ bb τ' hbb0 hbbτ (hcomp x) j t htI]
    rw [e]; exact h
  have feed : ∀ (f : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc 0 τ' ×ˢ univ) →
      (∀ p ≤ j, ∀ q, ∀ s ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm q (SolutionConstruction.Designed.dtj p f s) ≤
        ENNReal.ofReal (A p q)) →
      ∀ p ≤ j, ∀ q ≤ k + j, ∀ s ∈ Icc 0 bb,
        Analysis.cnorm q (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc 0 bb) s) ≤
          ENNReal.ofReal (A p q) := by
    intro f hf hr p hp q _ s hs
    have hsx : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ f s x) (Icc 0 τ') := fun x ↦
      hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc 0 bb) s) =
        SolutionConstruction.Designed.dtj p f s := by
      funext x
      unfold SolutionConstruction.Designed.dtj
      rw [forceRows_ring_succ_aux_b_icc_ici _ bb τ' hbb0 hbbτ (hsx x) p s hs]
    rw [e]; exact hr p hp q s ⟨hs.1, lt_of_le_of_lt hs.2 (hbbτ.trans hτT)⟩
  have eG : SolutionConstruction.Designed.dtj j (Designed.GamL T m) t =
      fun x ↦ iteratedDerivWithin j (fun s ↦
        (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.θL m s' y else 0) s (x + -T.xc s)) (Ici 0) t := by
    rfl
  have eO : SolutionConstruction.Designed.dtj j (Designed.omL T m) t =
      fun x ↦ iteratedDerivWithin j (fun s ↦
        (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.omL m s' y else 0) s (x + -T.xc s)) (Ici 0) t := by
    rfl
  refine ⟨?_, ?_⟩
  · rw [eG]
    exact key (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.θL m s' y else 0) hfθ
      (feed (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.θL m s' y else 0) hfθ fun p hp q s hs ↦
        ((hA p q) hp s hs).1)
  · rw [eO]
    exact key (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.omL m s' y else 0) hfω
      (feed (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.omL m s' y else 0) hfω fun p hp q s hs ↦
        ((hA p q) hp s hs).2)

/-- Before any `τ < Tstar` only finitely many layers are switched on: the layer series are finite
sums up to some `k₂`, and the later layers vanish. -/
private theorem lemma751R_fields_slit32_aux_finsum (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (τ : ℝ)
    (hτ : τ < T.pl.Tstar) :
    ∃ k₂ : ℕ, ∀ s ≤ τ, ∀ y : R2,
      (∑' m, Designed.GamL T m s y) = ∑ m ∈ Finset.range (k₂ + 1), Designed.GamL T m s y ∧
      (∑' m, Designed.omL T m s y) = ∑ m ∈ Finset.range (k₂ + 1), Designed.omL T m s y ∧
      (∑' m, Designed.vL T m s y) = ∑ m ∈ Finset.range (k₂ + 1), Designed.vL T m s y ∧
      ∀ m, k₂ < m → Designed.GamL T m s y = 0 ∧ Designed.omL T m s y = 0 ∧
      Designed.vL T m s y = 0 := by
  obtain ⟨k₂, -, hk₂⟩ := forceRows_ring_succ_aux_stage NStar Cr Cg T hT τ hτ
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  refine ⟨k₂, fun s hs y ↦ ?_⟩
  have hout : ∀ m, k₂ < m → ¬ T.pl.tIn m ≤ s := by
    intro m hm hle
    have : T.pl.t k₂ ≤ T.pl.tIn m := by unfold Tower.TowerData.tIn; exact hsm.monotone (by omega)
    linarith
  have hzero : ∀ m, k₂ < m → Designed.GamL T m s y = 0 ∧ Designed.omL T m s y = 0 ∧
      Designed.vL T m s y = 0 := by
    intro m hm
    unfold Designed.GamL Designed.omL Designed.vL
    simp only [ite_eq_right (hout m hm), and_self]
  have hout' : ∀ m : ℕ, m ∉ Finset.range (k₂ + 1) → k₂ < m := fun m hm ↦ by grind
  refine ⟨tsum_eq_sum fun m hm ↦ (hzero m (hout' m hm)).1, tsum_eq_sum fun m hm ↦
      (hzero m (hout' m hm)).2.1,
    tsum_eq_sum fun m hm ↦ (hzero m (hout' m hm)).2.2, hzero⟩

/-- The designed swirl and vorticity are jointly smooth on `[0, Tstar) × R²`. -/
private theorem lemma751R_fields_slit32_aux_GamOmSmooth (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1))
    (hstS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.Gam T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.om T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) := by
  have hR := timeRegR_all NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0
      hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0
      hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  have hΓ : ContDiff ℝ ∞ T.GamBar := (hR 0).gamBar.1
  constructor
  · refine forceRows_ring_succ_aux_localH T.pl.Tstar univ _ fun τ hτ0 hτ ↦ ?_
    obtain ⟨k₂, hk₂⟩ := lemma751R_fields_slit32_aux_finsum NStar Cr Cg K hK χ₀ hχ η T hT τ hτ
    have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ m ∈ Finset.range (k₂ + 1),
        Designed.GamL T m z.1 z.2) (Icc 0 τ ×ˢ univ) :=
      ContDiffOn.sum fun m _ ↦
        (forceRows_ring_succ_aux_fixedSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ hτ).1
    refine ((hΓ.comp_contDiffOn contDiffOn_snd).add hsum).congr ?_
    rintro ⟨s, y⟩ ⟨hs, -⟩
    change Designed.Gam T s y = _
    unfold Designed.Gam
    rw [(hk₂ s hs.2 y).1]; try rfl
  · refine forceRows_ring_succ_aux_localH T.pl.Tstar univ _ fun τ hτ0 hτ ↦ ?_
    obtain ⟨k₂, hk₂⟩ := lemma751R_fields_slit32_aux_finsum NStar Cr Cg K hK χ₀ hχ η T hT τ hτ
    have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ m ∈ Finset.range (k₂ + 1),
        Designed.omL T m z.1 z.2) (Icc 0 τ ×ˢ univ) :=
      ContDiffOn.sum fun m _ ↦
        (forceRows_ring_succ_aux_fixedSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ hτ).2
    have hst : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Icc 0 τ ×ˢ univ) :=
      hstS.mono (prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩) subset_rfl)
    refine (hst.add hsum).congr ?_
    rintro ⟨s, y⟩ ⟨hs, -⟩
    change Designed.om T s y = _
    unfold Designed.om
    rw [(hk₂ s hs.2 y).2.1]

/-- The steering velocity and the designed velocity are jointly smooth on the half-plane. -/
private theorem lemma751R_fields_slit32_aux_velSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hstS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ Ring3D.halfPlane g.r₀) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vel T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ g.halfPlane) := by
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hCg := hΘ.cg
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  have hsuppS : ∀ t ∈ Ico 0 T.pl.Tstar, tsupport (T.omSt t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) :=
    fun t ht ↦ Evolution.tsupport_subset_of_vanish fun y hy ↦ (hvan t ht y hy).1
  have hvS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ Ring3D.halfPlane g.r₀) :=
    (forceRows_ring_succ_aux_Ksmooth K hK T.pl.Tstar _ hstS hsuppS).congr fun z hz ↦
      hT.usesK.2 z.1 hz.1 z.2 hz.2
  refine ⟨hvS, ?_⟩
  refine forceRows_ring_succ_aux_localH T.pl.Tstar (Ring3D.halfPlane g.r₀) _ fun τ _ hτ ↦ ?_
  obtain ⟨k₂, hk₂⟩ := lemma751R_fields_slit32_aux_finsum NStar Cr Cg K hK χ₀ hχ η T hT τ hτ
  have hsub : Icc 0 τ ×ˢ Ring3D.halfPlane g.r₀ ⊆ Ico 0 T.pl.Tstar ×ˢ Ring3D.halfPlane g.r₀ :=
    prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩) subset_rfl
  have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ m ∈ Finset.range (k₂ + 1), Designed.vL T m z.1 z.2)
      (Icc 0 τ ×ˢ Ring3D.halfPlane g.r₀) :=
    ContDiffOn.sum fun m _ ↦
      (forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ m).2.2.2.2.mono hsub
  refine ((hvS.mono hsub).add hsum).congr ?_
  rintro ⟨s, y⟩ ⟨hs, -⟩
  change Designed.vel T s y = _
  unfold Designed.vel
  rw [(hk₂ s hs.2 y).2.2.1]

/-- Smoothness on the half-plane and outside the disc of radius `R₀ + 10⁻⁷ r₀` gives smoothness on
the whole plane. -/
private theorem lemma751R_fields_slit32_aux_cover {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (g : RingGeom)
    (S : Set ℝ) (F : ℝ × R2 → F')
    (h1 : ContDiffOn ℝ ∞ F (S ×ˢ Ring3D.halfPlane g.r₀))
    (h2 : ContDiffOn ℝ ∞ F (S ×ˢ {y : R2 | g.R₀ + 1e-7 * g.r₀ < ‖y‖})) :
      ContDiffOn ℝ ∞ F (S ×ˢ univ) := by
  refine contDiffOn_of_locally_contDiffOn fun z _ ↦ ?_
  by_cases hy : g.R₀ + 1e-7 * g.r₀ < ‖z.2‖
  · refine ⟨univ ×ˢ {y : R2 | g.R₀ + 1e-7 * g.r₀ < ‖y‖},
      isOpen_univ.prod (isOpen_lt continuous_const continuous_norm), ⟨mem_univ _, hy⟩, ?_⟩
    exact h2.mono fun w hw ↦ ⟨hw.1.1, hw.2.2⟩
  · have hz2 : z.2 ∈ Ring3D.halfPlane g.r₀ :=
      forceRows_ring_succ_aux_ball_halfPlane g
        (by rw [mem_closedBall_zero_iff]; exact le_of_not_gt hy)
    refine ⟨univ ×ˢ Ring3D.halfPlane g.r₀,
        isOpen_univ.prod (isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous), ⟨mem_univ _, hz2⟩, ?_⟩
    exact h1.mono fun w hw ↦ ⟨hw.1.1, hw.2.2⟩

/-- The designed forces `FGam` and `Fom` are jointly smooth on `[0, Tstar) × R²`. -/
private theorem lemma751R_fields_slit32_aux_forces (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1))
    (hstS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.FGam T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.Fom T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) := by
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  obtain ⟨hGam, hOm⟩ := lemma751R_fields_slit32_aux_GamOmSmooth NStar Cr Cg hNuni hNreg K hK χ₀ hχ η
      hNregR thr4 Kc hKc hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR
      hSndle hθΓ hθΓsz hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 hstS
  obtain ⟨-, hvel⟩ := lemma751R_fields_slit32_aux_velSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hstS
  set S : Set ℝ := Ico 0 T.pl.Tstar with hSdef
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_Ico 0 T.pl.Tstar
  have hsubH : S ×ˢ Ring3D.halfPlane g.r₀ ⊆ S ×ˢ (univ : Set R2) :=
    prod_mono subset_rfl (subset_univ _)
  have hvelc : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vel T z.1 z.2 c) (S ×ˢ Ring3D.halfPlane g.r₀) :=
    fun c ↦ contDiffOn_euclidean.1 hvel c
  have hpdG : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (Designed.Gam T z.1) z.2)
      (S ×ˢ univ) := fun i ↦
    ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ Designed.Gam T z.1 z.2) hGam i
  have hpdO : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (Designed.om T z.1) z.2)
      (S ×ˢ univ) := fun i ↦
    ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ Designed.om T z.1 z.2) hOm i
  have hpdtG := ReducedSystem.steer_timeRows_s_pot_9_aux_pdt T.pl.Tstar (Designed.Gam T) hGam
  have hpdtO := ReducedSystem.steer_timeRows_s_pot_9_aux_pdt T.pl.Tstar (Designed.om T) hOm
  have hsq : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.Gam T z.1 z.2 ^ 2) (S ×ˢ univ) := hGam.pow 2
  have hpdSq : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      pd 0 (fun y ↦ Designed.Gam T z.1 y ^ 2) z.2) (S ×ˢ univ) :=
    ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ Designed.Gam T z.1 z.2 ^ 2) hsq 0
  have hrad : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (g.rad z.2)⁻¹) (S ×ˢ Ring3D.halfPlane g.r₀) := by
    have hl : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ g.rad z.2) := by
      change ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + z.2 1)
      exact contDiff_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
    refine hl.contDiffOn.inv fun z hz ↦ ?_
    have : -g.r₀ < z.2 1 := hz.2
    change g.r₀ + z.2 1 ≠ 0
    linarith
  have hadvG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      advect (Designed.vel T z.1) (Designed.Gam T z.1) z.2)
      (S ×ˢ Ring3D.halfPlane g.r₀) := by
    unfold advect
    exact ((hvelc 0).mul ((hpdG 0).mono hsubH)).add ((hvelc 1).mul ((hpdG 1).mono hsubH))
  have hadvO : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (Designed.vel T z.1) (Designed.om T z.1) z.2)
      (S ×ˢ Ring3D.halfPlane g.r₀) := by
    unfold advect
    exact ((hvelc 0).mul ((hpdO 0).mono hsubH)).add ((hvelc 1).mul ((hpdO 1).mono hsubH))
  have hG0 : ∀ t ∈ S, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ → Designed.Gam T t y = 0 :=
    fun t ht y hy ↦ (hvan t ht y hy).2.2.2.2
  have hO0 : ∀ t ∈ S, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ → Designed.om T t y = 0 :=
    fun t ht y hy ↦ (hvan t ht y hy).2.2.2.1
  have hG2 : ∀ t ∈ S, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ →
      (fun t' y' ↦ Designed.Gam T t' y' ^ 2) t y = 0 :=
    fun t ht y hy ↦ by simp only [hG0 t ht y hy]; norm_num
  have hflatG := forceRows_ring_succ_aux_flat T.pl.Tstar _ (Designed.Gam T) hG0
  have hflatO := forceRows_ring_succ_aux_flat T.pl.Tstar _ (Designed.om T) hO0
  have hflatG2 := forceRows_ring_succ_aux_flat T.pl.Tstar _ (fun t' y' ↦
      Designed.Gam T t' y' ^ 2) hG2
  constructor
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (Designed.Gam T) z.1 z.2 +
        advect (Designed.vel T z.1) (Designed.Gam T z.1) z.2) (S ×ˢ Ring3D.halfPlane g.r₀)
      exact (hpdtG.mono hsubH).add hadvG
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change pdt (Designed.Gam T) t y + advect (Designed.vel T t) (Designed.Gam T t) y = (0 : ℝ)
      obtain ⟨h1, h2⟩ := hflatG t ht y hy
      unfold advect; rw [h1, h2 0, h2 1]; ring
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (Designed.om T) z.1 z.2 +
        advect (Designed.vel T z.1) (Designed.om T z.1) z.2 - (Designed.vel T z.1 z.2) 1 /
          g.rad z.2 * Designed.om T z.1 z.2 -
        torque g (Designed.Gam T z.1) z.2) (S ×ˢ Ring3D.halfPlane g.r₀)
      have ht1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (Designed.vel T z.1 z.2) 1 / g.rad z.2 * Designed.om T z.1 z.2)
          (S ×ˢ Ring3D.halfPlane g.r₀) := by
        simp only [div_eq_mul_inv]
        exact ((hvelc 1).mul hrad).mul (hOm.mono hsubH)
      have ht2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ torque g (Designed.Gam T z.1) z.2)
          (S ×ˢ Ring3D.halfPlane g.r₀) := by
        unfold torque
        exact (hrad.pow 3).mul (hpdSq.mono hsubH)
      exact (((hpdtO.mono hsubH).add hadvO).sub ht1).sub ht2
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change pdt (Designed.om T) t y + advect (Designed.vel T t) (Designed.om T t) y -
        (Designed.vel T t y) 1 / g.rad y * Designed.om T t y -
          torque g (Designed.Gam T t) y = (0 : ℝ)
      obtain ⟨h1, h2⟩ := hflatO t ht y hy
      obtain ⟨-, h3⟩ := hflatG2 t ht y hy
      unfold advect torque; rw [h1, h2 0, h2 1, hO0 t ht y hy, h3 0]; ring

/-- A smooth function supported in the disc of radius `R₀ + 10⁻⁷ r₀` is an admissible source. -/
private theorem lemma751R_fields_slit32_aux_adm (g : RingGeom) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hsub : tsupport f ⊆ Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀)) : Ring3D.AdmSrc g.r₀ f :=
  ⟨hf, (isCompact_closedBall (0 : R2) _).of_isClosed_subset (isClosed_tsupport f) hsub,
    hsub.trans (forceRows_ring_succ_aux_ball_halfPlane g)⟩

/-- The layer vorticities, the steering vorticity and the layer swirls are admissible sources at
every time. -/
private theorem lemma751R_fields_slit32_aux_admAll (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hstS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ)) :
    ∀ t ∈ Ico 0 T.pl.Tstar, (∀ m, Ring3D.AdmSrc g.r₀ (Designed.omL T m t)) ∧
    Ring3D.AdmSrc g.r₀ (T.omSt t) ∧
      ∀ m, Ring3D.AdmSrc g.r₀ (Designed.GamL T m t) := by
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  intro t ht
  have hL := fun m ↦ forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ m
  refine ⟨fun m ↦ ?_, ?_, fun m ↦ ?_⟩
  · exact lemma751R_fields_slit32_aux_adm g _ (BoussinesqBlowup.contDiff_time_slice (hL m).1 ht)
        ((hL m).2.2.1 t ht).1
  · exact lemma751R_fields_slit32_aux_adm g _ (BoussinesqBlowup.contDiff_time_slice hstS ht)
      (Evolution.tsupport_subset_of_vanish fun y hy ↦ (hvan t ht y hy).1)
  · exact lemma751R_fields_slit32_aux_adm g _ (BoussinesqBlowup.contDiff_time_slice (hL m).2.1 ht)
        ((hL m).2.2.1 t ht).2

/-- Uniform time rows of the designed layer velocity `vL m` on the half-plane. -/
private theorem lemma751R_fields_slit32_aux_rowsV (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) (m j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnormOn g.halfPlane k (SolutionConstruction.Designed.dtj j (fun τ y ↦
          Designed.vL T m τ y i) t) ≤
        ENNReal.ofReal C := by
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  obtain ⟨Cb, hCb⟩ := hK.cbound _ (forceRows_ring_succ_aux_R0lt g) k
  obtain ⟨C1, hC10, hC1⟩ :=
    lemma751R_fields_slit32_aux_rowsGO NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc
        hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz
        hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 m j k
  obtain ⟨hom, -, -, hid, -⟩ := forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ m
  have hz : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ → Designed.omL T m t y = 0 :=
    fun t ht y hy ↦ ((hvan t ht y hy).2.2.1 m).1
  obtain ⟨hsmj, hzj, hidj⟩ :=
    forceRows_ring_succ_aux_dtjK K hK T.pl.Tstar (Designed.omL T m) hom hz j
  refine ⟨Cb * C1, mul_nonneg Cb.coe_nonneg hC10, fun t ht i ↦ ?_⟩
  have hopen : IsOpen (Ring3D.halfPlane g.r₀) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hmem : Ico 0 T.pl.Tstar ∈ 𝓝[Ici 0] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun τ hτ ↦
      ⟨hτ.1, hτ.2⟩
  have heq : EqOn (SolutionConstruction.Designed.dtj j (fun τ y ↦ Designed.vL T m τ y i) t)
      (fun x ↦ K (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) x i)
        (Ring3D.halfPlane g.r₀) := by
    intro x hx
    change SolutionConstruction.Designed.dtj j (fun τ y ↦ Designed.vL T m τ y i) t x =
        K (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) x i
    rw [← hidj t ht x hx i]
    unfold SolutionConstruction.Designed.dtj
    refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_
      (by change Designed.vL T m t x i = K (Designed.omL T m t) x i; rw [hid t ht x hx])
    filter_upwards [hmem] with τ hτ
    change Designed.vL T m τ x i = K (Designed.omL T m τ) x i
    rw [hid τ hτ x hx]
  have hssi : IsSmoothSupportedIn (Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀))
      (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) := by
    have hsub := Evolution.tsupport_subset_of_vanish fun y hy ↦ hzj t ht y hy
    exact ⟨BoussinesqBlowup.contDiff_time_slice hsmj ht,
      (isCompact_closedBall (0 : R2) _).of_isClosed_subset (isClosed_tsupport _) hsub, hsub⟩
  have hb := hCb _ hssi i
  have hrow : cnorm k (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) ≤
      ENNReal.ofReal C1 := by
    rw [cnorm_eq_cm24]; exact (hC1 t ht).2
  calc Analysis.cnormOn g.halfPlane k (SolutionConstruction.Designed.dtj j (fun τ y ↦
      Designed.vL T m τ y i) t)
      = Analysis.cnormOn (Ring3D.halfPlane g.r₀) k (fun x ↦
        K (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) x i) := by
        exact Evolution.cnormOn_congr hopen heq k
    _ ≤ Cb * cnorm k (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) := hb
    _ ≤ Cb * ENNReal.ofReal C1 := by gcongr
    _ = ENNReal.ofReal (Cb * C1) := by norm_num

/-- The steering vorticity is jointly smooth on `[0, Tstar) × R²`. -/
theorem lemma751R_fields_slit32_aux_steerSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) :=
  forceRows_ring_succ_aux_localH T.pl.Tstar univ _ fun τ _ hτ ↦
    (forceRows_ring_succ_aux_b_p_steerJoint NStar Cr Cg K hK χ₀ hχ η T hT hΘ τ hτ).2

/-- The fields of Lemma 7.51 for the ring: the control `ψ` and the centre `xc` are smooth with
bounded time derivatives, the designed fields and forces are jointly smooth, the vorticities are
admissible, and the layer and steering fields have uniform time rows. -/
theorem contDiffOn_designed_fields_ring (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    ContDiffOn ℝ ∞ T.pl.ψ (Ico 0 T.pl.Tstar) ∧
    (∀ j : ℕ, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j T.pl.ψ (Ici 0) t| ≤ ψbar) ∧
    ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar) ∧
    (∀ j : ℕ, ∃ xbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j T.xc (Ici 0) t‖ ≤ xbar) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.Gam T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.om T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vel T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ g.halfPlane) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.FGam T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.Fom T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, (∀ m, Ring3D.AdmSrc g.r₀ (Designed.omL T m t)) ∧
      Ring3D.AdmSrc g.r₀ (T.omSt t) ∧
      ∀ m, Ring3D.AdmSrc g.r₀ (Designed.GamL T m t)) ∧
    (∀ m j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.GamL T m) t) ≤ ENNReal.ofReal C ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.omL T m) t) ≤ ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn g.halfPlane k
        (SolutionConstruction.Designed.dtj j (fun τ y ↦ Designed.vL T m τ y i) t) ≤
          ENNReal.ofReal C) ∧
    (∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j T.omSt t) ≤ ENNReal.ofReal C ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ T.vSt τ y i) t) ≤
          ENNReal.ofReal C) := by
  have hR := timeRegR_all NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0
      hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0
      hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  have hnear := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  have hstS := lemma751R_fields_slit32_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨hGam, hOm⟩ := lemma751R_fields_slit32_aux_GamOmSmooth NStar Cr Cg hNuni hNreg K hK χ₀ hχ η
      hNregR thr4 Kc hKc hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR
      hSndle hθΓ hθΓsz hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 hstS
  refine ⟨steerRowsKin_ring_aux_psi NStar Cr Cg T hT, fun j ↦
      ⟨PsiBar T j, (hR j).control j (by omega)⟩, (hR 0).node_smooth,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      refine ⟨1e-7 * g.r₀, fun t ht ↦ ?_⟩
      rw [iteratedDerivWithin_zero]
      exact (hnear.2 t ht).1
    · exact ⟨XBar T j, (hR j).node j hj1 (by omega)⟩
  · exact hGam
  · exact hOm
  · exact (lemma751R_fields_slit32_aux_velSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hstS).2
  · exact (lemma751R_fields_slit32_aux_forces NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc
        hKc hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz
        hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 hstS).1
  · exact (lemma751R_fields_slit32_aux_forces NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc
        hKc hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz
        hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 hstS).2
  · exact lemma751R_fields_slit32_aux_admAll NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring
        hCg T hT hΘ hstS
  · intro m j k
    obtain ⟨C, hC0, hC⟩ := lemma751R_fields_slit32_aux_rowsGO NStar Cr Cg hNuni hNreg K hK χ₀ hχ η
        hNregR thr4 Kc hKc hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR
        hSndle hθΓ hθΓsz hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 m j k
    obtain ⟨C', hC0', hC'⟩ :=
      lemma751R_fields_slit32_aux_rowsV NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc
          hNring hCg hCr0 hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz
          hgrad0 hhess0 hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0 m j k
    have h1 : ENNReal.ofReal C ≤ ENNReal.ofReal (C + C') := ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal C' ≤ ENNReal.ofReal (C + C') := ENNReal.ofReal_le_ofReal (by linarith)
    refine ⟨C + C', by linarith, fun t ht ↦ ⟨?_, ?_, fun i ↦ (hC' t ht i).trans h2⟩⟩
    · rw [cnorm_eq_cm24]; exact ((hC t ht).1).trans h1
    · rw [cnorm_eq_cm24]; exact ((hC t ht).2).trans h1
  · intro j k
    have hC := (hR j).steerKin j le_rfl k
    refine ⟨max (EsteerKinR g b η (PsiMax T) (XMax T) j k) 0, le_max_right _ _,
        fun t ht ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · exact (hC t ht).1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact ((hC t ht).2 i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- `m0` of the layers eventually exceeds any given number. -/
theorem forceSumRows_exist_s_tr_2_aux_nk {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g} (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (a : ℝ) :
    ∃ n : ℕ, ∀ m, n < m → a ≤ ((T.pl.P m).m0 : ℝ) := by
  have hgl := SolutionConstruction.Tstar_le_gap_aux NStar T.pl hT.toCore
  obtain ⟨-, hm0⟩ := Escalation.beta_tendsto_zero NStar κc T.pl.frakA T.pl.rho
      (fun n ↦ (T.pl.P n).β) hgl hT.halving
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hm0 a)
  refine ⟨n₀, fun m hm ↦ ?_⟩
  have h := hn₀ m hm.le
  have e : Escalation.m0 ((T.pl.P m).β) = (T.pl.P m).m0 := rfl
  rw [e] at h
  exact h

/-- A jointly smooth function is differentiable in time within `[0, ∞)` and in space at each
point. -/
theorem forceSumRows_exist_s_tr_2_aux_pointwise {J : Set ℝ} (G : ℝ → R2 → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (J ×ˢ univ)) (t : ℝ) (ht : t ∈ J)
    (hJ : J ∈ 𝓝[Ici 0] t) (y : R2) :
    DifferentiableWithinAt ℝ (fun τ ↦ G τ y) (Ici 0) t ∧ DifferentiableAt ℝ (G t) y := by
  have hd : DifferentiableOn ℝ (fun z : ℝ × R2 ↦ G z.1 z.2) (J ×ˢ univ) :=
    hG.differentiableOn (by simp)
  constructor
  · have h1 : DifferentiableWithinAt ℝ (fun τ ↦ G τ y) J t :=
      (hd (t, y) ⟨ht, mem_univ _⟩).comp t
        ((differentiableWithinAt_id).prodMk (differentiableWithinAt_const _))
        (fun τ hτ ↦ Set.mk_mem_prod hτ (mem_univ _))
    exact (h1.mono_of_mem_nhdsWithin hJ)
  · have h2 : DifferentiableWithinAt ℝ (G t) univ y :=
      (hd (t, y) ⟨ht, mem_univ _⟩).comp y
        ((differentiableWithinAt_const _).prodMk differentiableWithinAt_id)
        (fun y' _ ↦ Set.mk_mem_prod ht (mem_univ _))
    exact differentiableWithinAt_univ.1 h2

/-- The layer residuals `fGamma` and `fOmega` are jointly smooth and vanish outside the disc of
radius `R₀ + 10⁻⁷ r₀`. -/
theorem forceSumRows_exist_s_tr_2_aux_resSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m z.1 z.2 /
        g.rad z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T) m z.1
        z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m z.1 z.2) (Ico 0
        T.pl.Tstar ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ →
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m t y = 0 ∧
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T)
        (Designed.omL T) m t y =
        0) := by
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  have hstS := lemma751R_fields_slit32_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  have hLK := fun i ↦ forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ i
  obtain ⟨hvSt, -⟩ := lemma751R_fields_slit32_aux_velSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hstS
  have hGb : ContDiff ℝ ∞ T.GamBar := (hreg 0).gamBar.1
  set S : Set ℝ := Ico 0 T.pl.Tstar
  set H : Set R2 := Ring3D.halfPlane g.r₀
  have hsubH : S ×ˢ H ⊆ S ×ˢ (univ : Set R2) := prod_mono subset_rfl (subset_univ _)
  have hG : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.GamL T i z.1 z.2) (S ×ˢ univ) :=
    fun i ↦ (hLK i).2.1
  have hO : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.omL T i z.1 z.2) (S ×ˢ univ) :=
    fun i ↦ (hLK i).1
  have hV : ∀ i (c : Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vL T i z.1 z.2 c) (S ×ˢ H) :=
    fun i c ↦ contDiffOn_euclidean.1 (hLK i).2.2.2.2 c
  have hVst : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (S ×ˢ H) :=
    fun c ↦ contDiffOn_euclidean.1 hvSt c
  have hGbj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar z.2) (S ×ˢ univ) :=
    hGb.comp_contDiffOn contDiffOn_snd
  have hgamLt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 z.2)
      (S ×ˢ univ) := by
    unfold Tower.gammaLt; exact hGbj.add (ContDiffOn.sum fun i _ ↦ hG i)
  have homLt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Tower.omegaLt T.omSt (Designed.omL T) m z.1 z.2)
      (S ×ˢ univ) := by
    unfold Tower.omegaLt; exact hstS.add (ContDiffOn.sum fun i _ ↦ hO i)
  have hvelLt : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1 z.2 c) (S ×ˢ H) := by
    intro c
    have e : (fun z : ℝ × R2 ↦ Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1 z.2 c) =
        fun z ↦ T.vSt z.1 z.2 c + ∑ i ∈ Finset.range (m + 1), Designed.vL T i z.1 z.2 c := by
      funext z; simp [Tower.velLt, Finset.sum_apply]
    rw [e]; exact (hVst c).add (ContDiffOn.sum fun i _ ↦ hV i c)
  have hpdG : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      pd c (Designed.GamL T m z.1) z.2) (S ×ˢ univ) :=
    fun c ↦ ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ Designed.GamL T m z.1 z.2) (hG m) c
  have hpdO : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      pd c (Designed.omL T m z.1) z.2) (S ×ˢ univ) :=
    fun c ↦ ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ Designed.omL T m z.1 z.2) (hO m) c
  have hpdgL : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        pd c (Tower.gammaLt T.GamBar (Designed.GamL T) m z.1) z.2) (S ×ˢ univ) :=
    fun c ↦ ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦
      Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 z.2) hgamLt c
  have hpdoL : ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        pd c (Tower.omegaLt T.omSt (Designed.omL T) m z.1) z.2) (S ×ˢ univ) :=
    fun c ↦ ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦
      Tower.omegaLt T.omSt (Designed.omL T) m z.1 z.2) homLt c
  have hpdtG := ReducedSystem.steer_timeRows_s_pot_9_aux_pdt T.pl.Tstar (Designed.GamL T m) (hG m)
  have hpdtO := ReducedSystem.steer_timeRows_s_pot_9_aux_pdt T.pl.Tstar (Designed.omL T m) (hO m)
  have hQ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      2 * Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 z.2 * Designed.GamL T m z.1 z.2 +
        Designed.GamL T m z.1 z.2 ^ 2) (S ×ˢ univ) :=
    ((contDiffOn_const.mul hgamLt).mul (hG m)).add ((hG m).pow 2)
  have hpdQ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (fun y ↦
      2 * Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 y * Designed.GamL T m z.1 y +
        Designed.GamL T m z.1 y ^ 2) z.2) (S ×ˢ univ) :=
    ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦
      2 * Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 z.2 * Designed.GamL T m z.1 z.2 +
      Designed.GamL T m z.1 z.2 ^ 2) hQ 0
  have hrad : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (g.rad z.2)⁻¹) (S ×ˢ H) := by
    have hl : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ g.rad z.2) := by
      change ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + z.2 1)
      exact contDiff_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
    refine hl.contDiffOn.inv fun z hz ↦ ?_
    have : -g.r₀ < z.2 1 := hz.2
    change g.r₀ + z.2 1 ≠ 0
    linarith
  set R : ℝ := g.R₀ + 1e-7 * g.r₀
  have hG0 : ∀ i, ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → Designed.GamL T i t y = 0 :=
    fun i t ht y hy ↦ ((hvan t ht y hy).2.2.1 i).2
  have hO0 : ∀ i, ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → Designed.omL T i t y = 0 :=
    fun i t ht y hy ↦ ((hvan t ht y hy).2.2.1 i).1
  have hSt0 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → T.omSt t y = 0 := fun t ht y hy ↦ (hvan t ht y hy).1
  have hgL0 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → Tower.gammaLt T.GamBar (Designed.GamL T) m t y = 0 :=
    fun t ht y hy ↦ by
    unfold Tower.gammaLt
    rw [(hvan t ht y hy).2.1, Finset.sum_eq_zero fun i _ ↦ hG0 i t ht y hy]
    ring
  have hoL0 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → Tower.omegaLt T.omSt (Designed.omL T) m t y = 0 :=
    fun t ht y hy ↦ by
    unfold Tower.omegaLt; rw [hSt0 t ht y hy, Finset.sum_eq_zero fun i _ ↦ hO0 i t ht y hy]; ring
  have hQ0 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → (fun t' y' ↦
      2 * Tower.gammaLt T.GamBar (Designed.GamL T) m t' y' * Designed.GamL T m t' y' +
        Designed.GamL T m t' y' ^ 2) t y = 0 :=
    fun t ht y hy ↦ by simp only [hG0 m t ht y hy]; ring
  have hflatG := forceRows_ring_succ_aux_flat T.pl.Tstar R (Designed.GamL T m) (hG0 m)
  have hflatO := forceRows_ring_succ_aux_flat T.pl.Tstar R (Designed.omL T m) (hO0 m)
  have hflatgL := forceRows_ring_succ_aux_flat T.pl.Tstar R _ hgL0
  have hflatoL := forceRows_ring_succ_aux_flat T.pl.Tstar R _ hoL0
  have hflatQ := forceRows_ring_succ_aux_flat T.pl.Tstar R _ hQ0
  have hzero : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ →
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m t y = 0 ∧
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T)
        m t y = 0 := by
    intro t ht y hy
    obtain ⟨h1, h2⟩ := hflatG t ht y hy
    obtain ⟨-, h3⟩ := hflatgL t ht y hy
    obtain ⟨h4, h5⟩ := hflatO t ht y hy
    obtain ⟨-, h6⟩ := hflatoL t ht y hy
    obtain ⟨-, h7⟩ := hflatQ t ht y hy
    constructor
    · unfold Tower.fGamma advect; rw [h1, h2 0, h2 1, h3 0, h3 1]; ring
    · unfold Tower.fOmega advect; rw [h4, h5 0, h5 1, h6 0, h6 1, hO0 m t ht y hy,
          hoL0 t ht y hy, h7 0]; ring
  have hnumH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (Designed.GamL T m) z.1 z.2 +
      advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1) (Designed.GamL T m z.1) z.2 +
      advect (Designed.vL T m z.1) (Tower.gammaLt T.GamBar (Designed.GamL T) m z.1)
        z.2) (S ×ˢ H) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1) (Designed.GamL T m z.1) z.2)
        (S ×ˢ H) := by
      unfold advect
      exact ((hvelLt 0).mul ((hpdG 0).mono hsubH)).add ((hvelLt 1).mul ((hpdG 1).mono hsubH))
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        advect (Designed.vL T m z.1) (Tower.gammaLt T.GamBar (Designed.GamL T) m z.1) z.2)
        (S ×ˢ H) := by
      unfold advect
      exact ((hV m 0).mul ((hpdgL 0).mono hsubH)).add ((hV m 1).mul ((hpdgL 1).mono hsubH))
    exact ((hpdtG.mono hsubH).add h1).add h2
  refine ⟨?_, ?_, ?_, fun t ht y hy ↦ hzero t ht y hy⟩
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (pdt (Designed.GamL T m) z.1 z.2 +
          advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1) (Designed.GamL T m z.1) z.2 +
          advect (Designed.vL T m z.1) (Tower.gammaLt T.GamBar (Designed.GamL T) m z.1) z.2) /
            g.rad z.2) (S ×ˢ H)
      have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1) (Designed.GamL T m z.1) z.2)
          (S ×ˢ H) := by
        unfold advect
        exact ((hvelLt 0).mul ((hpdG 0).mono hsubH)).add ((hvelLt 1).mul ((hpdG 1).mono hsubH))
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          advect (Designed.vL T m z.1) (Tower.gammaLt T.GamBar (Designed.GamL T) m z.1) z.2)
          (S ×ˢ H) := by
        unfold advect
        exact ((hV m 0).mul ((hpdgL 0).mono hsubH)).add ((hV m 1).mul ((hpdgL 1).mono hsubH))
      simp only [div_eq_mul_inv]
      exact (((hpdtG.mono hsubH).add h1).add h2).mul hrad
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change (pdt (Designed.GamL T m) t y + advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) t)
          (Designed.GamL T m t) y +
          advect (Designed.vL T m t) (Tower.gammaLt T.GamBar (Designed.GamL T) m t) y) /
            g.rad y = (0 : ℝ)
      obtain ⟨h1, h2⟩ := hflatG t ht y hy
      obtain ⟨-, h3⟩ := hflatgL t ht y hy
      unfold advect; rw [h1, h2 0, h2 1, h3 0, h3 1]; ring
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (Designed.omL T m) z.1 z.2 +
          advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1) (Designed.omL T m z.1) z.2 +
          advect (Designed.vL T m z.1) (Tower.omegaLt T.omSt (Designed.omL T) m z.1) z.2 -
          (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1 z.2) 1 / g.rad z.2 *
            Designed.omL T m z.1 z.2 -
          (Designed.vL T m z.1 z.2) 1 / g.rad z.2 * Tower.omegaLt T.omSt
            (Designed.omL T) m z.1 z.2 -
          (g.rad z.2)⁻¹ ^ 3 * pd 0 (fun y ↦
            2 * Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 y * Designed.GamL T m z.1 y +
            Designed.GamL T m z.1 y ^ 2) z.2) (S ×ˢ H)
      have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1) (Designed.omL T m z.1) z.2)
          (S ×ˢ H) := by
        unfold advect
        exact ((hvelLt 0).mul ((hpdO 0).mono hsubH)).add ((hvelLt 1).mul ((hpdO 1).mono hsubH))
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          advect (Designed.vL T m z.1) (Tower.omegaLt T.omSt (Designed.omL T) m z.1) z.2)
          (S ×ˢ H) := by
        unfold advect
        exact ((hV m 0).mul ((hpdoL 0).mono hsubH)).add ((hV m 1).mul ((hpdoL 1).mono hsubH))
      have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (Tower.velLt T.vSt (Designed.vL T) (m + 1) z.1 z.2) 1 / g.rad z.2 *
          Designed.omL T m z.1 z.2) (S ×ˢ H) := by
        simp only [div_eq_mul_inv]; exact ((hvelLt 1).mul hrad).mul ((hO m).mono hsubH)
      have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Designed.vL T m z.1 z.2) 1 / g.rad z.2 *
          Tower.omegaLt T.omSt (Designed.omL T) m z.1 z.2) (S ×ˢ H) := by
        simp only [div_eq_mul_inv]; exact ((hV m 1).mul hrad).mul (homLt.mono hsubH)
      have h5 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (g.rad z.2)⁻¹ ^ 3 * pd 0 (fun y ↦
          2 * Tower.gammaLt T.GamBar (Designed.GamL T) m z.1 y * Designed.GamL T m z.1 y +
            Designed.GamL T m z.1 y ^ 2) z.2) (S ×ˢ H) :=
        (hrad.pow 3).mul (hpdQ.mono hsubH)
      exact (((((hpdtO.mono hsubH).add h1).add h2).sub h3).sub h4).sub h5
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change pdt (Designed.omL T m) t y + advect (Tower.velLt T.vSt (Designed.vL T) (m + 1) t)
          (Designed.omL T m t) y +
          advect (Designed.vL T m t) (Tower.omegaLt T.omSt (Designed.omL T) m t) y -
          (Tower.velLt T.vSt (Designed.vL T) (m + 1) t y) 1 / g.rad y * Designed.omL T m t y -
          (Designed.vL T m t y) 1 / g.rad y * Tower.omegaLt T.omSt (Designed.omL T) m t y -
          (g.rad y)⁻¹ ^ 3 * pd 0 (fun y' ↦
            2 * Tower.gammaLt T.GamBar (Designed.GamL T) m t y' * Designed.GamL T m t y' +
            Designed.GamL T m t y' ^ 2) y = (0 : ℝ)
      obtain ⟨h1, h2⟩ := hflatO t ht y hy
      obtain ⟨-, h3⟩ := hflatoL t ht y hy
      obtain ⟨-, h5⟩ := hflatQ t ht y hy
      unfold advect; rw [h1, h2 0, h2 1, h3 0, h3 1, hO0 m t ht y hy, hoL0 t ht y hy, h5 0]; ring
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · exact hnumH
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      exact (hzero t ht y hy).1

/-- The steering residuals `fSteerPhi` and `rSt` are jointly smooth. -/
theorem forceSumRows_exist_s_tr_2_aux_steerResSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fSteerPhi T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.rSt T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) := by
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  have hstS := lemma751R_fields_slit32_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨hvSt, -⟩ := lemma751R_fields_slit32_aux_velSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hstS
  have hGb : ContDiff ℝ ∞ T.GamBar := (hreg 0).gamBar.1
  set S : Set ℝ := Ico 0 T.pl.Tstar
  set H : Set R2 := Ring3D.halfPlane g.r₀
  have hsubH : S ×ˢ H ⊆ S ×ˢ (univ : Set R2) := prod_mono subset_rfl (subset_univ _)
  have hVst : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (S ×ˢ H) :=
    fun c ↦ contDiffOn_euclidean.1 hvSt c
  have hGbj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar z.2) (S ×ˢ univ) :=
    hGb.comp_contDiffOn contDiffOn_snd
  have hpdGb : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd c T.GamBar z.2) (S ×ˢ univ) :=
    fun c ↦ by
    have h := ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ T.GamBar z.2) hGbj c
    exact h
  have hpdO : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd c (T.omSt z.1) z.2) (S ×ˢ univ) :=
    fun c ↦ ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ T.omSt z.1 z.2) hstS c
  have hpdtO := ReducedSystem.steer_timeRows_s_pot_9_aux_pdt T.pl.Tstar T.omSt hstS
  have hsq : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.GamBar z.2 ^ 2) (S ×ˢ univ) := hGbj.pow 2
  have hpdSq : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (fun y ↦ T.GamBar y ^ 2) z.2) (S ×ˢ univ) := by
    have h := ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ T.GamBar z.2 ^ 2) hsq 0
    exact h
  have hrad : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (g.rad z.2)⁻¹) (S ×ˢ H) := by
    have hl : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ g.rad z.2) := by
      change ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + z.2 1)
      exact contDiff_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
    refine hl.contDiffOn.inv fun z hz ↦ ?_
    have : -g.r₀ < z.2 1 := hz.2
    change g.r₀ + z.2 1 ≠ 0
    linarith
  set R : ℝ := g.R₀ + 1e-7 * g.r₀
  have hSt0 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → T.omSt t y = 0 := fun t ht y hy ↦ (hvan t ht y hy).1
  have hGb0 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → (fun (_ : ℝ) y' ↦ T.GamBar y') t y = 0 :=
    fun t ht y hy ↦ (hvan t ht y hy).2.1
  have hGb20 : ∀ t ∈ S, ∀ y : R2, R < ‖y‖ → (fun (_ : ℝ) y' ↦ T.GamBar y' ^ 2) t y = 0 :=
    fun t ht y hy ↦ by
    grind
  have hflatO := forceRows_ring_succ_aux_flat T.pl.Tstar R T.omSt hSt0
  have hflatGb := forceRows_ring_succ_aux_flat T.pl.Tstar R _ hGb0
  have hflatGb2 := forceRows_ring_succ_aux_flat T.pl.Tstar R _ hGb20
  constructor
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (T.vSt z.1) T.GamBar z.2 / g.rad z.2) (S ×ˢ H)
      simp only [div_eq_mul_inv]
      unfold advect
      exact (((hVst 0).mul ((hpdGb 0).mono hsubH)).add
          ((hVst 1).mul ((hpdGb 1).mono hsubH))).mul hrad
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change advect (T.vSt t) T.GamBar y / g.rad y = (0 : ℝ)
      obtain ⟨-, h2⟩ := hflatGb t ht y hy
      unfold advect; rw [h2 0, h2 1]; ring
  · refine lemma751R_fields_slit32_aux_cover g S _ ?_ ?_
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          pdt T.omSt z.1 z.2 + advect (T.vSt z.1) (T.omSt z.1) z.2 -
          (T.vSt z.1 z.2) 1 / g.rad z.2 * T.omSt z.1 z.2 - torque g T.GamBar z.2) (S ×ˢ H)
      have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (T.vSt z.1) (T.omSt z.1) z.2) (S ×ˢ H) := by
        unfold advect
        exact ((hVst 0).mul ((hpdO 0).mono hsubH)).add ((hVst 1).mul ((hpdO 1).mono hsubH))
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (T.vSt z.1 z.2) 1 / g.rad z.2 * T.omSt z.1 z.2) (S ×ˢ H) := by
        simp only [div_eq_mul_inv]; exact ((hVst 1).mul hrad).mul (hstS.mono hsubH)
      have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ torque g T.GamBar z.2) (S ×ˢ H) := by
        unfold torque; exact (hrad.pow 3).mul (hpdSq.mono hsubH)
      exact (((hpdtO.mono hsubH).add h1).sub h2).sub h3
    · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change pdt T.omSt t y + advect (T.vSt t) (T.omSt t) y - (T.vSt t y) 1 / g.rad y * T.omSt t y -
          torque g T.GamBar y = (0 : ℝ)
      obtain ⟨h1, h2⟩ := hflatO t ht y hy
      obtain ⟨-, h3⟩ := hflatGb2 t ht y hy
      unfold advect torque; rw [h1, h2 0, h2 1, hSt0 t ht y hy, h3 0]; ring

/-- A `C^k` bound valid at all times after `t₀` holds at `t₀`, by continuity. -/
theorem forceSumRows_exist_s_tr_2_aux_edge {Tst : ℝ} (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 Tst ×ˢ univ)) (k : ℕ)
    (Φ : ℝ) (hΦ : 0 ≤ Φ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico 0 Tst)
    (hb : ∀ t ∈ Ico 0 Tst, t₀ < t → Analysis.cnorm k (F t) ≤ ENNReal.ofReal Φ) :
    Analysis.cnorm k (F t₀) ≤ ENNReal.ofReal Φ := by
  have hj : ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (F z.1) z.2)
      (Ico 0 Tst ×ˢ univ) := by
    intro w
    induction w with
    | nil => simpa [iteratedPartialDeriv_word] using hF
    | cons i w ih =>
      change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (fun y ↦ iteratedPartialDeriv w (F z.1) y) z.2)
          (Ico 0 Tst ×ˢ univ)
      exact ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦
          iteratedPartialDeriv w (F z.1) z.2) ih i
  rw [← Analysis.cnormOn_univ]
  refine Analysis.cnormOn_le_of_forall fun w hw y _ ↦ ?_
  have hc : ContinuousWithinAt (fun τ ↦ iteratedPartialDeriv w (F τ) y) (Ico 0 Tst) t₀ :=
    (((hj w).continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦
      ⟨hτ, mem_univ _⟩) t₀ ht₀)
  have hc' : Filter.Tendsto (fun τ ↦ |iteratedPartialDeriv w (F τ) y|) (𝓝[Ioo t₀ Tst] t₀)
      (𝓝 |iteratedPartialDeriv w (F t₀) y|) :=
    ((continuous_abs.continuousAt).tendsto.comp (hc.mono fun τ hτ ↦ ⟨ht₀.1.trans hτ.1.le, hτ.2⟩))
  have : (𝓝[Ioo t₀ Tst] t₀).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT ht₀.2]; infer_instance
  refine le_of_tendsto hc' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : τ ∈ Ico 0 Tst := ⟨ht₀.1.trans hτ.1.le, hτ.2⟩
  have h := hb τ hτ' hτ.1
  rw [← Analysis.cnormOn_univ] at h
  exact Evolution.abs_iterPartial_le_of_cnormOn hΦ h w hw y (mem_univ _)

/-- The residuals of layer `m` vanish before its birth time. -/
theorem forceSumRows_exist_s_tr_2_aux_before {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (t : ℝ) (htin : t < T.pl.tIn m) (y : R2) :
    Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m t y = 0 ∧
    Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T)
      m t y = 0 := by
  have hnot : ∀ τ, τ < T.pl.tIn m → ¬ T.pl.tIn m ≤ τ := fun τ hτ h ↦ absurd hτ (not_lt.2 h)
  have hG0 : ∀ τ, τ < T.pl.tIn m → Designed.GamL T m τ = fun _ ↦ 0 := fun τ hτ ↦ by
    funext y'; simp [Designed.GamL, hnot τ hτ]
  have hO0 : ∀ τ, τ < T.pl.tIn m → Designed.omL T m τ = fun _ ↦ 0 := fun τ hτ ↦ by
    funext y'; simp [Designed.omL, hnot τ hτ]
  have hV0 : Designed.vL T m t = fun _ ↦ 0 := by funext y'; simp [Designed.vL, hnot t htin]
  have hev : ∀ᶠ τ in 𝓝[Ici 0] t, τ < T.pl.tIn m := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htin)
  have hpdtG : pdt (Designed.GamL T m) t y = 0 := by
    unfold pdt
    have heq : (fun τ ↦ Designed.GamL T m τ y) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hev] with τ hτ using by rw [hG0 τ hτ]
    rw [heq.derivWithin_eq (by rw [hG0 t htin])]
    simp
  have hpdtO : pdt (Designed.omL T m) t y = 0 := by
    unfold pdt
    have heq : (fun τ ↦ Designed.omL T m τ y) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hev] with τ hτ using by rw [hO0 τ hτ]
    rw [heq.derivWithin_eq (by rw [hO0 t htin])]
    simp
  constructor
  · unfold Tower.fGamma advect
    rw [hpdtG, hG0 t htin, hV0]
    simp [pd]
  · unfold Tower.fOmega advect
    rw [hpdtO, hO0 t htin, hV0, hG0 t htin]
    simp [pd]

/-- `N_(n₀+1+m)^(-1/16) ≤ N_(n₀+1)^(-1/16) 2^(-m)`. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_geom16 (NStar Cr Cg : ℝ → ℝ) (thr4 : ℝ → ℝ)
    (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n0 : ℕ) :
    ∀ m : ℕ, T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) ≤
      T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨-, -, hNpos, hN10, hsq, -, -⟩ :=
      gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT (n0 + 1 + m) (by omega)
    obtain ⟨-, -, hN0pos, -, -, -, -⟩ :=
      gamma_near_base_layer_aux NStar Cr Cg thr4 Kc hNring hCg T hT (n0 + 1) (by omega)
    have h1 : T.pl.N (n0 + 1 + (m + 1)) ^ (-(1 / 16 : ℝ)) ≤
        (T.pl.N (n0 + 1 + m) ^ 2) ^ (-(1 / 16 : ℝ)) := by
      rw [show n0 + 1 + (m + 1) = n0 + 1 + m + 1 by omega]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
    have h2 : (T.pl.N (n0 + 1 + m) ^ 2) ^ (-(1 / 16 : ℝ)) =
        T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) * T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) := by cas
    have h3 : T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) ≤ 1 / 2 := by
      have h16 : (65536 : ℝ) ≤ T.pl.N (n0 + 1 + m) := by linarith
      have h164 : (65536 : ℝ) ^ ((1 : ℝ) / 16) = 2 := by norm_num
      have h4 : (2 : ℝ) ≤ T.pl.N (n0 + 1 + m) ^ ((1 : ℝ) / 16) := by
        rw [← h164]; exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
      rw [show (-(1 / 16 : ℝ)) = -((1 : ℝ) / 16) by ring, Real.rpow_neg hNpos.le]
      exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
    have h0 : 0 ≤ T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg hNpos.le _
    have h00 : 0 ≤ T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ m :=
      mul_nonneg (Real.rpow_nonneg hN0pos.le _) (by positivity)
    calc T.pl.N (n0 + 1 + (m + 1)) ^ (-(1 / 16 : ℝ))
        ≤ T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) * T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) := by
          rw [← h2]; exact h1
      _ ≤ (T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ m) * (1 / 2) := mul_le_mul ih h3 h0 h00
      _ = T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := by ring

/-- A nonnegative sequence eventually bounded by `C N_m^(-1/16)` is summable. -/
theorem forceSumRows_exist_order_s_tr_3_aux_summable16 (NStar Cr Cg : ℝ → ℝ) (thr4 : ℝ → ℝ)
    (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n0 : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (bseq : ℕ → ℝ) (hb0 : ∀ m, 0 ≤ bseq m)
    (hb : ∀ m, n0 < m → bseq m ≤ C * T.pl.N m ^ (-(1 / 16 : ℝ))) :
    Summable bseq := by
  have hgeo := forceSumRows_exist_order_s_tr_3_aux_geom16 NStar Cr Cg thr4 Kc hNring hCg T hT n0
  have htail : Summable (fun m ↦ bseq (n0 + 1 + m)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ hb0 _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).mul_left
        (C * T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ))))
    calc bseq (n0 + 1 + m) ≤ C * T.pl.N (n0 + 1 + m) ^ (-(1 / 16 : ℝ)) := hb _ (by omega)
      _ ≤ C * (T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (hgeo m) hC
      _ = C * T.pl.N (n0 + 1) ^ (-(1 / 16 : ℝ)) * (1 / 2 : ℝ) ^ m := by ring
  exact (summable_nat_add_iff (n0 + 1)).1 (by grind)

/-- Time rows of a field `G τ y = F τ (y + α τ)` transported by a moving centre, from the rows of
`F` and bounds `Na` on the derivatives of `α`. -/
theorem forceSumRows_exist_order_s_tr_3_aux_fixedRowsJ (j kTop : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (G F : ℝ → R2 → ℝ) (α : ℝ → R2),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) → ContDiffOn ℝ ∞ α (Icc a b) →
    (∀ τ ∈ Icc a b, ∀ y : R2, G τ y = F τ (y + α τ)) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
    0 ≤ a → ∀ t ∈ Ioo a b, ∀ i ≤ j, ∀ k ≤ kTop,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i G t) ≤
        ENNReal.ofReal (C * (∑ p ∈ Finset.range (i + 1),
          ∑ q ∈ Finset.range (i + 1), A p (k + q)) * (1 + Na) ^ i) := by
  obtain ⟨C, hC0, hC⟩ := rowTransport_ring j kTop
  refine ⟨C, hC0, ?_⟩
  intro a b hab G F α hF hα hG A hA0 hrows Na hNa0 hNa ha0 t ht i hi k hk
  have h := hC hab F α hF hα A hA0 hrows Na hNa0 hNa i hi k hk t ⟨ht.1.le, ht.2.le⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s (x + α s)) (Icc a b) t) =
      SolutionConstruction.Designed.dtj i G t := by
    funext x
    simp only [SolutionConstruction.Designed.dtj]
    have hset : iteratedDerivWithin i (fun s ↦ G s x) (Ici 0) t =
        iteratedDerivWithin i (fun s ↦ G s x) (Icc a b) t := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_congr_set]
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      apply propext
      show s ∈ Ici 0 ↔ s ∈ Icc a b
      exact ⟨fun _ ↦ ⟨hs.1.le, hs.2.le⟩, fun _ ↦ (ha0.trans hs.1.le : (0 : ℝ) ≤ s)⟩
    rw [hset]
    exact (iteratedDerivWithin_congr (s := Icc a b) (f := fun s ↦ F s (x + α s))
        (g := fun s ↦ G s x)
      (fun s hs ↦ (hG s hs x).symm) ⟨ht.1.le, ht.2.le⟩)
  rw [← e]; exact h

/-- Division by the distance to the axis is bounded on the `C^k` norms of the time derivatives of a
field supported in the disc of radius `ρ < r₀/2`. -/
theorem forceSumRows_exist_order_s_tr_3_aux_quotJ (g' : RingGeom) (k : ℕ) {ρ : ℝ}
    (hρ : ρ < g'.r₀ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Tst : ℝ) (G : ℝ → R2 → ℝ),
      (∀ τ ∈ Ico 0 Tst, ∀ y : R2, ρ < ‖y‖ → G τ y = 0) →
      ∀ (i : ℕ) (t : ℝ), t ∈ Ico 0 Tst → ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj i G t) →
      ∀ a : ℝ, 0 ≤ a → Analysis.cnorm k (SolutionConstruction.Designed.dtj i G t) ≤
        ENNReal.ofReal a →
        Analysis.cnorm k (SolutionConstruction.Designed.dtj i (fun τ y ↦ G τ y / g'.rad y) t) ≤
          ENNReal.ofReal (C * a) := by
  obtain ⟨C, hC0, hC⟩ := forceSumRows_exist_s_tr_2_aux_quot g' k
      (by linarith [g'.r₀_pos] : ρ < 3 * g'.r₀ / 4)
  refine ⟨C, hC0, fun Tst G hvan i t ht hsm a ha hbd ↦ ?_⟩
  have hv : ∀ y : R2, ρ < ‖y‖ → SolutionConstruction.Designed.dtj i G t y = 0 := by
    intro y hy
    simp only [SolutionConstruction.Designed.dtj]
    have hev : (fun s ↦ G s y) =ᶠ[nhdsWithin t (Ici 0)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs hs'
      exact hvan s ⟨hs, hs'⟩ y hy
    rw [hev.iteratedDerivWithin_eq (hvan t ht y hy)]
    simp
  have e : SolutionConstruction.Designed.dtj i (fun τ y ↦ G τ y / g'.rad y) t = fun y ↦
      SolutionConstruction.Designed.dtj i G t y / g'.rad y := by
    funext y
    have e1 : (fun τ ↦ G τ y / g'.rad y) = (g'.rad y)⁻¹ • fun τ ↦ G τ y := by
      funext s; simp [div_eq_inv_mul]
    simp only [SolutionConstruction.Designed.dtj]
    rw [e1, iteratedDerivWithin_const_smul_field, smul_eq_mul, inv_mul_eq_div]
  rw [e]
  exact (hC _ hsm hv).2 a ha hbd

/-- Local version of `forceSumRows_exist_order_s_tr_3_aux_fixedRowsJ`: `F` is smooth on an open set
`V` and `G` vanishes outside the disc of radius `ρ`. -/
theorem forceSumRows_exist_order_s_tr_3_aux_fixedRowsOnJ (j kTop : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (G F : ℝ → R2 → ℝ) (α : ℝ → R2) (V : Set R2) (R ρ : ℝ),
      IsOpen V → ρ < R →
    (∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) R, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    (∀ τ ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) R, G τ y = F τ (y + α τ)) →
    (∀ τ ∈ Icc a b, ∀ y : R2, ρ < ‖y‖ → G τ y = 0) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
    0 ≤ a → ∀ t ∈ Ioo a b, ∀ i ≤ j, ∀ k ≤ kTop,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i G t) ≤
        ENNReal.ofReal (C * (∑ p ∈ Finset.range (i + 1),
          ∑ q ∈ Finset.range (i + 1), A p (k + q)) * (1 + Na) ^ i) := by
  obtain ⟨C, hC0, hC⟩ := rowTransportOn_ring j kTop
  refine ⟨C, hC0, ?_⟩
  intro a b hab G F α V R ρ hVo hρR hWV hF hα hG hvan A hA0 hrows Na hNa0 hNa ha0 t ht i hi k hk
  have hWo : IsOpen (Metric.ball (0 : R2) R) := Metric.isOpen_ball
  have h := hC hab F α V (Metric.ball (0 : R2) R) hVo hWo hWV hF hα A hA0 hrows Na hNa0 hNa i hi k
      hk t ⟨ht.1.le, ht.2.le⟩
  have e : ∀ x ∈ Metric.ball (0 : R2) R, iteratedDerivWithin i (fun s ↦ F s (x + α s)) (Icc a b) t =
      SolutionConstruction.Designed.dtj i G t x := by
    intro x hx
    simp only [SolutionConstruction.Designed.dtj]
    have hset : iteratedDerivWithin i (fun s ↦ G s x) (Ici 0) t =
        iteratedDerivWithin i (fun s ↦ G s x) (Icc a b) t := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_congr_set]
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      apply propext
      show s ∈ Ici 0 ↔ s ∈ Icc a b
      exact ⟨fun _ ↦ ⟨hs.1.le, hs.2.le⟩, fun _ ↦ (ha0.trans hs.1.le : (0 : ℝ) ≤ s)⟩
    rw [hset]
    exact (iteratedDerivWithin_congr (s := Icc a b) (f := fun s ↦ F s (x + α s))
        (g := fun s ↦ G s x)
      (fun s hs ↦ (hG s hs x hx).symm) ⟨ht.1.le, ht.2.le⟩)
  have hv : ∀ y : R2, ρ < ‖y‖ → SolutionConstruction.Designed.dtj i G t y = 0 := by
    intro y hy
    simp only [SolutionConstruction.Designed.dtj]
    have hev : (fun s ↦ G s y) =ᶠ[nhdsWithin t (Ici 0)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
      exact hvan s ⟨hs.1.le, hs.2.le⟩ y hy
    rw [hev.iteratedDerivWithin_eq (hvan t ⟨ht.1.le, ht.2.le⟩ y hy)]
    simp
  rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρR hv k, ← Evolution.cnormOn_congr hWo e]
  exact h

end SolutionConstruction
end Ring
end EulerBlowup
