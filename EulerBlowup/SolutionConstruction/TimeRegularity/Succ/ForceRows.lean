/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import EulerBlowup.Layer.TimeRates.BraceParts
import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor
import EulerBlowup.SolutionConstruction.TimeRegularity.Zero.CentreControl

public import EulerBlowup.SolutionConstruction.TimeRegularity.Succ.NodeRows
public import EulerBlowup.SolutionConstruction.LayerRows.NodeNormal

/-!
# Force rows at the next order and the base node

The layer residuals `fGamma` and `fOmega` have time rows of order up to `j` after the birth of the
layer (`forceRows_ring_succ`), from uniform time rows of the designed layer swirl, vorticity and
velocity. The base relative node position solves its rotation ODE, and the base node has bounded
derivatives up to order `j + 2` from the rows of `ψ` and `xc`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Uniform time rows of order up to `j + 1` of the designed layer swirl and vorticity. -/
private theorem forceRows_ring_succ_aux_rowsGO (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hplain : ∀ m, 1 ≤ m → ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
          ENNReal.ofReal C)
    (m p k : ℕ) (hp : p ≤ j + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (Designed.GamL T m) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) ≤
        ENNReal.ofReal C := by
  obtain ⟨C0, hC00, hRT⟩ := rowTransport_ring p k
  have hrows : ∀ p' q : ℕ, ∃ A : ℝ, 0 ≤ A ∧ (p' ≤ p → ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm q (SolutionConstruction.Designed.dtj p' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0) t) ≤
        ENNReal.ofReal A ∧
      Analysis.cnorm q (SolutionConstruction.Designed.dtj p' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.omL m τ y else 0) t) ≤
        ENNReal.ofReal A) := by
    intro p' q
    by_cases hp' : p' ≤ p
    · rcases Nat.eq_zero_or_pos m with hm0 | hm
      · subst hm0
        exact ⟨_, CbaseRT_nonneg Pr g b κc T (PsiMax T) (XMax T) p' q,
          fun _ t ht ↦ ⟨(hj.base p' (by omega) q t ht).1, (hj.base p' (by omega) q t ht).2.1⟩⟩
      · obtain ⟨A, hA0, hA⟩ := hplain m hm p' (hp'.trans hp) q
        exact ⟨A, hA0, fun _ t ht ↦ ⟨(hA t ht).1, (hA t ht).2.1⟩⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hp'⟩
  choose A hA0 hA using hrows
  have hnode : ∀ l : ℕ, ∃ N : ℝ, 0 ≤ N ∧
      (1 ≤ l → l ≤ p → ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ N) := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ p
    · refine ⟨max (XBar T l) 0, le_max_right _ _, fun _ _ t ht ↦
          (hj.node l hl.1 (by omega) t ht).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hl⟩
  choose N hN0 hN using hnode
  set Na : ℝ := ∑ l ∈ Finset.range (p + 1), N l
  have hNa0 : 0 ≤ Na := Finset.sum_nonneg fun l _ ↦ hN0 l
  have hNl : ∀ l, 1 ≤ l → l ≤ p → N l ≤ Na := fun l _ hl2 ↦
    Finset.single_le_sum (fun l _ ↦ hN0 l) (Finset.mem_range.2 (by omega))
  set S : ℝ := ∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1), A p' (k + q)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p' (k + q)
  refine ⟨C0 * S * (1 + Na) ^ p,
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
  have hxcτ : ContDiffOn ℝ ∞ T.xc (Icc 0 τ') := hΘ.xc.mono fun s hs ↦
      ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩
  have hα : ContDiffOn ℝ ∞ (fun s ↦ -T.xc s) (Icc 0 bb) :=
    (hxcτ.mono (Icc_subset_Icc le_rfl hbbτ.le)).neg
  have hαrows : ∀ l, 1 ≤ l → l ≤ p →
      ∀ s ∈ Icc 0 bb, ‖iteratedDerivWithin l (fun s ↦ -T.xc s) (Icc 0 bb) s‖ ≤ Na := by
    intro l hl1 hl2 s hs
    rw [iteratedDerivWithin_fun_neg, norm_neg,
        forceRows_ring_succ_aux_b_icc_ici T.xc bb τ' hbb0 hbbτ hxcτ l s hs]
    exact (hN l hl1 hl2 s ⟨hs.1, lt_of_le_of_lt hs.2 (hbbτ.trans hτT)⟩).trans (hNl l hl1 hl2)
  have key : ∀ (f : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc 0 τ' ×ˢ univ) →
      (∀ p' ≤ p, ∀ q ≤ k + p, ∀ s ∈ Icc 0 bb,
        Analysis.cnorm q (fun x ↦ iteratedDerivWithin p' (fun s ↦ f s x) (Icc 0 bb) s) ≤
          ENNReal.ofReal (A p' q)) →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s (x + -T.xc s)) (Ici 0) t) ≤
        ENNReal.ofReal (C0 * S * (1 + Na) ^ p) := by
    intro f hf hfr
    have h := hRT hbb0 f (fun s ↦ -T.xc s) (hf.mono hsubτ) hα A hA0 hfr Na hNa0 hαrows p
        le_rfl k le_rfl t htI
    have hcomp : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ f s (x + -T.xc s)) (Icc 0 τ') := by
      intro x
      have hg : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (s, x + -T.xc s)) (Icc 0 τ') :=
        contDiffOn_id.prodMk (contDiffOn_const.add hxcτ.neg)
      exact hf.comp hg fun s hs ↦ ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ f s (x + -T.xc s)) (Ici 0) t) =
        fun x ↦ iteratedDerivWithin p (fun s ↦ f s (x + -T.xc s)) (Icc 0 bb) t := by
      funext x; rw [forceRows_ring_succ_aux_b_icc_ici _ bb τ' hbb0 hbbτ (hcomp x) p t htI]
    rw [e]; exact h
  have feed : ∀ (f : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc 0 τ' ×ˢ univ) →
      (∀ p' ≤ p, ∀ q, ∀ s ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm q (SolutionConstruction.Designed.dtj p' f s) ≤
        ENNReal.ofReal (A p' q)) →
      ∀ p' ≤ p, ∀ q ≤ k + p, ∀ s ∈ Icc 0 bb,
        Analysis.cnorm q (fun x ↦ iteratedDerivWithin p' (fun s ↦ f s x) (Icc 0 bb) s) ≤
          ENNReal.ofReal (A p' q) := by
    intro f hf hr p' hp' q _ s hs
    have hsx : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ f s x) (Icc 0 τ') := fun x ↦
      hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin p' (fun s ↦ f s x) (Icc 0 bb) s) =
        SolutionConstruction.Designed.dtj p' f s := by
      funext x
      unfold SolutionConstruction.Designed.dtj
      rw [forceRows_ring_succ_aux_b_icc_ici _ bb τ' hbb0 hbbτ (hsx x) p' s hs]
    rw [e]; exact hr p' hp' q s ⟨hs.1, lt_of_le_of_lt hs.2 (hbbτ.trans hτT)⟩
  have eG : SolutionConstruction.Designed.dtj p (Designed.GamL T m) t =
      fun x ↦ iteratedDerivWithin p (fun s ↦
        (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.θL m s' y else 0) s (x + -T.xc s)) (Ici 0) t := by
    rfl
  have eO : SolutionConstruction.Designed.dtj p (Designed.omL T m) t =
      fun x ↦ iteratedDerivWithin p (fun s ↦
        (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.omL m s' y else 0) s (x + -T.xc s)) (Ici 0) t := by
    rfl
  refine ⟨?_, ?_⟩
  · rw [eG]
    exact key (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.θL m s' y else 0) hfθ
      (feed (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.θL m s' y else 0) hfθ fun p' hp' q s hs ↦
        ((hA p' q) hp' s hs).1)
  · rw [eO]
    exact key (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.omL m s' y else 0) hfω
      (feed (fun s' y ↦ if T.pl.tIn m ≤ s' then T.pl.omL m s' y else 0) hfω fun p' hp' q s hs ↦
        ((hA p' q) hp' s hs).2)

/-- Uniform time rows of order up to `j + 1` of the designed layer velocity on the half-plane. -/
private theorem forceRows_ring_succ_aux_rowsV (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hplain : ∀ m, 1 ≤ m → ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
          ENNReal.ofReal C)
    (m p k : ℕ) (hp : p ≤ j + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnormOn g.halfPlane k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        Designed.vL T m τ y i) t) ≤
        ENNReal.ofReal C := by
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hCg := hΘ.cg
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  obtain ⟨Cb, hCb⟩ := hK.cbound _ (forceRows_ring_succ_aux_R0lt g) k
  obtain ⟨C1, hC10, hC1⟩ :=
    forceRows_ring_succ_aux_rowsGO NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj hplain m p k hp
  obtain ⟨hom, -, -, hid, -⟩ := forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ m
  have hz : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ → Designed.omL T m t y = 0 :=
    fun t ht y hy ↦ ((hvan t ht y hy).2.2.1 m).1
  obtain ⟨hsmj, hzj, hidj⟩ :=
    forceRows_ring_succ_aux_dtjK K hK T.pl.Tstar (Designed.omL T m) hom hz p
  refine ⟨Cb * C1, mul_nonneg Cb.coe_nonneg hC10, fun t ht i ↦ ?_⟩
  have hopen : IsOpen (Ring3D.halfPlane g.r₀) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hmem : Ico 0 T.pl.Tstar ∈ 𝓝[Ici 0] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun τ hτ ↦
      ⟨hτ.1, hτ.2⟩
  have heq : EqOn (SolutionConstruction.Designed.dtj p (fun τ y ↦ Designed.vL T m τ y i) t)
      (fun x ↦ K (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) x i)
        (Ring3D.halfPlane g.r₀) := by
    intro x hx
    change SolutionConstruction.Designed.dtj p (fun τ y ↦ Designed.vL T m τ y i) t x =
        K (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) x i
    rw [← hidj t ht x hx i]
    unfold SolutionConstruction.Designed.dtj
    refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_
      (by change Designed.vL T m t x i = K (Designed.omL T m t) x i; rw [hid t ht x hx])
    filter_upwards [hmem] with τ hτ
    change Designed.vL T m τ x i = K (Designed.omL T m τ) x i
    rw [hid τ hτ x hx]
  have hssi : IsSmoothSupportedIn (Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀))
      (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) := by
    have hsub := Evolution.tsupport_subset_of_vanish fun y hy ↦ hzj t ht y hy
    exact ⟨BoussinesqBlowup.contDiff_time_slice hsmj ht,
      (isCompact_closedBall (0 : R2) _).of_isClosed_subset (isClosed_tsupport _) hsub, hsub⟩
  have hb := hCb _ hssi i
  have hrow : cnorm k (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) ≤
      ENNReal.ofReal C1 := by
    rw [cnorm_eq_cm24]; exact (hC1 t ht).2
  calc Analysis.cnormOn g.halfPlane k (SolutionConstruction.Designed.dtj p (fun τ y ↦
      Designed.vL T m τ y i) t)
      = Analysis.cnormOn (Ring3D.halfPlane g.r₀) k (fun x ↦
        K (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) x i) := by
        exact Evolution.cnormOn_congr hopen heq k
    _ ≤ Cb * cnorm k (SolutionConstruction.Designed.dtj p (Designed.omL T m) t) := hb
    _ ≤ Cb * ENNReal.ofReal C1 := by gcongr
    _ = ENNReal.ofReal (Cb * C1) := by norm_num

/-- Uniform time rows of the designed layer vorticity on every `[0, τ₁]`. -/
private theorem forceRows_ring_succ_aux_urGO (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hplain : ∀ m, 1 ≤ m → ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
          ENNReal.ofReal C)
    (m : ℕ) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Designed.GamL T m) ∧ ∀ i ≤ j + 1, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (Designed.GamL T m) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) ∧
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Designed.omL T m) ∧ ∀ i ≤ j + 1, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin i (fun s ↦ (Designed.omL T m) s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) := by
  have hex : ∀ i k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (i ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i (Designed.GamL T m) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i (Designed.omL T m) t) ≤
        ENNReal.ofReal C) := by
    intro i k
    by_cases hi : i ≤ j + 1
    · obtain ⟨C, hC0, hC⟩ := forceRows_ring_succ_aux_rowsGO NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj
          hplain m i k hi
      exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
  choose C hC0 hC using hex
  have hsm := fun τ₁ (_ : 0 < τ₁) (h1 : τ₁ < T.pl.Tstar) ↦
    forceRows_ring_succ_aux_fixedSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ₁ h1
  refine ⟨SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar (j + 1) _
      (fun τ₁ h0 h1 ↦ (hsm τ₁ h0 h1).1)
      ⟨C, hC0, fun i hi k t ht ↦ ((hC i k) hi t ht).1⟩,
    SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar (j + 1) _
      (fun τ₁ h0 h1 ↦ (hsm τ₁ h0 h1).2)
      ⟨C, hC0, fun i hi k t ht ↦ ((hC i k) hi t ht).2⟩⟩

/-- The designed layer velocity is jointly smooth on the half-plane with uniform time rows. -/
private theorem forceRows_ring_succ_aux_velOn (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hplain : ∀ m, 1 ≤ m → ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
          ENNReal.ofReal C) (m : ℕ) (c : Fin 2) :
    (∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vL T m z.1 z.2 c)
        (Icc 0 τ₁ ×ˢ Ring3D.halfPlane g.r₀)) ∧
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ i ≤ j + 1, ∀ (k : ℕ), ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnormOn (Ring3D.halfPlane g.r₀) k
        (SolutionConstruction.Designed.dtj i (fun τ y ↦ Designed.vL T m τ y c) t) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨-, -, -, -, hv⟩ := forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ m
  refine ⟨fun τ₁ _ h1 ↦ ?_, ?_⟩
  · have hsub : Icc 0 τ₁ ×ˢ Ring3D.halfPlane g.r₀ ⊆ Ico 0 T.pl.Tstar ×ˢ Ring3D.halfPlane g.r₀ :=
      prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩) subset_rfl
    exact (EuclideanSpace.proj (c : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hv.mono hsub)
  · have hex : ∀ i k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (i ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
        Analysis.cnormOn (Ring3D.halfPlane g.r₀) k
          (SolutionConstruction.Designed.dtj i (fun τ y ↦ Designed.vL T m τ y c) t) ≤
            ENNReal.ofReal C) := by
      intro i k
      by_cases hi : i ≤ j + 1
      · obtain ⟨C, hC0, hC⟩ := forceRows_ring_succ_aux_rowsV NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj
            hplain m i k hi
        refine ⟨C, hC0, fun _ t ht ↦ ?_⟩
        have h := hC t ht c
        exact h
      · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
    choose C hC0 hC using hex
    exact ⟨C, hC0, fun i hi k t ht ↦ hC i k hi t ht⟩

/-- Uniform time rows of a product `V G` when `G` vanishes outside the disc of radius `ρ` and `V`
has rows on a larger open set. -/
private theorem forceRows_ring_succ_aux_urMulLoc (Tst : ℝ) (jm : ℕ) (U : Set R2) (hU : IsOpen U)
    (ρ R : ℝ) (hρR : ρ < R)
    (hRU : Metric.ball (0 : R2) R ⊆ U) (V G : ℝ → R2 → ℝ)
    (hVs : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2) (Icc 0 τ₁ ×ˢ U))
    (hVr : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ t ∈ Ico 0 Tst,
      Analysis.cnormOn U k (SolutionConstruction.Designed.dtj i V t) ≤ ENNReal.ofReal (A i k))
    (hGv : ∀ t ∈ Ico 0 Tst, ∀ y : R2, ρ < ‖y‖ → G t y = 0)
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ V τ x * G τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ V s x * G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hVr
  obtain ⟨B, hB0, hB⟩ := hG
  refine ⟨fun i' k ↦ ∑ i ∈ Finset.range (i' + 1), (i'.choose i : ℝ) * 2 ^ k * A i k * B (i' - i) k,
    fun i' k ↦ Finset.sum_nonneg fun i _ ↦ by have := hA0 i k; have := hB0 (i' - i) k; positivity,
      fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hGs, hGr⟩ := hB τ₁ h0 h1
  have h2 : τ₁ < (τ₁ + Tst) / 2 := by linarith
  have h3 : (τ₁ + Tst) / 2 < Tst := by linarith
  have hVs' := hVs ((τ₁ + Tst) / 2) (by linarith) h3
  have hVs1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2) (Icc 0 τ₁ ×ˢ U) :=
    hVs'.mono (prod_mono (Icc_subset_Icc le_rfl h2.le) subset_rfl)
  have hU1 : UniqueDiffOn ℝ (Icc (0 : ℝ) τ₁) := uniqueDiffOn_Icc h0
  have hball : IsOpen (Metric.ball (0 : R2) R) := Metric.isOpen_ball
  have hVx : ∀ x ∈ U, ContDiffOn ℝ ∞ (fun s ↦ V s x) (Icc 0 ((τ₁ + Tst) / 2)) := fun x hx ↦
    hVs'.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, hx⟩
  have hGx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ G s x) (Icc 0 τ₁) := fun x ↦
    hGs.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hPv : ∀ s ∈ Icc (0 : ℝ) τ₁, ∀ y : R2, ρ < ‖y‖ → V s y * G s y = 0 := fun s hs y hy ↦ by grind
  refine ⟨?_, fun i' hi' k τ hτ ↦ ?_⟩
  · have hprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2 * G z.1 z.2)
        (Icc 0 τ₁ ×ˢ Metric.ball (0 : R2) R) :=
      (hVs1.mono (prod_mono subset_rfl hRU)).mul (hGs.mono (prod_mono subset_rfl (subset_univ _)))
    exact forceRows_ring_succ_aux_b_cover hρR hprod hPv
  have hzero : ∀ x : R2, ρ < ‖x‖ →
      iteratedDerivWithin i' (fun s ↦ V s x * G s x) (Icc 0 τ₁) τ = 0 := by
    intro x hx
    have hc : EqOn (fun s ↦ V s x * G s x) (fun _ ↦ (0 : ℝ)) (Icc 0 τ₁) := fun s hs ↦ hPv s hs x hx
    rw [iteratedDerivWithin_congr hc hτ, iteratedDerivWithin_const]
    split_ifs <;> simp
  rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρR hzero k]
  have hLeib : EqOn (fun x ↦ iteratedDerivWithin i' (fun s ↦ V s x * G s x) (Icc 0 τ₁) τ)
      (fun x ↦ ∑ i ∈ Finset.range (i' + 1), (i'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ * iteratedDerivWithin (i' - i)
          (fun s ↦ G s x) (Icc 0 τ₁) τ))
      (Metric.ball (0 : R2) R) := by
    intro x hx
    have hfx : ContDiffWithinAt ℝ (i' : ℕ) (fun s ↦ V s x) (Icc 0 τ₁) τ :=
      (((hVx x (hRU hx)).mono (Icc_subset_Icc le_rfl h2.le)) τ hτ).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (i' : ℕ) (fun s ↦ G s x) (Icc 0 τ₁) τ :=
      ((hGx x) τ hτ).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul hτ hU1 hfx hgx
    have hfg : (fun s ↦ V s x * G s x) = (fun s ↦ V s x) * (fun s ↦ G s x) := rfl
    change iteratedDerivWithin i' (fun s ↦ V s x * G s x) (Icc 0 τ₁) τ = _
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Evolution.cnormOn_congr hball hLeib k]
  have hVsm : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ)
      (Metric.ball (0 : R2) R) := fun i ↦
    (Layer.time_rates_force_good_brace_ring_s_for_3_aux_xsmoothU h0 hU _ hVs1 i τ hτ).mono hRU
  have hGsm : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ)
      (Metric.ball (0 : R2) R) := fun i ↦
    (Layer.timeRows_mul_fun_aux_xsmooth h0 G hGs i τ hτ).contDiffOn
  have hVb : ∀ i ≤ jm, Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
      iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ) ≤
      ENNReal.ofReal (A i k) := by
    intro i hi
    have heq : EqOn (fun x ↦ iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ)
        (SolutionConstruction.Designed.dtj i V τ) U := by
      intro x hx
      change iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ =
          iteratedDerivWithin i (fun s ↦ V s x) (Ici 0) τ
      exact forceRows_ring_succ_aux_b_icc_ici _ τ₁ _ h0 h2 (hVx x hx) i τ hτ
    calc Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ)
        ≤ Analysis.cnormOn U k (fun x ↦ iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ) :=
          Analysis.cnormOn_mono_set hRU k _
      _ = Analysis.cnormOn U k (SolutionConstruction.Designed.dtj i V τ) :=
        Evolution.cnormOn_congr hU heq k
      _ ≤ ENNReal.ofReal (A i k) := hA i hi k τ ⟨hτ.1, lt_of_le_of_lt hτ.2 h1⟩
  have hGb : ∀ i ≤ jm, Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
      iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
      ENNReal.ofReal (B i k) := fun i hi ↦
    (Analysis.cnormOn_mono_set (subset_univ _) k _).trans
      (by rw [Analysis.cnormOn_univ]; exact hGr i hi k τ hτ)
  have hterm : ∀ i ∈ Finset.range (i' + 1),
      Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦ (i'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ * iteratedDerivWithin (i' - i)
          (fun s ↦ G s x) (Icc 0 τ₁) τ)) ≤
      ENNReal.ofReal ((i'.choose i : ℝ) * 2 ^ k * A i k * B (i' - i) k) := by
    intro i hi
    have hi1 : i ≤ jm := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hi'
    have hji : i' - i ≤ jm := (Nat.sub_le i' i).trans hi'
    have hprod := Evolution.cnormOn_mul_le hball (hVsm i) (hGsm (i' - i)) (hA0 i k) (hB0 (i' - i) k)
        (hVb i hi1) (hGb (i' - i) hji)
    have hnn : (0 : ℝ) ≤ 2 ^ k * A i k * B (i' - i) k :=
      mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) k) (hA0 i k)) (hB0 (i' - i) k)
    have hc := Evolution.cnormOn_const_mul_le (i'.choose i : ℝ) hprod
    refine hc.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i'.choose i : ℝ))]
    ring_nf
  have hsm : ∀ i ∈ Finset.range (i' + 1), ContDiffOn ℝ ∞ (fun x ↦ (i'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ * iteratedDerivWithin (i' - i)
          (fun s ↦ G s x) (Icc 0 τ₁) τ))
        (Metric.ball (0 : R2) R) := fun i _ ↦ contDiffOn_const.mul ((hVsm i).mul (hGsm (i' - i)))
  exact Evolution.cnormOn_sum_le hball (Finset.range (i' + 1))
    (fun i x ↦ (i'.choose i : ℝ) *
      (iteratedDerivWithin i (fun s ↦ V s x) (Icc 0 τ₁) τ * iteratedDerivWithin (i' - i)
        (fun s ↦ G s x) (Icc 0 τ₁) τ))
    hsm (fun i ↦ (i'.choose i : ℝ) * 2 ^ k * A i k * B (i' - i) k)
    (fun i _ ↦
      mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k)) (hA0 i k))
      (hB0 (i' - i) k))
    hterm

/-- The layer residuals `fGamma` and `fOmega` have time rows of order up to `j` after the birth of
the layer. -/
theorem forceRows_ring_succ (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hplain : ∀ m, 1 ≤ m → ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
          ENNReal.ofReal C)
    (hsteer : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k)) :
    ∀ m, 1 ≤ m → ∀ j' : ℕ, j' + 1 ≤ j + 1 → ∀ k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m < t →
      cnorm k (SolutionConstruction.Designed.dtj j'
        (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j'
        (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
          (Designed.GamL T) (Designed.omL T) m) t) ≤
        ENNReal.ofReal Φ := by
  intro m _ j' hj' k
  have hj'j : j' ≤ j := by omega
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hΘ.cg T hT
  have hR0 := g.R₀_pos
  obtain ⟨Rb, hRbdef⟩ : ∃ Rb : ℝ, Rb = g.R₀ + 1e-7 * g.r₀ := ⟨_, rfl⟩
  have hRb : Rb < g.r₀ / 2 := by rw [hRbdef]; have := g.R₀_le; norm_num; linarith
  have hU : IsOpen (Ring3D.halfPlane g.r₀) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hRU : Metric.ball (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane g.r₀ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by have h := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at h
    change -g.r₀ < x 1
    have := neg_abs_le (x 1); linarith
  have hGv : ∀ i, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ → Designed.GamL T i t y = 0 :=
    fun i t ht y hy ↦ ((hvan t ht y (by rw [hRbdef] at hy; exact hy)).2.2.1 i).2
  have hOv : ∀ i, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ → Designed.omL T i t y = 0 :=
    fun i t ht y hy ↦ ((hvan t ht y (by rw [hRbdef] at hy; exact hy)).2.2.1 i).1
  have hOsv : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ → T.omSt t y = 0 :=
    fun t ht y hy ↦ (hvan t ht y (by rw [hRbdef] at hy; exact hy)).1
  have hBv : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ → T.GamBar y = 0 :=
    fun t ht y hy ↦ (hvan t ht y (by rw [hRbdef] at hy; exact hy)).2.1
  have uGO := fun i ↦ forceRows_ring_succ_aux_urGO NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj hplain i
  obtain ⟨uS, uOs⟩ := forceRows_ring_succ_aux_b_urS NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) hsteer
  have uB := forceRows_ring_succ_aux_b_urConst T.pl.Tstar (j + 1) T.GamBar hj.gamBar.1
    (fun k ↦ by have h := hj.gamBar.2.2 k; rwa [cnorm_eq_cm24] at h)
  have vel := fun i c ↦ forceRows_ring_succ_aux_velOn NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      j hj hplain i c
  have uPG : ∀ c : Fin 2, _ :=
    fun c ↦ SolutionConstruction.designed_residual_rows_aux_ur_pd T.pl.Tstar (j + 1) c _ (uGO m).1
  have hPGv : ∀ c : Fin 2, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      pd c (Designed.GamL T m t) y = 0 :=
    fun c t ht y hy ↦
      ((forceRows_ring_succ_aux_flat T.pl.Tstar Rb (Designed.GamL T m) (hGv m)) t ht y hy).2 c
  have uGlt := SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar (j + 1) _
      (Tower.gammaLt T.GamBar (Designed.GamL T) m)
    (by funext τ y; rfl)
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _ uB
      (SolutionConstruction.designed_residual_rows_aux_ur_sum T.pl.Tstar (j + 1) (Finset.range m)
        (fun i ↦ Designed.GamL T i) fun i _ ↦ (uGO i).1))
  have hGltv : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      Tower.gammaLt T.GamBar (Designed.GamL T) m t y = 0 := by
    intro t ht y hy
    change T.GamBar y + ∑ i ∈ Finset.range m, Designed.GamL T i t y = 0
    rw [hBv t ht y hy, Finset.sum_eq_zero fun i _ ↦ hGv i t ht y hy, add_zero]
  have uPGlt : ∀ c : Fin 2, _ :=
    fun c ↦ SolutionConstruction.designed_residual_rows_aux_ur_pd T.pl.Tstar (j + 1) c _ uGlt
  have hPGltv : ∀ c : Fin 2, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      pd c (Tower.gammaLt T.GamBar (Designed.GamL T) m t) y = 0 :=
    fun c t ht y hy ↦ ((forceRows_ring_succ_aux_flat T.pl.Tstar Rb _ hGltv) t ht y hy).2 c
  have uOlt := SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar (j + 1) _
      (Tower.omegaLt T.omSt (Designed.omL T) m)
    (by funext τ y; rfl)
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _ uOs
      (SolutionConstruction.designed_residual_rows_aux_ur_sum T.pl.Tstar (j + 1) (Finset.range m)
        (fun i ↦ Designed.omL T i) fun i _ ↦ (uGO i).2))
  have hOltv : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      Tower.omegaLt T.omSt (Designed.omL T) m t y = 0 := by
    intro t ht y hy
    change T.omSt t y + ∑ i ∈ Finset.range m, Designed.omL T i t y = 0
    rw [hOsv t ht y hy, Finset.sum_eq_zero fun i _ ↦ hOv i t ht y hy, add_zero]
  have uVG : ∀ (i : ℕ) (c : Fin 2) (G : ℝ → R2 → ℝ),
      (∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ → G t y = 0) →
      (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
        Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ j + 1, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
            ENNReal.ofReal (A i k)) →
      ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
        Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ Designed.vL T i τ x c * G τ x) ∧
        ∀ i' ≤ j + 1, ∀ (k : ℕ),
          ∀ τ ∈ Icc 0 τ₁,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin i' (fun s ↦
            Designed.vL T i s x c * G s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i' k) :=
    fun i c G hGv hG ↦ forceRows_ring_succ_aux_urMulLoc T.pl.Tstar (j + 1) _ hU Rb (g.r₀ / 2) hRb
      hRU _ G (vel i c).1 (vel i c).2 hGv hG
  have tA := fun c : Fin 2 ↦
      SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar (j + 1) _ _ (uS c) (uPG c)
  have tB := fun c : Fin 2 ↦
      SolutionConstruction.designed_residual_rows_aux_ur_sum T.pl.Tstar (j + 1)
        (Finset.range (m + 1))
    (fun i ↦ fun τ x ↦ Designed.vL T i τ x c * pd c (Designed.GamL T m τ) x) fun i _ ↦
      uVG i c _ (hPGv c) (uPG c)
  have tC := fun c : Fin 2 ↦ uVG m c _ (hPGltv c) (uPGlt c)
  have tG1 := SolutionConstruction.designed_residual_rows_aux_ur_pdt T.pl.Tstar j
      (Designed.GamL T m) (uGO m).1
  have tG2 := SolutionConstruction.designed_residual_rows_aux_ur_le T.pl.Tstar j
      (j + 1) (by omega) _
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar
          (j + 1) _ _ (tA 0) (tB 0))
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar
          (j + 1) _ _ (tA 1) (tB 1)))
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _ (tC 0) (tC 1)))
  have hvel : ∀ (τ : ℝ) (y : R2) (c : Fin 2), (Tower.velLt T.vSt (Designed.vL T) (m + 1) τ y) c =
      T.vSt τ y c + ∑ i ∈ Finset.range (m + 1), Designed.vL T i τ y c := by
    intro τ y c; simp [Tower.velLt, WithLp.ofLp_sum, Finset.sum_apply]
  have eFG : (fun τ x ↦ pdt (Designed.GamL T m) τ x +
      (((T.vSt τ x 0 * pd 0 (Designed.GamL T m τ) x + ∑ i ∈ Finset.range (m + 1),
        Designed.vL T i τ x 0 * pd 0 (Designed.GamL T m τ) x) +
        (T.vSt τ x 1 * pd 1 (Designed.GamL T m τ) x + ∑ i ∈ Finset.range (m + 1),
          Designed.vL T i τ x 1 * pd 1 (Designed.GamL T m τ) x)) +
       (Designed.vL T m τ x 0 * pd 0 (Tower.gammaLt T.GamBar (Designed.GamL T) m τ) x +
        Designed.vL T m τ x 1 * pd 1 (Tower.gammaLt T.GamBar (Designed.GamL T) m τ) x))) =
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m := by
    funext τ x
    simp only [Tower.fGamma, advect, hvel, add_mul, Finset.sum_mul]
    ring
  have uFG := SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar j _ _ eFG
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _ tG1 tG2)
  have uPO : ∀ c : Fin 2, _ :=
    fun c ↦ SolutionConstruction.designed_residual_rows_aux_ur_pd T.pl.Tstar (j + 1) c _ (uGO m).2
  have hPOv : ∀ c : Fin 2, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      pd c (Designed.omL T m t) y = 0 :=
    fun c t ht y hy ↦
      ((forceRows_ring_succ_aux_flat T.pl.Tstar Rb (Designed.omL T m) (hOv m)) t ht y hy).2 c
  have uPOlt : ∀ c : Fin 2, _ :=
    fun c ↦ SolutionConstruction.designed_residual_rows_aux_ur_pd T.pl.Tstar (j + 1) c _ uOlt
  have hPOltv : ∀ c : Fin 2, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      pd c (Tower.omegaLt T.omSt (Designed.omL T) m t) y = 0 :=
    fun c t ht y hy ↦ ((forceRows_ring_succ_aux_flat T.pl.Tstar Rb _ hOltv) t ht y hy).2 c
  have sA := fun c : Fin 2 ↦
      SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar (j + 1) _ _ (uS c) (uPO c)
  have sB := fun c : Fin 2 ↦
      SolutionConstruction.designed_residual_rows_aux_ur_sum T.pl.Tstar (j + 1)
        (Finset.range (m + 1))
    (fun i ↦ fun τ x ↦ Designed.vL T i τ x c * pd c (Designed.omL T m τ) x) fun i _ ↦
      uVG i c _ (hPOv c) (uPO c)
  have sC := fun c : Fin 2 ↦ uVG m c _ (hPOltv c) (uPOlt c)
  have sD := SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
    (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar (j + 1) _ _ (uS 1) (uGO m).2)
    (SolutionConstruction.designed_residual_rows_aux_ur_sum T.pl.Tstar (j + 1)
      (Finset.range (m + 1))
      (fun i ↦ fun τ x ↦ Designed.vL T i τ x 1 * Designed.omL T m τ x) fun i _ ↦
        uVG i 1 _ (hOv m) (uGO m).2)
  have hDv : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      (fun τ x ↦ T.vSt τ x 1 * Designed.omL T m τ x + ∑ i ∈ Finset.range (m + 1),
        Designed.vL T i τ x 1 * Designed.omL T m τ x) τ y = 0 := by
    intro τ hτ y hy; simp only [hOv m τ hτ y hy, mul_zero, Finset.sum_const_zero, add_zero]
  have sDr := forceRows_ring_succ_aux_b_urDiv g T (j + 1) hRb _ hDv sD
  have sE := uVG m 1 _ hOltv uOlt
  have hEv : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      (fun τ x ↦ Designed.vL T m τ x 1 * Tower.omegaLt T.omSt (Designed.omL T) m τ x) τ y = 0 := by
    intro τ hτ y hy; simp only [hOltv τ hτ y hy, mul_zero]
  have sEr := forceRows_ring_succ_aux_b_urDiv g T (j + 1) hRb _ hEv sE
  have sF := SolutionConstruction.designed_residual_rows_aux_ur_pd T.pl.Tstar (j + 1) 0 _
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
      (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar (j + 1) _ _
        (SolutionConstruction.designed_residual_rows_aux_ur_const_mul T.pl.Tstar (j + 1) 2 _ uGlt)
          (uGO m).1)
      (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar (j + 1) _
        _ (uGO m).1 (uGO m).1))
  have hFv0 : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      (fun τ x ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ x * Designed.GamL T m τ x +
        Designed.GamL T m τ x * Designed.GamL T m τ x) τ y = 0 := by
    intro τ hτ y hy; simp only [hGv m τ hτ y hy, mul_zero, add_zero]
  have hFv : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      (fun τ x ↦
        pd 0 ((fun τ x ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ x *
          Designed.GamL T m τ x +
        Designed.GamL T m τ x * Designed.GamL T m τ x) τ) x) τ y = 0 :=
    fun τ hτ y hy ↦ ((forceRows_ring_succ_aux_flat T.pl.Tstar Rb _ hFv0) τ hτ y hy).2 0
  have sF1 := forceRows_ring_succ_aux_b_urDiv g T (j + 1) hRb _ hFv sF
  have hF1v : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      (fun τ y ↦
        (fun τ x ↦
          pd 0 ((fun τ x ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ x *
            Designed.GamL T m τ x +
        Designed.GamL T m τ x * Designed.GamL T m τ x) τ) x) τ y / g.rad y) τ y = 0 := by
    intro τ hτ y hy; change _ / _ = 0; rw [hFv τ hτ y hy, zero_div]
  have sF2 := forceRows_ring_succ_aux_b_urDiv g T (j + 1) hRb _ hF1v sF1
  have hF2v : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, Rb < ‖y‖ →
      (fun τ y ↦
        (fun τ y ↦
          (fun τ x ↦
            pd 0 ((fun τ x ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ x *
              Designed.GamL T m τ x +
        Designed.GamL T m τ x * Designed.GamL T m τ x) τ) x) τ y / g.rad y) τ y /
          g.rad y) τ y = 0 := by
    intro τ hτ y hy; change _ / _ = 0; rw [hF1v τ hτ y hy, zero_div]
  have sF3 := forceRows_ring_succ_aux_b_urDiv g T (j + 1) hRb _ hF2v sF2
  have tO1 := SolutionConstruction.designed_residual_rows_aux_ur_pdt T.pl.Tstar j
      (Designed.omL T m) (uGO m).2
  have tO2 := SolutionConstruction.designed_residual_rows_aux_ur_le T.pl.Tstar j
      (j + 1) (by omega) _
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
          (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar
            (j + 1) _ _ (sA 0) (sB 0))
          (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar
            (j + 1) _ _ (sA 1) (sB 1)))
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar
          (j + 1) _ _ (sC 0) (sC 1)))
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar (j + 1) _ _
          (SolutionConstruction.designed_residual_rows_aux_ur_const_mul
            T.pl.Tstar (j + 1) (-1) _ sDr)
          (SolutionConstruction.designed_residual_rows_aux_ur_const_mul
            T.pl.Tstar (j + 1) (-1) _ sEr))
        (SolutionConstruction.designed_residual_rows_aux_ur_const_mul
          T.pl.Tstar (j + 1) (-1) _ sF3)))
  have eFO : (fun τ x ↦ pdt (Designed.omL T m) τ x +
      ((((T.vSt τ x 0 * pd 0 (Designed.omL T m τ) x + ∑ i ∈ Finset.range (m + 1),
        Designed.vL T i τ x 0 * pd 0 (Designed.omL T m τ) x) +
          (T.vSt τ x 1 * pd 1 (Designed.omL T m τ) x + ∑ i ∈ Finset.range (m + 1),
            Designed.vL T i τ x 1 * pd 1 (Designed.omL T m τ) x)) +
         (Designed.vL T m τ x 0 * pd 0 (Tower.omegaLt T.omSt (Designed.omL T) m τ) x +
          Designed.vL T m τ x 1 * pd 1 (Tower.omegaLt T.omSt (Designed.omL T) m τ) x)) +
       ((-1 * ((T.vSt τ x 1 * Designed.omL T m τ x + ∑ i ∈ Finset.range (m + 1),
         Designed.vL T i τ x 1 * Designed.omL T m τ x) / g.rad x) +
          -1 * (Designed.vL T m τ x 1 * Tower.omegaLt T.omSt (Designed.omL T) m τ x / g.rad x)) +
         -1 * (pd 0 (fun x ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ x *
           Designed.GamL T m τ x +
            Designed.GamL T m τ x * Designed.GamL T m τ x) x / g.rad x / g.rad x / g.rad x)))) =
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T)
        (Designed.omL T) m := by
    funext τ x
    have e2 : (fun y ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ y * Designed.GamL T m τ y +
        Designed.GamL T m τ y ^ 2) =
        fun y ↦ 2 * Tower.gammaLt T.GamBar (Designed.GamL T) m τ y * Designed.GamL T m τ y +
          Designed.GamL T m τ y * Designed.GamL T m τ y := by
      funext y; ring
    simp only [Tower.fOmega, advect, hvel, div_mul_eq_mul_div, add_mul, Finset.sum_mul, e2]
    ring
  have uFO := SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar j _ _ eFO
    (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _ tO1 tO2)
  obtain ⟨AG, hAG0, hAG⟩ := uFG
  obtain ⟨AO, hAO0, hAO⟩ := uFO
  refine ⟨AG j' k + AO j' k, add_nonneg (hAG0 j' k) (hAO0 j' k), fun t ht _ ↦ ?_⟩
  have h1 :=
    ((SolutionConstruction.designed_residual_rows_aux_ur_dtj T.pl.Tstar j
        _ AG hAG t ht j' hj'j).2 k)
  have h2 :=
    ((SolutionConstruction.designed_residual_rows_aux_ur_dtj T.pl.Tstar j
        _ AO hAO t ht j' hj'j).2 k)
  rw [cnorm_eq_cm24, cnorm_eq_cm24]
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (by linarith [hAO0 j' k])),
      h2.trans (ENNReal.ofReal_le_ofReal (by linarith [hAG0 j' k]))⟩

/-- Every layer is above the node normal threshold `NthrNodeNormalRing`. -/
theorem timeRegR_zero_aux_thrN (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β) :
    ∀ m, 1 ≤ m → NthrNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right _ _) χ₀ hχ ≤ (T.pl.P m).N :=
  fun m hm ↦ (hNnodeNormalR _ (T.pl.P m).β_pos).trans (timeRegR_zero_aux_NP NStar Cr Cg T hT m hm)

/-- The ODE of the base relative node position: rotation by `ψ' rc / (rc + nodeRel 0 1)` minus the
centre velocity. -/
private theorem timeRegR_zero_aux_node0_ode (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.pl.Tstar) :
    (∀ s ∈ Ico 0 T.pl.Tstar, ‖T.xc s‖ ≤ g.r₀ / 2 ∧ ‖T.nodeRel 0 s‖ ≤ 1 / 4 ∧
      g.r₀ / 4 ≤ g.rc T.xc s + T.nodeRel 0 s 1) ∧
    ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 τ) ∧
    ∀ s ∈ Icc 0 τ, HasDerivWithinAt (T.nodeRel 0)
      ((iteratedDerivWithin 1 T.pl.ψ (Ici 0) s * (g.rc T.xc s / (g.rc T.xc s + T.nodeRel 0 s 1))) •
        Frame.rotJ (T.nodeRel 0 s) -
        iteratedDerivWithin 1 T.xc (Ici 0) s) (Icc 0 τ) s := by
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr4 := g.four_le_r₀
  have hR1 := g.one_le_R₀
  obtain ⟨n, -, hτn⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT τ ⟨hτ0.le, hτ⟩
  obtain ⟨hD, hrun⟩ := hT.run (n + 1) (by omega)
  have hst : T.SteerAlongRun η (T.pl.t (n + 1 + 1)) := hrun.steering
  have h12 : T.pl.t (n + 1) < T.pl.t (n + 1 + 1) := hSF.t_strictMono (by omega)
  have hτ2 : τ < T.pl.t (n + 1 + 1) := hτn.trans h12
  have hfacts : ∀ s ∈ Ico 0 T.pl.Tstar, ‖T.xc s‖ ≤ g.r₀ / 2 ∧ ‖T.nodeRel 0 s‖ ≤ 1 / 4 ∧
      g.r₀ / 4 ≤ g.rc T.xc s + T.nodeRel 0 s 1 := by
    intro s hs
    have hxc : ‖T.xc s‖ ≤ g.r₀ / 2 := by
      have h := ((node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT).2 s hs).1
      linarith [g.r₀_pos]
    obtain ⟨m, -, hsm⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT s hs
    have hd := ((hT.state (m + 1) (by omega)).2).Lnode0.dist s ⟨hs.1, hsm.le⟩
    obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle 1 le_rfl
    obtain ⟨h100, -, -, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    have hβ0 : 0 < (T.pl.P 1).β := (T.pl.P 1).β_pos
    have hβle : (T.pl.P 1).β ≤ 1 / 80 := (T.pl.P 1).β_le
    have hN0 : 0 < T.pl.N 1 := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hN1 : 1 ≤ T.pl.N 1 := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hsmall : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ 1 / 8 := by
      change T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * (T.pl.P 1).gauge (Cg (T.pl.P 1).β) ≤ 1 / 8
      have h1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * (T.pl.P 1).gauge (Cg (T.pl.P 1).β) ≤
          T.pl.N 1 ^ (-(1 : ℝ)) := by
        calc _ ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.N 1 ^ ((T.pl.P 1).β / 4) :=
              mul_le_mul_of_nonneg_left hgauge (Real.rpow_nonneg hN0.le _)
          _ = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β + (T.pl.P 1).β / 4) := by rw [← Real.rpow_add hN0]
          _ ≤ T.pl.N 1 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h2 : T.pl.N 1 ^ (-(1 : ℝ)) ≤ 1 / 8 := by
        rw [Real.rpow_neg_one]
        have h8 : (8 : ℝ) ≤ T.pl.N 1 := by
          have := Real.add_one_le_exp (100 : ℝ)
          have hlog := h100
          have : Real.exp 100 ≤ T.pl.N 1 := by
            have := Real.exp_log hN0; rw [← this]; exact Real.exp_le_exp.2 hlog
          linarith
        rw [inv_le_comm₀ hN0 (by norm_num)]; linarith
      exact h1.trans h2
    have hnr : ‖T.nodeRel 0 s‖ ≤ 1 / 4 := by linarith
    have hrc : g.r₀ / 2 ≤ g.rc T.xc s := by
      have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
        have h := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at h
      change g.r₀ / 2 ≤ g.rad (T.xc s)
      rw [show g.rad (T.xc s) = g.r₀ + T.xc s 1 from rfl]
      have := neg_abs_le (T.xc s 1); linarith
    have hn1 : |T.nodeRel 0 s 1| ≤ 1 / 4 := by
      have h := PiLp.norm_apply_le (T.nodeRel 0 s) 1; rw [Real.norm_eq_abs] at h; exact h.trans hnr
    exact ⟨hxc, hnr, by have := neg_abs_le (T.nodeRel 0 s 1); linarith⟩
  have hψs : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 τ) := hrun.smooth.mono (Icc_subset_Icc le_rfl hτ2.le)
  refine ⟨hfacts, hψs, fun s hs ↦ ?_⟩
  have hsT : s ∈ Ico 0 T.pl.Tstar := ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩
  obtain ⟨hxc, hnr, _⟩ := hfacts s hsT
  have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hSF.t_zero
  have hN : HasDerivWithinAt (T.node 0) (T.Vlt 0 s (T.nodeRel 0 s)) (Icc 0 τ) s := by
    have h := hrun.nodeKin.nodes 0 (by omega) s ⟨by rw [htIn0]; exact hs.1, hs.2.trans hτ2.le⟩ hs.1
    exact h.mono (by rw [htIn0]; exact Icc_subset_Icc le_rfl hτ2.le)
  have hτ' : τ < (τ + T.pl.Tstar) / 2 := by linarith
  have hτ'T : (τ + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith
  have hxcS : ContDiffOn ℝ ∞ T.xc (Icc 0 ((τ + T.pl.Tstar) / 2)) := hΘ.xc.mono fun u hu ↦
      ⟨hu.1, lt_of_le_of_lt hu.2 hτ'T⟩
  have hX : HasDerivWithinAt T.xc (iteratedDerivWithin 1 T.xc (Ici 0) s) (Icc 0 τ) s := by
    have hd : DifferentiableWithinAt ℝ T.xc (Icc 0 τ) s :=
      ((hxcS.mono (Icc_subset_Icc le_rfl hτ'.le)).differentiableOn (by simp)) s hs
    have h := hd.hasDerivWithinAt
    rw [← forceRows_ring_succ_aux_b_icc_ici T.xc τ _ hτ0 hτ' hxcS 1 s hs, iteratedDerivWithin_one]
    exact h
  have hR : HasDerivWithinAt (T.nodeRel 0) (T.Vlt 0 s (T.nodeRel 0 s) -
      iteratedDerivWithin 1 T.xc (Ici 0) s) (Icc 0 τ) s := by
    have := hN.sub hX
    exact this
  have hV : T.Vlt 0 s (T.nodeRel 0 s) =
      (deriv T.pl.ψ s * (g.rc T.xc s / (g.rc T.xc s + T.nodeRel 0 s 1))) •
      Frame.rotJ (T.nodeRel 0 s) := by
    have hst1 := (hst.2 s ⟨hs.1, hs.2.trans hτ2.le⟩).1
    change T.vStS s (T.nodeRel 0 s) + ∑ i ∈ Finset.range 0, T.pl.uL i s (T.nodeRel 0 s) = _
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    change T.vSt s (T.xc s + T.nodeRel 0 s) = _
    rw [hst1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hst.1 T.xc T.pl.ψ s hxc).1 _ (by linarith)
  have hval : T.Vlt 0 s (T.nodeRel 0 s) =
      (iteratedDerivWithin 1 T.pl.ψ (Ici 0) s * (g.rc T.xc s / (g.rc T.xc s + T.nodeRel 0 s 1))) •
        Frame.rotJ (T.nodeRel 0 s) := by
    rw [hV]
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · have hn0 : T.nodeRel 0 s = 0 := by
        rw [← h0]; change T.node 0 0 - T.xc 0 = 0
        rw [((hT.state 1 le_rfl).1).node_base, ((hT.state 1 le_rfl).1).xc_zero, sub_zero]
      have hJ0 : Frame.rotJ (0 : R2) = 0 := by ext i; fin_cases i <;> simp [Frame.rotJ]
      rw [hn0, hJ0, smul_zero, smul_zero]
    · have hd : DifferentiableAt ℝ T.pl.ψ s :=
        ((hrun.smooth.differentiableOn (by simp)) s ⟨hs.1, hs.2.trans hτ2.le⟩).differentiableAt
          (Icc_mem_nhds hpos (lt_of_le_of_lt hs.2 hτ2))
      rw [iteratedDerivWithin_one, hd.derivWithin ((uniqueDiffOn_Ici 0) s hs.1)]
  rw [hval] at hR
  exact hR

/-- `ψ'`, `xc'`, the base relative node position and the base node are smooth on `[0, τ]`. -/
private theorem timeRegR_zero_aux_node0_smooth (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.pl.Tstar) :
    ContDiffOn ℝ ∞ (fun s ↦ iteratedDerivWithin 1 T.pl.ψ (Ici 0) s) (Icc 0 τ) ∧
    ContDiffOn ℝ ∞ (fun s ↦ iteratedDerivWithin 1 T.xc (Ici 0) s) (Icc 0 τ) ∧
    ContDiffOn ℝ ∞ (T.nodeRel 0) (Icc 0 τ) ∧ ContDiffOn ℝ ∞ (T.node 0) (Icc 0 τ) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hτ1 : τ < (τ + T.pl.Tstar) / 2 := by linarith
  have hτ1T : (τ + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith
  obtain ⟨hfacts, hψ1, _⟩ :=
    timeRegR_zero_aux_node0_ode NStar Cr Cg K hK χ₀ hχ η T hT hΘ ((τ + T.pl.Tstar) / 2)
        (by linarith) hτ1T
  obtain ⟨-, -, hode⟩ := timeRegR_zero_aux_node0_ode NStar Cr Cg K hK χ₀ hχ η T hT hΘ τ hτ0 hτ
  have hU := uniqueDiffOn_Icc hτ0
  have hxc1 : ContDiffOn ℝ ∞ T.xc (Icc 0 ((τ + T.pl.Tstar) / 2)) := hΘ.xc.mono fun u hu ↦
      ⟨hu.1, lt_of_le_of_lt hu.2 hτ1T⟩
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 τ) := hxc1.mono (Icc_subset_Icc le_rfl hτ1.le)
  have hψd : ContDiffOn ℝ ∞ (fun s ↦ iteratedDerivWithin 1 T.pl.ψ (Ici 0) s) (Icc 0 τ) := by
    have h := ((hψ1.mono (Icc_subset_Icc le_rfl hτ1.le)).derivWithin hU (m := ∞) (by simp))
    refine h.congr fun s hs ↦ ?_
    rw [← forceRows_ring_succ_aux_b_icc_ici T.pl.ψ τ _ hτ0 hτ1 hψ1 1 s hs, iteratedDerivWithin_one]
  have hxcd : ContDiffOn ℝ ∞ (fun s ↦ iteratedDerivWithin 1 T.xc (Ici 0) s) (Icc 0 τ) := by
    have h := (hxc.derivWithin hU (m := ∞) (by simp))
    refine h.congr fun s hs ↦ ?_
    rw [← forceRows_ring_succ_aux_b_icc_ici T.xc τ _ hτ0 hτ1 hxc1 1 s hs, iteratedDerivWithin_one]
  have hrc : ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s) (Icc 0 τ) := by
    change ContDiffOn ℝ ∞ (fun s ↦ g.rad (T.xc s)) (Icc 0 τ)
    have : (fun s ↦ g.rad (T.xc s)) = fun s ↦ g.r₀ + T.xc s 1 := by funext s; rfl
    rw [this]
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc)
  have hJ : ContDiff ℝ ∞ (Frame.rotJ : R2 → R2) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun x : R2 ↦ (Frame.rotJ x) 0)
      have : (fun x : R2 ↦ (Frame.rotJ x) 0) = fun x ↦ -(x 1) := by funext x; simp [Frame.rotJ]
      rw [this]; exact ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).neg
    · change ContDiff ℝ ∞ (fun x : R2 ↦ (Frame.rotJ x) 1)
      have : (fun x : R2 ↦ (Frame.rotJ x) 1) = fun x ↦ x 0 := by funext x; simp [Frame.rotJ]
      rw [this]; exact (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  obtain ⟨n, -, hτn⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT τ ⟨hτ0.le, hτ⟩
  obtain ⟨hD, hrun⟩ := hT.run (n + 1) (by omega)
  have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hSF.t_zero
  have h12 : T.pl.t (n + 1) < T.pl.t (n + 1 + 1) := hSF.t_strictMono (by omega)
  have hC1 : ContDiffOn ℝ 1 (T.node 0) (Icc 0 τ) := by
    have h := hrun.nodeKin.nodes_C1 0 (by omega)
    rw [htIn0] at h
    exact h.mono (Icc_subset_Icc le_rfl (hτn.trans h12).le)
  have hden : ∀ s ∈ Icc 0 τ, g.rc T.xc s + T.nodeRel 0 s 1 ≠ 0 := fun s hs ↦ by
    have := (hfacts s ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩).2.2; linarith [g.four_le_r₀]
  have hstep : ∀ N : ℕ, ContDiffOn ℝ N (T.nodeRel 0) (Icc 0 τ) := by
    intro N
    induction N with
    | zero =>
        exact ((hC1.sub (hxc.of_le (by exact_mod_cast le_top))).of_le (by norm_num)).congr
         fun s _ ↦ rfl
    | succ N ih =>
      have hdiff : DifferentiableOn ℝ (T.nodeRel 0) (Icc 0 τ) :=
        fun s hs ↦ (hode s hs).differentiableWithinAt
      have e : ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 := by norm_cast
      rw [e]
      refine (contDiffOn_succ_iff_derivWithin hU).2 ⟨hdiff, fun h ↦ absurd h (by norm_cast), ?_⟩
      have hn1 : ContDiffOn ℝ N (fun s ↦ T.nodeRel 0 s 1) (Icc 0 τ) :=
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn ih
      have hq : ContDiffOn ℝ N (fun s ↦ g.rc T.xc s / (g.rc T.xc s + T.nodeRel 0 s 1)) (Icc 0 τ) :=
        (hrc.of_le (by exact_mod_cast le_top)).div
          ((hrc.of_le (by exact_mod_cast le_top)).add hn1) hden
      have hrhs : ContDiffOn ℝ N (fun s ↦
          (iteratedDerivWithin 1 T.pl.ψ (Ici 0) s *
            (g.rc T.xc s / (g.rc T.xc s + T.nodeRel 0 s 1))) •
          Frame.rotJ (T.nodeRel 0 s) - iteratedDerivWithin 1 T.xc (Ici 0) s) (Icc 0 τ) :=
        (((hψd.of_le (by exact_mod_cast le_top)).mul hq).smul
          ((hJ.of_le (by exact_mod_cast le_top)).comp_contDiffOn ih)).sub
          (hxcd.of_le (by exact_mod_cast le_top))
      exact hrhs.congr fun s hs ↦ (hode s hs).derivWithin (hU s hs)
  have hrel : ContDiffOn ℝ ∞ (T.nodeRel 0) (Icc 0 τ) := contDiffOn_infty.2 hstep
  refine ⟨hψd, hxcd, hrel, ?_⟩
  have : T.node 0 = fun s ↦ T.nodeRel 0 s + T.xc s := by
    funext s; exact (sub_add_cancel (T.node 0 s) (T.xc s)).symm
  rw [this]; exact hrel.add hxc

/-- The base node has bounded derivatives up to order `j + 2`, from the rows of `ψ` and `xc`. -/
theorem timeRegR_zero_aux_node0_deriv_bound (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hctrl : ∀ j' ≤ j + 2, ∃ Ψ : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ)
    (hxcRows : ∀ j' ≤ j + 2, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X) :
    ∀ j' ≤ j + 2, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' (T.node 0) (Ici (T.pl.tIn 0)) t‖ ≤ C := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr4 := g.four_le_r₀
  have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hSF.t_zero
  obtain ⟨Ψ, _, hΨ⟩ : ∃ Ψ : ℝ, 0 ≤ Ψ ∧ ∀ i ≤ j + 2, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin i T.pl.ψ (Ici 0) t| ≤ Ψ := by
    have h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
        (i ≤ j + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin i T.pl.ψ (Ici 0) t| ≤ C) := by
      intro i
      by_cases hi : i ≤ j + 2
      · obtain ⟨C, hC⟩ := hctrl i hi
        exact ⟨max C 0, le_max_right _ _, fun _ t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
    choose C hC0 hC using h
    refine ⟨∑ i ∈ Finset.range (j + 3), C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i hi t ht ↦
        (hC i hi t ht).trans ?_⟩
    exact Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_range.2 (by omega))
  obtain ⟨X, _, hX⟩ : ∃ X : ℝ, 0 ≤ X ∧ ∀ i ≤ j + 2, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin i T.xc (Ici 0) t‖ ≤ X := by
    have h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
        (i ≤ j + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin i T.xc (Ici 0) t‖ ≤ C) := by
      intro i
      by_cases hi : i ≤ j + 2
      · obtain ⟨C, hC⟩ := hxcRows i hi
        exact ⟨max C 0, le_max_right _ _, fun _ t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
    choose C hC0 hC using h
    refine ⟨∑ i ∈ Finset.range (j + 3), C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i hi t ht ↦
        (hC i hi t ht).trans ?_⟩
    exact Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_range.2 (by omega))
  have hW : Kit.Weight.SubMult 1 (fun _ : ℕ ↦ (1 : ℝ)) := ⟨fun _ ↦ one_pos, fun _ _ ↦ by norm_num⟩
  have hinputs : ∀ τ, 0 < τ → τ < T.pl.Tstar → ∀ q ≤ j + 1,
      Kit.Weight.Bdd Ψ (fun _ ↦ (1 : ℝ)) q (fun s ↦
        iteratedDerivWithin 1 T.pl.ψ (Ici 0) s) (Icc 0 τ) ∧
      (∀ c : Fin 2, Kit.Weight.Bdd X (fun _ ↦ (1 : ℝ)) q (fun s ↦
        (iteratedDerivWithin 1 T.xc (Ici 0) s) c) (Icc 0 τ)) ∧
      Kit.Weight.Bdd (g.r₀ + X) (fun _ ↦ (1 : ℝ)) q (fun s ↦ g.rc T.xc s) (Icc 0 τ) := by
    intro τ hτ0 hτ q hq
    have hτ1 : τ < (τ + T.pl.Tstar) / 2 := by linarith
    have hτ1T : (τ + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith
    obtain ⟨-, hψ1, -⟩ := timeRegR_zero_aux_node0_ode NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        ((τ + T.pl.Tstar) / 2) (by linarith) hτ1T
    have hxc1 : ContDiffOn ℝ ∞ T.xc (Icc 0 ((τ + T.pl.Tstar) / 2)) := hΘ.xc.mono fun u hu ↦
        ⟨hu.1, lt_of_le_of_lt hu.2 hτ1T⟩
    have hU := uniqueDiffOn_Icc hτ0
    have hsT : ∀ s ∈ Icc (0 : ℝ) τ, s ∈ Ico 0 T.pl.Tstar :=
      fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩
    refine ⟨fun m hm s hs ↦ ?_, fun c m hm s hs ↦ ?_, fun m hm s hs ↦ ?_⟩
    · have heq : EqOn (fun s ↦ iteratedDerivWithin 1 T.pl.ψ (Ici 0) s)
          (derivWithin T.pl.ψ (Icc 0 τ)) (Icc 0 τ) := fun u hu ↦ by
        change iteratedDerivWithin 1 T.pl.ψ (Ici 0) u = _
        rw [← forceRows_ring_succ_aux_b_icc_ici T.pl.ψ τ _ hτ0 hτ1 hψ1 1 u hu,
            iteratedDerivWithin_one]
      rw [iteratedDerivWithin_congr heq hs, ← iteratedDerivWithin_succ',
          forceRows_ring_succ_aux_b_icc_ici T.pl.ψ τ _ hτ0 hτ1 hψ1 _ s hs, mul_one]
      exact hΨ (m + 1) (by omega) s (hsT s hs)
    · have heq : EqOn (fun s ↦ (iteratedDerivWithin 1 T.xc (Ici 0) s) c)
          (derivWithin (fun u ↦ T.xc u c) (Icc 0 τ)) (Icc 0 τ) :=
        fun u hu ↦ by
          change (iteratedDerivWithin 1 T.xc (Ici 0) u) c =
              derivWithin (fun u ↦ T.xc u c) (Icc 0 τ) u
          rw [← iteratedDerivWithin_one,
              (fanBridge_conjFactor_rows_s_tr_4_aux_comp T.xc hτ0
                (hxc1.mono (Icc_subset_Icc le_rfl hτ1.le)) c 1 u hu).1,
            forceRows_ring_succ_aux_b_icc_ici T.xc τ _ hτ0 hτ1 hxc1 1 u hu]
      rw [iteratedDerivWithin_congr heq hs, ← iteratedDerivWithin_succ', mul_one]
      refine (fanBridge_conjFactor_rows_s_tr_4_aux_comp T.xc hτ0
          (hxc1.mono (Icc_subset_Icc le_rfl hτ1.le)) c (m + 1) s hs).2.trans ?_
      rw [forceRows_ring_succ_aux_b_icc_ici T.xc τ _ hτ0 hτ1 hxc1 _ s hs]
      exact hX (m + 1) (by omega) s (hsT s hs)
    · have hfun : (fun s ↦ g.rc T.xc s) = fun s ↦ g.r₀ + T.xc s 1 := by funext s; rfl
      rw [hfun, mul_one]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst hm0
        rw [iteratedDerivWithin_zero]
        have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
          have h := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at h
        have h2 := hX 0 (by omega) s (hsT s hs)
        rw [iteratedDerivWithin_zero] at h2
        have := abs_add_le g.r₀ (T.xc s 1)
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ g.r₀)] at this
        linarith
      · rw [iteratedDerivWithin_const_add hmpos]
        refine ((fanBridge_conjFactor_rows_s_tr_4_aux_comp T.xc hτ0
            (hxc1.mono (Icc_subset_Icc le_rfl hτ1.le)) 1 m s hs).2.trans ?_)
        rw [forceRows_ring_succ_aux_b_icc_ici T.xc τ _ hτ0 hτ1 hxc1 _ s hs]
        linarith [hX m (by omega) s (hsT s hs), g.r₀_pos]
  have key : ∀ q ≤ j + 2, ∃ R : ℝ, 1 / 4 ≤ R ∧ ∀ τ, 0 < τ → τ < T.pl.Tstar → ∀ c : Fin 2,
      Kit.Weight.Bdd R (fun _ ↦ (1 : ℝ)) q (fun s ↦ T.nodeRel 0 s c) (Icc 0 τ) := by
    intro q
    induction q with
    | zero =>
      intro _
      refine ⟨1 / 4, le_rfl, fun τ hτ0 hτ c m hm s hs ↦ ?_⟩
      obtain rfl : m = 0 := by omega
      obtain ⟨hfacts, -, -⟩ := timeRegR_zero_aux_node0_ode NStar Cr Cg K hK χ₀ hχ η T hT hΘ τ hτ0 hτ
      rw [iteratedDerivWithin_zero, mul_one]
      have h := PiLp.norm_apply_le (T.nodeRel 0 s) c
      rw [Real.norm_eq_abs] at h
      exact h.trans (hfacts s ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩).2.1
    | succ q ih =>
      intro hq
      obtain ⟨Rq, hRq, hB⟩ := ih (by omega)
      obtain ⟨Rinv, _, hinv⟩ :=
        SolutionConstruction.fan_weight_inv 1 ((g.r₀ + X) + Rq) (g.r₀ / 4) (by linarith) q
      obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G =
          2 ^ q * 1 * (2 ^ q * 1 * Ψ * (2 ^ q * 1 * (g.r₀ + X) * Rinv)) * (|(-1 : ℝ)| * Rq) +
          |(-1 : ℝ)| * X := ⟨_, rfl⟩
      refine ⟨max Rq G, hRq.trans (le_max_left _ _), fun τ hτ0 hτ c ↦ ?_⟩
      obtain ⟨hfacts, -, hode⟩ :=
        timeRegR_zero_aux_node0_ode NStar Cr Cg K hK χ₀ hχ η T hT hΘ τ hτ0 hτ
      obtain ⟨hψd, hxcd, hrel, -⟩ :=
        timeRegR_zero_aux_node0_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ τ hτ0 hτ
      obtain ⟨hBψ, hBxc, hBrc⟩ := hinputs τ hτ0 hτ q (by omega)
      have hsT : ∀ s ∈ Icc (0 : ℝ) τ, s ∈ Ico 0 T.pl.Tstar :=
        fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩
      have hnC : ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel 0 s c') (Icc 0 τ) := fun c' ↦
        (EuclideanSpace.proj (c' : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hrel
      have hrcC : ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s) (Icc 0 τ) := by
        have hfun : (fun s ↦ g.rc T.xc s) = fun s ↦ g.r₀ + T.xc s 1 := by funext s; rfl
        rw [hfun]
        exact contDiffOn_const.add
            ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hΘ.xc.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hτ⟩))
      have hdenC : ContDiffOn ℝ ∞ (fun s ↦ g.rc T.xc s + T.nodeRel 0 s 1) (Icc 0 τ) :=
        hrcC.add (hnC 1)
      have hden : ∀ s ∈ Icc 0 τ, g.r₀ / 4 ≤ |g.rc T.xc s + T.nodeRel 0 s 1| := fun s hs ↦
        (hfacts s (hsT s hs)).2.2.trans (le_abs_self _)
      have hinvC : ContDiffOn ℝ ∞ (fun s ↦ (g.rc T.xc s + T.nodeRel 0 s 1)⁻¹) (Icc 0 τ) :=
        hdenC.inv fun s hs ↦ by have := hden s hs; intro h0; rw [h0, abs_zero] at this; linarith
      have hxcdC : ContDiffOn ℝ ∞ (fun s ↦ (iteratedDerivWithin 1 T.xc (Ici 0) s) c) (Icc 0 τ) :=
        (EuclideanSpace.proj (c : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxcd
      have ofle : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc 0 τ) → ContDiffOn ℝ (q : ℕ) f (Icc 0 τ) :=
        fun h ↦ h.of_le (by exact_mod_cast le_top)
      have hBn : ∀ c' : Fin 2, Kit.Weight.Bdd Rq (fun _ ↦ (1 : ℝ)) q (fun s ↦ T.nodeRel 0 s c')
          (Icc 0 τ) := hB τ hτ0 hτ
      have hBden : Kit.Weight.Bdd ((g.r₀ + X) + Rq) (fun _ ↦ (1 : ℝ)) q (fun s ↦
          g.rc T.xc s + T.nodeRel 0 s 1) (Icc 0 τ) :=
        Kit.Weight.Bdd.add hτ0 (ofle hrcC) (ofle (hnC 1)) hBrc (hBn 1)
      have hBinv := hinv (fun _ ↦ (1 : ℝ)) hW le_rfl 0 τ hτ0 _ hdenC hden hBden
      have hBq : Kit.Weight.Bdd (2 ^ q * 1 * (g.r₀ + X) * Rinv) (fun _ ↦ (1 : ℝ)) q
          (fun s ↦ g.rc T.xc s * (g.rc T.xc s + T.nodeRel 0 s 1)⁻¹) (Icc 0 τ) :=
        Kit.Weight.Bdd.mul hτ0 hW (ofle hrcC) (ofle hinvC) hBrc hBinv
      have hB1 := Kit.Weight.Bdd.mul hτ0 hW (ofle hψd) (ofle (hrcC.mul hinvC)) hBψ hBq
      have hJc : ∃ f : ℝ → ℝ, (∀ s, (Frame.rotJ (T.nodeRel 0 s)) c = f s) ∧
          ContDiffOn ℝ ∞ f (Icc 0 τ) ∧
          Kit.Weight.Bdd (|(-1 : ℝ)| * Rq) (fun _ ↦ (1 : ℝ)) q f (Icc 0 τ) := by
        fin_cases c
        · refine ⟨fun s ↦ (-1) * T.nodeRel 0 s 1, fun s ↦ by
          simp [Frame.rotJ], (hnC 1).const_smul (-1 : ℝ) |>.congr
              (fun s _ ↦ by simp [smul_eq_mul]), ?_⟩
          exact Kit.Weight.Bdd.const_mul hτ0 (-1) (ofle (hnC 1)) (hBn 1)
        · refine ⟨fun s ↦ T.nodeRel 0 s 0, fun s ↦ by simp [Frame.rotJ], hnC 0, ?_⟩
          exact (hBn 0).mono le_rfl (by rw [abs_neg, abs_one, one_mul]) hW
      obtain ⟨f, hf, hfC, hBf⟩ := hJc
      have hB2 := Kit.Weight.Bdd.mul hτ0 hW (ofle ((hψd.mul (hrcC.mul hinvC)))) (ofle hfC) hB1 hBf
      have hB3 := Kit.Weight.Bdd.const_mul hτ0 (-1) (ofle hxcdC) (hBxc c)
      have hBrhs := Kit.Weight.Bdd.add hτ0 (ofle ((hψd.mul (hrcC.mul hinvC)).mul hfC))
          (ofle (hxcdC.const_smul (-1 : ℝ) |>.congr
        (fun s _ ↦ by simp [smul_eq_mul]))) hB2 hB3
      have hode_c : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦ T.nodeRel 0 u c)
          ((fun x ↦ iteratedDerivWithin 1 T.pl.ψ (Ici 0) x *
            (g.rc T.xc x * (g.rc T.xc x + T.nodeRel 0 x 1)⁻¹) * f x) s +
            (fun x ↦ -1 * (iteratedDerivWithin 1 T.xc (Ici 0) x) c) s) (Icc 0 τ) s := by
        intro s hs
        have h :=
          (EuclideanSpace.proj (c : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s
              (hode s hs)
        refine h.congr_deriv ?_
        change ((iteratedDerivWithin 1 T.pl.ψ (Ici 0) s *
            (g.rc T.xc s / (g.rc T.xc s + T.nodeRel 0 s 1))) • Frame.rotJ (T.nodeRel 0 s) -
          iteratedDerivWithin 1 T.xc (Ici 0) s) c = _
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hf s, div_eq_mul_inv]; ring
      have hP : Kit.Weight.Bdd (max Rq G) (fun _ ↦ (1 : ℝ)) q
          (fun s ↦
            (fun x ↦ iteratedDerivWithin 1 T.pl.ψ (Ici 0) x *
              (g.rc T.xc x * (g.rc T.xc x + T.nodeRel 0 x 1)⁻¹) * f x) s +
            (fun x ↦ -1 * (iteratedDerivWithin 1 T.xc (Ici 0) x) c) s) (Icc 0 τ) :=
        hBrhs.mono le_rfl (by rw [hGdef]; exact le_max_right _ _) hW
      exact Kit.Weight.Bdd.of_deriv hτ0 hode_c hP fun s hs ↦ by
        rw [mul_one]
        have h := PiLp.norm_apply_le (T.nodeRel 0 s) c
        rw [Real.norm_eq_abs] at h
        exact (h.trans (hfacts s (hsT s hs)).2.1).trans (hRq.trans (le_max_left _ _))
  obtain ⟨R, _, hBR⟩ := key (j + 2) le_rfl
  intro j' hj'
  refine ⟨R + R + X, fun t ht ↦ ?_⟩
  rw [htIn0]
  have hτ0 : 0 < (t + T.pl.Tstar) / 2 := by linarith [ht.1, ht.2]
  have htτ : t < (t + T.pl.Tstar) / 2 := by linarith [ht.2]
  have hτT : (t + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith [ht.2]
  set τ := (t + T.pl.Tstar) / 2
  have hτ2 : τ < (τ + T.pl.Tstar) / 2 := by linarith
  have hτ2T : (τ + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith
  obtain ⟨-, -, hrel2, hnode2⟩ :=
    timeRegR_zero_aux_node0_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ ((τ + T.pl.Tstar) / 2)
        (by linarith) hτ2T
  have hxc2 : ContDiffOn ℝ ∞ T.xc (Icc 0 ((τ + T.pl.Tstar) / 2)) := hΘ.xc.mono fun u hu ↦
      ⟨hu.1, lt_of_le_of_lt hu.2 hτ2T⟩
  have htI : t ∈ Icc 0 τ := ⟨ht.1, htτ.le⟩
  have hU := uniqueDiffOn_Icc hτ0
  rw [← forceRows_ring_succ_aux_b_icc_ici (T.node 0) τ _ hτ0 hτ2 hnode2 j' t htI]
  have hsplit : T.node 0 = T.nodeRel 0 + T.xc := by
    funext s; rw [Pi.add_apply]; exact (sub_add_cancel (T.node 0 s) (T.xc s)).symm
  have hrelτ := hrel2.mono (Icc_subset_Icc le_rfl hτ2.le)
  have hxcτ := hxc2.mono (Icc_subset_Icc le_rfl hτ2.le)
  rw [hsplit, iteratedDerivWithin_add htI hU ((hrelτ t htI).of_le (by exact_mod_cast le_top))
      ((hxcτ t htI).of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_le_abs_add_abs _).trans (add_le_add ?_ ?_)
    · rw [← (fanBridge_conjFactor_rows_s_tr_4_aux_comp (T.nodeRel 0) hτ0 hrelτ 0 j' t htI).1]
      have h := hBR τ hτ0 hτT 0 j' hj' t htI; rw [mul_one] at h; exact h
    · rw [← (fanBridge_conjFactor_rows_s_tr_4_aux_comp (T.nodeRel 0) hτ0 hrelτ 1 j' t htI).1]
      have h := hBR τ hτ0 hτT 1 j' hj' t htI; rw [mul_one] at h; exact h
  · rw [forceRows_ring_succ_aux_b_icc_ici T.xc τ _ hτ0 hτ2 hxc2 j' t htI]
    exact hX j' hj' t ht

end SolutionConstruction
end Ring
end EulerBlowup
