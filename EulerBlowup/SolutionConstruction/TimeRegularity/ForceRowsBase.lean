/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows

public import EulerBlowup.SolutionConstruction.TimeRegularity.ForceRowsBase.NodeComponent

/-!
# Rows of the base residual

The residual of the base layer has time rows at every order (`baseRes_rows_order`): each `C^k` norm
of the `j`-th time derivative of `fGamma / r` and of `fOmega` at level `0` is bounded on
`[0, Tstar)`. The designed base layer is the base layer translated to the node `xc t`
(`baseRes_rows_s_tr_3_aux_shape`), with uniform time rows of its swirl, vorticity and velocity and
of the background swirl `GamBar`. Before `t (n + 1)` the designed forces split into the steering
terms `fSteerPhi` and `rSt` plus the layer residuals of the first layers
(`forceSumRows_exist_s_tr_2_aux_total`). The rows of the normal node component and the supports and
smoothness of the designed fields are in
`EulerBlowup.SolutionConstruction.TimeRegularity.ForceRowsBase.NodeComponent`.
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

/-- Uniform time rows of the steering vorticity. -/
theorem forceRows_ring_succ_aux_b_urS (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (jm : ℕ)
    (hsteer : ∀ j' ≤ jm, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k)) :
    (∀ c : Fin 2, (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ T.vSt τ y c) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun τ y ↦ T.vSt τ y c) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k))) ∧
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (T.omSt) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.omSt) s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) := by
  obtain ⟨thr4, Kc, _, _⟩ := hΘ.nring
  have hJ := forceRows_ring_succ_aux_b_p_steerJoint NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  set Cs : ℕ → ℕ → ℝ := fun i k ↦ max (EsteerKinR g b η (PsiMax T) (XMax T) i k) 0
  have hCs0 : ∀ i, i ≤ jm → ∀ k, 0 ≤ Cs i k := fun _ _ _ ↦ le_max_right _ _
  have hCs : ∀ i, i ≤ jm → ∀ k, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj i T.omSt t) ≤ ENNReal.ofReal (Cs i k) ∧
      ∀ c : Fin 2, cnorm k (SolutionConstruction.Designed.dtj i (fun τ y ↦ T.vSt τ y c) t) ≤
        ENNReal.ofReal (Cs i k) := by
    intro i hi k t ht
    obtain ⟨h1, h4⟩ := hsteer i hi k t ht
    have hm : ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) i k) ≤ ENNReal.ofReal (Cs i k) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ⟨h1.trans hm, fun c ↦ (h4 c).trans hm⟩
  refine ⟨fun c ↦ ?_, ?_⟩
  · refine SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar jm _
        (fun τ₁ _ h1 ↦ (hJ τ₁ h1).1 c)
      ⟨fun i k ↦ if i ≤ jm then Cs i k else 0, fun i k ↦ ?_, fun i hi k t ht ↦ ?_⟩
    · change 0 ≤ (if i ≤ jm then Cs i k else 0)
      split_ifs with hi
      · exact hCs0 i hi k
      · exact le_rfl
    · have h := (hCs i hi k t ht).2 c; rw [cnorm_eq_cm24] at h; change _ ≤
          ENNReal.ofReal (if i ≤ jm then Cs i k else 0); rw [ite_eq_left hi]; exact h
  · refine SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar jm _
        (fun τ₁ _ h1 ↦ (hJ τ₁ h1).2)
      ⟨fun i k ↦ if i ≤ jm then Cs i k else 0, fun i k ↦ ?_, fun i hi k t ht ↦ ?_⟩
    · change 0 ≤ (if i ≤ jm then Cs i k else 0)
      split_ifs with hi
      · exact hCs0 i hi k
      · exact le_rfl
    · have h := (hCs i hi k t ht).1; rw [cnorm_eq_cm24] at h; change _ ≤
          ENNReal.ofReal (if i ≤ jm then Cs i k else 0); rw [ite_eq_left hi]; exact h

/-- The designed base layer is the base layer translated to the node `xc t`, and it vanishes outside
the disc of radius `ell0`. -/
private theorem baseRes_rows_s_tr_3_aux_shape (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    T.pl.tIn 0 = 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      (∀ y : R2, Designed.GamL T 0 t y = T.pl.θL 0 t (y - T.xc t) ∧ Designed.omL T 0 t y =
        T.pl.omL 0 t (y - T.xc t) ∧
        Designed.vL T 0 t y = T.pl.uL 0 t (y - T.xc t)) ∧
      (∀ y : R2, b.ell0 < ‖y‖ → Designed.GamL T 0 t y = 0 ∧ Designed.omL T 0 t y = 0 ∧
        Designed.vL T 0 t y = 0) := by
  have ht0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hT.base.t_zero
  refine ⟨ht0, fun t ht ↦ ?_⟩
  have hcut : ∀ y : R2, Designed.GamL T 0 t y = T.pl.θL 0 t (y - T.xc t) ∧ Designed.omL T 0 t y =
      T.pl.omL 0 t (y - T.xc t) ∧
      Designed.vL T 0 t y = T.pl.uL 0 t (y - T.xc t) := by
    intro y
    simp only [Designed.GamL, Designed.omL, Designed.vL, ht0, ite_eq_left ht, and_self]
  refine ⟨hcut, fun y hy ↦ ?_⟩
  have hℓ := b.ell0_pos
  have hF0van : ∀ y : R2, b.ell0 < ‖y‖ → Pr.f (b.ell0⁻¹ • y) = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have h1 := Pr.hf.smooth.support_subset hm
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hℓ),
      inv_mul_lt_iff₀ hℓ] at h1
    linarith
  obtain ⟨hθ0, hu0, hω0⟩ := hT.base.layer0 t ht
  beta_reduce at hθ0 hu0 hω0
  set Ψ0 : R2 → ℝ := fun y ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (y - T.xc t) + T.basePhaseOff t)) *
        Pr.f (b.ell0⁻¹ • y)
  have hΨvan : ∀ y : R2, b.ell0 < ‖y‖ → Ψ0 y = 0 := by grind
  have hpd := Evolution.pd_eq_zero_of_vanish hΨvan
  obtain ⟨h1, h2, h3⟩ := hcut y
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hθ0 y, hF0van y hy, mul_zero]
  · rw [h2, hω0 y]
    have h00 := Evolution.pd_eq_zero_of_vanish (hpd 0) 0 y hy
    have h11 := Evolution.pd_eq_zero_of_vanish (hpd 1) 1 y hy
    simp [opL, Ring3D.Lop, hpd 1 y hy, h00, h11]
  · rw [h3, hu0 y]
    ext i
    simp [vOfPsi, Ring3D.streamVel, perpGrad, hpd 0 y hy, hpd 1 y hy]

/-- A partial table sum of nonnegative entries is at most the full table sum. -/
private theorem baseRes_rows_s_tr_3_aux_tabsum (A : ℕ → ℕ → ℝ) (hA : ∀ p k, 0 ≤ A p k)
    (j kTop i k : ℕ)
    (hi : i ≤ j) (hk : k ≤ kTop) :
    ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q) ≤
      ∑ p ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (kTop + j + 1), A p k' := by
  calc ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q)
      ≤ ∑ p ∈ Finset.range (i + 1), ∑ k' ∈ Finset.range (kTop + j + 1), A p k' := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [show (∑ q ∈ Finset.range (i + 1), A p (k + q)) =
            ∑ k' ∈ (Finset.range (i + 1)).map (addLeftEmbedding k), A p k' by
          rw [Finset.sum_map]; rfl]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k' _ _ ↦ hA p k')
        intro k' hk'
        rw [Finset.mem_map] at hk'
        obtain ⟨q, hq, rfl⟩ := hk'
        simp only [Finset.mem_range, addLeftEmbedding_apply] at hq ⊢
        omega
    _ ≤ ∑ p ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (kTop + j + 1), A p k' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          (fun p _ _ ↦ Finset.sum_nonneg fun k' _ ↦ hA p k')

/-- Uniform time rows of the designed base swirl, vorticity and velocity, the velocity on the disc
of radius `r₀/4`. -/
private theorem baseRes_rows_s_tr_3_aux_transport (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) (j kTop : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i ≤ j, ∀ k ≤ kTop,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i (Designed.GamL T 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i (Designed.omL T 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ c : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) (g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj i (fun τ y ↦ Designed.vL T 0 τ y c) t) ≤
          ENNReal.ofReal C := by
  have R := hreg j
  obtain ⟨ht00, hshape⟩ := baseRes_rows_s_tr_3_aux_shape NStar Cr Cg T hT
  obtain ⟨-, hnear⟩ := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  have hr0 := g.r₀_pos
  set Cb : ℕ → ℕ → ℝ := fun j' k ↦ CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k
  have hCb0 : ∀ j', j' ≤ j + 1 → ∀ k, 0 ≤ Cb j' k :=
    fun j' _ k ↦ CbaseRT_nonneg Pr g b κc T (PsiMax T) (XMax T) j' k
  have hCb : ∀ j', j' ≤ j + 1 → ∀ k, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (Cb j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (Cb j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (Cb j' k) :=
    fun j' hj' k ↦ R.base j' hj' k
  set Cn : ℕ → ℝ := fun j' ↦ XBar T j'
  have hCn : ∀ j', 1 ≤ j' → j' ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ Cn j' :=
    fun j' hj1 hj' ↦ R.node j' hj1 hj'
  set A : ℕ → ℕ → ℝ := fun p k ↦ if p ≤ j then Cb p k else 0 with hAdef
  have hA0 : ∀ p k, 0 ≤ A p k := by grind
  set Atot : ℝ := ∑ p ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range (kTop + j + 1), A p k'
  have hAtot0 : 0 ≤ Atot := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k' _ ↦ hA0 p k'
  set Na : ℝ := ∑ l ∈ Finset.range (j + 2), |Cn l|
  have hNa0 : 0 ≤ Na := Finset.sum_nonneg fun l _ ↦ abs_nonneg _
  obtain ⟨C₁, hC₁0, hC₁⟩ := rowTransport_ring j kTop
  obtain ⟨C₂, hC₂0, hC₂⟩ := rowTransportOn_ring j kTop
  refine ⟨(C₁ + C₂) * Atot * (1 + Na) ^ j, by positivity, ?_⟩
  intro t ht i hi k hk
  set τ : ℝ := (t + T.pl.Tstar) / 2 with hτdef
  set T₂ : ℝ := (τ + T.pl.Tstar) / 2 with hT₂def
  have htτ : t < τ := by rw [hτdef]; linarith [ht.2]
  have hτT : τ < T.pl.Tstar := by rw [hτdef]; linarith [ht.2]
  have hτ0 : 0 < τ := lt_of_le_of_lt ht.1 htτ
  have hτT₂ : τ < T₂ := by rw [hT₂def]; linarith
  have hT₂T : T₂ < T.pl.Tstar := by rw [hT₂def]; linarith
  have hT₂0 : 0 < T₂ := hτ0.trans hτT₂
  have htI : t ∈ Icc 0 τ := ⟨ht.1, htτ.le⟩
  obtain ⟨hjθ, hjω, hju⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT T₂ hT₂0 hT₂T
  have hsub2 : Icc (0 : ℝ) τ ×ˢ (univ : Set R2) ⊆ Icc 0 T₂ ×ˢ univ :=
    prod_mono (Icc_subset_Icc le_rfl hτT₂.le) subset_rfl
  have hxc2 : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂) := R.node_smooth.mono fun s hs ↦
      ⟨hs.1, lt_of_le_of_lt hs.2 hT₂T⟩
  have hα2 : ContDiffOn ℝ ∞ (fun s ↦ -T.xc s) (Icc 0 T₂) := hxc2.neg
  have hα : ContDiffOn ℝ ∞ (fun s ↦ -T.xc s) (Icc 0 τ) := hα2.mono (Icc_subset_Icc le_rfl hτT₂.le)
  have hNa : ∀ l, 1 ≤ l → l ≤ j →
      ∀ s ∈ Icc 0 τ, ‖iteratedDerivWithin l (fun s ↦ -T.xc s) (Icc 0 τ) s‖ ≤ Na := by
    intro l hl1 hlj s hs
    rw [iteratedDerivWithin_fun_neg, norm_neg,
        forceRows_ring_succ_aux_b_icc_ici T.xc τ T₂ hτ0 hτT₂ hxc2 l s hs]
    have h1 := hCn l hl1 (by omega) s ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩
    exact (h1.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun l ↦ |Cn l|) (fun l _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
  have hcompθ : ∀ (F : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ) →
      ∀ x : R2,
      ContDiffOn ℝ ∞ (fun s ↦ F s (x + -T.xc s)) (Icc 0 T₂) := by
    intro F hF x
    have hγ : ContDiffOn ℝ ∞ (fun s ↦ (s, x + -T.xc s)) (Icc 0 T₂) :=
      contDiffOn_id.prodMk (contDiffOn_const.add hα2)
    exact hF.comp hγ fun s hs ↦ ⟨hs, mem_univ _⟩
  have htab := baseRes_rows_s_tr_3_aux_tabsum A hA0 j kTop i k hi hk
  have hpow : (1 + Na) ^ i ≤ (1 + Na) ^ j := pow_le_pow_right₀ (by linarith) hi
  have hfin : ∀ {C' : ℝ}, 0 ≤ C' → C' ≤ C₁ + C₂ →
      C' * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q)) * (1 + Na) ^ i ≤
        (C₁ + C₂) * Atot * (1 + Na) ^ j := by
    intro C' _ hC'
    have h0 : 0 ≤ ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q) :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 p (k + q)
    have h1 : 0 ≤ (1 + Na) ^ i := by positivity
    calc C' * (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q)) * (1 + Na) ^ i
        ≤ (C₁ + C₂) * Atot * (1 + Na) ^ i := by gcongr
      _ ≤ (C₁ + C₂) * Atot * (1 + Na) ^ j := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hscalar : ∀ (F : ℝ → R2 → ℝ) (G : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ) →
      (∀ s, 0 ≤ s → ∀ y, G s y = F s (y - T.xc s)) →
      (∀ p ≤ j, ∀ k', ∀ s ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm k' (SolutionConstruction.Designed.dtj p (fun τ' y ↦
          if T.pl.tIn 0 ≤ τ' then F τ' y else 0) s) ≤
          ENNReal.ofReal (Cb p k')) →
      Analysis.cnorm k (SolutionConstruction.Designed.dtj i G t) ≤
        ENNReal.ofReal ((C₁ + C₂) * Atot * (1 + Na) ^ j) := by
    intro F G hF hG hrows
    have hrowsI : ∀ p ≤ j, ∀ k' ≤ kTop + j, ∀ s ∈ Icc 0 τ,
        Analysis.cnorm k' (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc 0 τ) s) ≤
          ENNReal.ofReal (A p k') := by
      intro p hp k' _ s hs
      have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc 0 τ) s) =
          SolutionConstruction.Designed.dtj p (fun τ' y ↦
            if T.pl.tIn 0 ≤ τ' then F τ' y else 0) s := by
        funext x
        have hslice : ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc 0 T₂) :=
          hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
        rw [SolutionConstruction.Designed.dtj,
            forceRows_ring_succ_aux_b_icc_ici _ τ T₂ hτ0 hτT₂ hslice p s hs]
        apply iteratedDerivWithin_congr (s := Ici 0) _ hs.1
        intro s' hs'
        have hs'0 : (0 : ℝ) ≤ s' := hs'
        simp only [ht00, ite_eq_left hs'0]
      rw [e, hAdef]; simp only [ite_eq_left hp]
      exact hrows p hp k' s ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩
    have h := hC₁ hτ0 F (fun s ↦ -T.xc s) (hF.mono hsub2) hα A hA0 hrowsI Na hNa0 hNa
        i hi k hk t htI
    have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s (x + -T.xc s)) (Icc 0 τ) t) =
        SolutionConstruction.Designed.dtj i G t := by
      funext x
      rw [SolutionConstruction.Designed.dtj, forceRows_ring_succ_aux_b_icc_ici _ τ T₂ hτ0 hτT₂
          (hcompθ F hF x) i t htI]
      apply iteratedDerivWithin_congr (s := Ici 0) _ ht.1
      intro s' hs'
      have hs'0 : (0 : ℝ) ≤ s' := hs'
      change F s' (x + -T.xc s') = G s' x
      rw [hG s' hs'0 x, ← sub_eq_add_neg]
    rw [← e]
    exact h.trans (ENNReal.ofReal_le_ofReal (hfin hC₁0 (by linarith)))
  refine ⟨hscalar (fun s y ↦ T.pl.θL 0 s y) (Designed.GamL T 0) hjθ (fun s hs y ↦
      ((hshape s hs).1 y).1)
      (fun p hp k' s hs ↦ (hCb p (hp.trans (Nat.le_succ _)) k' s hs).1),
    hscalar (fun s y ↦ T.pl.omL 0 s y) (Designed.omL T 0) hjω (fun s hs y ↦ ((hshape s hs).1 y).2.1)
      (fun p hp k' s hs ↦ (hCb p (hp.trans (Nat.le_succ _)) k' s hs).2.1), fun c ↦ ?_⟩
  set V : Set R2 := Metric.ball (0 : R2) (g.r₀ / 2) with hVdef
  set W : Set R2 := Metric.ball (0 : R2) (g.r₀ / 4) with hWdef
  have hVo : IsOpen V := Metric.isOpen_ball
  have hWo : IsOpen W := Metric.isOpen_ball
  have hWV' : ∀ s ∈ Ico 0 T.pl.Tstar, ∀ x ∈ W, x + -T.xc s ∈ V := by
    intro s hs x hx
    rw [hWdef, Metric.mem_ball, dist_zero_right] at hx
    rw [hVdef, Metric.mem_ball, dist_zero_right]
    have h1 := (hnear s hs).1
    calc ‖x + -T.xc s‖ ≤ ‖x‖ + ‖-T.xc s‖ := norm_add_le _ _
      _ < g.r₀ / 4 + 1e-7 * g.r₀ := by rw [norm_neg]; linarith
      _ < g.r₀ / 2 := by linarith
  have hWV : ∀ s ∈ Icc 0 τ, ∀ x ∈ W, x + -T.xc s ∈ V :=
    fun s hs ↦ hWV' s ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩
  have hVhalf : V ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [hVdef, Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
    change -(3 * g.r₀ / 4) < x 1
    have := (abs_le.mp (h1.trans hx.le)).1; linarith
  have hVN : ∀ s ∈ Ico 0 T.pl.Tstar, V ⊆ Layer.halfPlaneN g (T.xc s) ∩
      Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro s hs x hx
    refine ⟨?_, hVhalf hx⟩
    rw [hVdef, Metric.mem_ball, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
    have h2 : |T.xc s 1| ≤ ‖T.xc s‖ := by simpa using PiLp.norm_apply_le (T.xc s) 1
    have h3 := (hnear s hs).1
    change 0 < g.rad (T.xc s + x)
    change 0 < g.r₀ + (T.xc s + x) 1
    rw [PiLp.add_apply]
    have := (abs_le.mp (h1.trans hx.le)).1; have := (abs_le.mp (h2.trans h3)).1
    nlinarith
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL 0 z.1 z.2 c) (Icc 0 τ ×ˢ V) :=
    (hju c).mono (prod_mono (Icc_subset_Icc le_rfl hτT₂.le) hVhalf)
  have hF2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL 0 z.1 z.2 c) (Icc 0 T₂ ×ˢ V) :=
    (hju c).mono (prod_mono subset_rfl hVhalf)
  have hrowsI : ∀ p ≤ j, ∀ k' ≤ kTop + j, ∀ s ∈ Icc 0 τ,
      Analysis.cnormOn V k' (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL 0 s x c) (Icc 0 τ) s) ≤
        ENNReal.ofReal (A p k') := by
    intro p hp k' _ s hs
    have hsT : s ∈ Ico 0 T.pl.Tstar := ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩
    have e : ∀ x ∈ V, iteratedDerivWithin p (fun s ↦ T.pl.uL 0 s x c) (Icc 0 τ) s =
        SolutionConstruction.Designed.dtj p (fun τ' y ↦
          if T.pl.tIn 0 ≤ τ' then T.pl.uL 0 τ' y c else 0) s x := by
      intro x hx
      have hslice : ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s x c) (Icc 0 T₂) :=
        hF2.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, hx⟩
      rw [SolutionConstruction.Designed.dtj,
          forceRows_ring_succ_aux_b_icc_ici _ τ T₂ hτ0 hτT₂ hslice p s hs]
      apply iteratedDerivWithin_congr (s := Ici 0) _ hs.1
      intro s' hs'
      have hs'0 : (0 : ℝ) ≤ s' := hs'
      simp only [ht00, ite_eq_left hs'0]
    rw [Evolution.cnormOn_congr hVo e, hAdef]; simp only [ite_eq_left hp]
    exact (Analysis.cnormOn_mono_set (hVN s hsT) k' _).trans
        ((hCb p (hp.trans (Nat.le_succ _)) k' s hsT).2.2 c)
  have h := hC₂ hτ0 (fun s x ↦ T.pl.uL 0 s x c) (fun s ↦ -T.xc s) V W hVo hWo hWV hF hα A hA0 hrowsI
      Na hNa0 hNa i hi k hk
    t htI
  have e : ∀ x ∈ W, iteratedDerivWithin i (fun s ↦ T.pl.uL 0 s (x + -T.xc s) c) (Icc 0 τ) t =
      SolutionConstruction.Designed.dtj i (fun τ' y ↦ Designed.vL T 0 τ' y c) t x := by
    intro x hx
    have hγ : ContDiffOn ℝ ∞ (fun s ↦ (s, x + -T.xc s)) (Icc 0 T₂) :=
      contDiffOn_id.prodMk (contDiffOn_const.add hα2)
    have hslice : ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s (x + -T.xc s) c) (Icc 0 T₂) :=
      hF2.comp hγ fun s hs ↦ ⟨hs, hWV' s ⟨hs.1, lt_of_le_of_lt hs.2 hT₂T⟩ x hx⟩
    rw [SolutionConstruction.Designed.dtj,
        forceRows_ring_succ_aux_b_icc_ici _ τ T₂ hτ0 hτT₂ hslice i t htI]
    apply iteratedDerivWithin_congr (s := Ici 0) _ ht.1
    intro s' hs'
    have hs'0 : (0 : ℝ) ≤ s' := hs'
    change T.pl.uL 0 s' (x + -T.xc s') c = Designed.vL T 0 s' x c
    rw [((hshape s' hs'0).1 x).2.2, ← sub_eq_add_neg]
  rw [← Evolution.cnormOn_congr hWo e]
  exact h.trans (ENNReal.ofReal_le_ofReal (hfin hC₂0 (by linarith)))

/-- The designed base swirl, vorticity and velocity are smooth on every `[0, τ₁]` with
`τ₁ < Tstar`. -/
private theorem baseRes_rows_order_s_tr_3_aux_jointG (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) :
    ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Designed.GamL T 0) ∧
      Layer.EnvSmooth (Icc 0 τ₁) (Designed.omL T 0) ∧
      ∀ c : Fin 2, Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ Designed.vL T 0 τ y c) := by
  intro τ₁ h0 h1
  obtain ⟨_, hshape⟩ := baseRes_rows_s_tr_3_aux_shape NStar Cr Cg T hT
  obtain ⟨-, hnear⟩ := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  obtain ⟨hjθ, hjω, hju⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT τ₁ h0 h1
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 τ₁) := (hreg 0).node_smooth.mono fun s hs ↦
      ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩
  have hγ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, z.2 - T.xc z.1)) (Icc 0 τ₁ ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
  have hfix : ∀ (F : ℝ → R2 → ℝ) (G : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 τ₁ ×ˢ univ) →
      (∀ s, 0 ≤ s → ∀ y, G s y = F s (y - T.xc s)) → Layer.EnvSmooth (Icc 0 τ₁) G := by
    intro F G hF hG
    have h := hF.comp hγ fun z hz ↦ ⟨hz.1, mem_univ _⟩
    exact h.congr fun z hz ↦ hG z.1 hz.1.1 z.2
  refine ⟨hfix _ _ hjθ (fun s hs y ↦ ((hshape s hs).1 y).1),
      hfix _ _ hjω (fun s hs y ↦ ((hshape s hs).1 y).2.1), fun c ↦ ?_⟩
  have hℓr : b.ell0 < g.r₀ / 4 := by linarith [b.ell0_le, g.R₀_le, g.R₀_pos, b.ell0_pos]
  unfold Layer.EnvSmooth
  refine forceRows_ring_succ_aux_b_cover (F := fun τ y ↦ Designed.vL T 0 τ y c)
      (J := Icc 0 τ₁) hℓr ?_ ?_
  swap
  · intro s hs y hy
    change Designed.vL T 0 s y c = 0
    rw [((hshape s hs.1).2 y hy).2.2]; rfl
  have hmaps : ∀ z ∈ Icc (0 : ℝ) τ₁ ×ˢ Metric.ball (0 : R2) (g.r₀ / 4),
      (z.1, z.2 - T.xc z.1) ∈ Icc 0 τ₁ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hy : ‖z.2‖ < g.r₀ / 4 := by simpa using hz.2
    have h1 := (hnear z.1 ⟨hz.1.1, lt_of_le_of_lt hz.1.2 h1⟩).1
    have hn : ‖z.2 - T.xc z.1‖ < g.r₀ / 2 := by
      calc ‖z.2 - T.xc z.1‖ ≤ ‖z.2‖ + ‖T.xc z.1‖ := norm_sub_le _ _
        _ < g.r₀ / 4 + 1e-7 * g.r₀ := by linarith
        _ < g.r₀ / 2 := by linarith [g.r₀_pos]
    have h2 : |(z.2 - T.xc z.1) 1| ≤ ‖z.2 - T.xc z.1‖ := by
      simpa using PiLp.norm_apply_le (z.2 - T.xc z.1) 1
    change -(3 * g.r₀ / 4) < (z.2 - T.xc z.1) 1
    have := (abs_le.mp (h2.trans hn.le)).1; linarith [g.r₀_pos]
  have h := (hju c).comp (hγ.mono (prod_mono subset_rfl (subset_univ _))) hmaps
  exact h.congr fun z hz ↦ by grind

/-- Uniform time rows of each component of the designed base velocity. -/
private theorem baseRes_rows_order_s_tr_3_aux_urG (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) (jm : ℕ) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Designed.GamL T 0) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (Designed.GamL T 0) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) ∧
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Designed.omL T 0) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin i (fun s ↦ (Designed.omL T 0) s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) ∧
    ∀ c : Fin 2, (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ Designed.vL T 0 τ y c) ∧ ∀ i ≤ jm, ∀ (k : ℕ),
        ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun τ y ↦ Designed.vL T 0 τ y c) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) := by
  have hJ := baseRes_rows_order_s_tr_3_aux_jointG NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg T hT hreg
  obtain ⟨-, hshape⟩ := baseRes_rows_s_tr_3_aux_shape NStar Cr Cg T hT
  have htr := fun kTop ↦ baseRes_rows_s_tr_3_aux_transport NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg T hT hreg
    jm kTop
  choose Cf hCf0 hCf using htr
  have hℓr : b.ell0 < g.r₀ / 4 := by linarith [b.ell0_le, g.R₀_le, g.R₀_pos, b.ell0_pos]
  refine ⟨?_, ?_, fun c ↦ ?_⟩
  · exact SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar jm _
        (fun τ₁ h0 h1 ↦ (hJ τ₁ h0 h1).1)
      ⟨fun _ k ↦ Cf k, fun _ k ↦ hCf0 k, fun i hi k t ht ↦ (hCf k t ht i hi k le_rfl).1⟩
  · exact SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar jm _
        (fun τ₁ h0 h1 ↦ (hJ τ₁ h0 h1).2.1)
      ⟨fun _ k ↦ Cf k, fun _ k ↦ hCf0 k, fun i hi k t ht ↦ (hCf k t ht i hi k le_rfl).2.1⟩
  · refine SolutionConstruction.designed_residual_rows_aux_ur_of_dtj T.pl.Tstar jm _
        (fun τ₁ h0 h1 ↦ (hJ τ₁ h0 h1).2.2 c)
      ⟨fun _ k ↦ Cf k, fun _ k ↦ hCf0 k, fun i hi k t ht ↦ ?_⟩
    have hv : ∀ y : R2, b.ell0 < ‖y‖ →
        SolutionConstruction.Designed.dtj i (fun τ y ↦ Designed.vL T 0 τ y c) t y = 0 := by
      intro y hy
      simp only [SolutionConstruction.Designed.dtj]
      rw [iteratedDerivWithin_congr (f := fun s ↦ Designed.vL T 0 s y c)
          (g := fun _ ↦ (0 : ℝ)) (s := Ici 0)
        (fun s hs ↦ by change Designed.vL T 0 s y c = 0; rw [((hshape s hs).2 y hy).2.2]; rfl) ht.1]
      simp
    rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hℓr hv k]
    exact (hCf k t ht i hi k le_rfl).2.2 c

/-- `forceRows_ring_succ_aux_b_urDiv` with the vanishing assumed for all `τ ≥ 0`. -/
private theorem baseRes_rows_order_s_tr_3_aux_urDiv (g' : RingGeom)
    (T : Tower.TowerData g' κc Pr) (jm : ℕ)
    {ρ : ℝ} (hρ : ρ < g'.r₀ / 2)
    (F : ℝ → R2 → ℝ) (hvan : ∀ τ : ℝ, 0 ≤ τ → ∀ y : R2, ρ < ‖y‖ → F τ y = 0)
    (hF : (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (F) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (F) s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ F τ y / g'.rad y) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun τ y ↦ F τ y / g'.rad y) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) := by
  exact forceRows_ring_succ_aux_b_urDiv g' T jm hρ F (fun τ hτ y hy ↦ hvan τ hτ.1 y hy) hF

/-- Uniform time rows of the background swirl `GamBar`. -/
private theorem baseRes_rows_order_s_tr_3_aux_urGam {K : (R2 → ℝ) → (R2 → R2)}
    {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {Cr Cg : ℝ → ℝ} {η : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) (jm : ℕ) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun _ y ↦ T.GamBar y) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun _ y ↦ T.GamBar y) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) := by
  obtain ⟨hΓs, -, hΓfin⟩ := (hreg 0).gamBar
  exact forceRows_ring_succ_aux_b_urConst T.pl.Tstar jm T.GamBar hΓs fun k ↦ by
    have h := hΓfin k; rwa [cnorm_eq_cm24] at h

/-- The base swirl and vorticity residuals vanish outside the disc of radius `ell0`. -/
private theorem baseRes_rows_order_s_tr_3_aux_resVan (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ τ : ℝ, 0 ≤ τ → ∀ y : R2, b.ell0 < ‖y‖ →
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0 τ y = 0 ∧
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T)
        0 τ y = 0 := by
  intro τ hτ y hy
  obtain ⟨_, hshape⟩ := baseRes_rows_s_tr_3_aux_shape NStar Cr Cg T hT
  have hGv : ∀ y : R2, b.ell0 < ‖y‖ → Designed.GamL T 0 τ y = 0 :=
    fun y hy ↦ ((hshape τ hτ).2 y hy).1
  have hOv : ∀ y : R2, b.ell0 < ‖y‖ → Designed.omL T 0 τ y = 0 :=
    fun y hy ↦ ((hshape τ hτ).2 y hy).2.1
  have huv : Designed.vL T 0 τ y = 0 := ((hshape τ hτ).2 y hy).2.2
  have hPv : ∀ y : R2, b.ell0 < ‖y‖ →
      2 * Tower.gammaLt T.GamBar (Designed.GamL T) 0 τ y * Designed.GamL T 0 τ y +
        Designed.GamL T 0 τ y ^ 2 = 0 := by
    grind
  have hpdG := Evolution.pd_eq_zero_of_vanish hGv
  have hpdO := Evolution.pd_eq_zero_of_vanish hOv
  have hpdP := Evolution.pd_eq_zero_of_vanish hPv
  have hpdt : ∀ (F : ℝ → R2 → ℝ), (∀ s, 0 ≤ s → F s y = 0) → pdt F τ y = 0 := by
    intro F hF
    simp only [pdt]
    have e : derivWithin (fun s ↦ F s y) (Ici 0) τ = derivWithin (fun _ ↦ (0 : ℝ)) (Ici 0) τ :=
      derivWithin_congr (fun s hs ↦ hF s hs) (hF τ hτ)
    rw [e]; simp
  have hpdtG := hpdt (Designed.GamL T 0) fun s hs ↦ ((hshape s hs).2 y hy).1
  have hpdtO := hpdt (Designed.omL T 0) fun s hs ↦ ((hshape s hs).2 y hy).2.1
  constructor
  · simp only [Tower.fGamma, advect, hpdtG, hpdG 0 y hy, hpdG 1 y hy, huv]
    simp
  · simp only [Tower.fOmega, advect, hpdtO, hpdO 0 y hy, hpdO 1 y hy, huv, hOv y hy, hpdP 0 y hy]
    simp

/-- The residual of the base layer has time rows at every order: each `C^k` norm of the `j`-th time
derivative of `fGamma / r` and of `fOmega` at level `0` is bounded on `[0, Tstar)`. -/
theorem baseRes_rows_order (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) (j : ℕ) :
    ∀ k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦
        Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0 τ y / g.rad y) t) ≤
        ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j
        (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
          (Designed.GamL T) (Designed.omL T) 0) t) ≤
        ENNReal.ofReal Φ := by
  intro k
  have hℓ := b.ell0_pos
  have hℓr2 : b.ell0 < g.r₀ / 2 := by linarith [b.ell0_le, g.R₀_le, g.R₀_pos]
  obtain ⟨urG, urO, urV⟩ :=
    baseRes_rows_order_s_tr_3_aux_urG NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T
      hT hreg (j + 1)
  obtain ⟨urS, urW⟩ := forceRows_ring_succ_aux_b_urS NStar Cr Cg K hK χ₀ hχ η T hT hΘ j
      (hreg j).steerKin
  have urΓ := baseRes_rows_order_s_tr_3_aux_urGam T hreg j
  have hres := baseRes_rows_order_s_tr_3_aux_resVan NStar Cr Cg T hT
  obtain ⟨_, hshape⟩ := baseRes_rows_s_tr_3_aux_shape NStar Cr Cg T hT
  have hle := Nat.le_succ j
  have urG' := SolutionConstruction.designed_residual_rows_aux_ur_le T.pl.Tstar j (j + 1) hle _ urG
  have urO' := SolutionConstruction.designed_residual_rows_aux_ur_le T.pl.Tstar j (j + 1) hle _ urO
  have urV' := fun c ↦ SolutionConstruction.designed_residual_rows_aux_ur_le T.pl.Tstar j
      (j + 1) hle _ (urV c)
  have evel : ∀ τ y c, (Tower.velLt T.vSt (Designed.vL T) 1 τ y) c =
      T.vSt τ y c + Designed.vL T 0 τ y c := by
    intro τ y c; simp [Tower.velLt]
  have urVel : ∀ c : Fin 2, _ := fun c : Fin 2 ↦
    SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar j (fun τ y ↦
      T.vSt τ y c + Designed.vL T 0 τ y c)
      (fun τ y ↦ (Tower.velLt T.vSt (Designed.vL T) 1 τ y) c) (by funext τ y; rw [evel])
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _ (urS c) (urV' c))
  have egam : ∀ τ, Tower.gammaLt T.GamBar (Designed.GamL T) 0 τ = fun y ↦ T.GamBar y :=
    fun τ ↦ funext fun y ↦ by simp [Tower.gammaLt]
  have eom : ∀ τ, Tower.omegaLt T.omSt (Designed.omL T) 0 τ = T.omSt τ := fun τ ↦ funext fun y ↦ by
    simp [Tower.omegaLt]
  have urFΓ := SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar j _
      (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0)
      (by funext τ y; simp only [Tower.fGamma, egam])
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
          (SolutionConstruction.designed_residual_rows_aux_ur_pdt T.pl.Tstar j _ urG)
          (SolutionConstruction.designed_residual_rows_aux_ur_advect T.pl.Tstar j (fun τ y ↦
            Tower.velLt T.vSt (Designed.vL T) 1 τ y)
            (Designed.GamL T 0) urVel urG'))
        (SolutionConstruction.designed_residual_rows_aux_ur_advect T.pl.Tstar j (Designed.vL T 0)
          (fun _ y ↦ T.GamBar y) urV' urΓ))
  have urP := SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
    (SolutionConstruction.designed_residual_rows_aux_ur_const_mul T.pl.Tstar j 2 _
      (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar j _ _ urΓ urG'))
    (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar j _ _ urG' urG')
  have hGv : ∀ τ, 0 ≤ τ → ∀ y : R2, b.ell0 < ‖y‖ → Designed.GamL T 0 τ y = 0 :=
    fun τ hτ y hy ↦ ((hshape τ hτ).2 y hy).1
  have huv : ∀ τ, 0 ≤ τ → ∀ (y : R2), b.ell0 < ‖y‖ → ∀ c, Designed.vL T 0 τ y c = 0 :=
    fun τ hτ y hy c ↦ by
    rw [((hshape τ hτ).2 y hy).2.2]; rfl
  have urT6 :=
    baseRes_rows_order_s_tr_3_aux_urDiv g T j hℓr2 _ (fun τ hτ y hy ↦ by
        show pd 0 (fun y ↦ 2 * (T.GamBar y * Designed.GamL T 0 τ y) + Designed.GamL T 0 τ y *
            Designed.GamL T 0 τ y) y /
          g.rad y / g.rad y = 0
        rw [Evolution.pd_eq_zero_of_vanish (fun y' hy' ↦ by
          rw [hGv τ hτ y' hy']; ring) 0 y hy]
        simp)
      (baseRes_rows_order_s_tr_3_aux_urDiv g T j hℓr2 _ (fun τ hτ y hy ↦ by
          show pd 0 (fun y ↦ 2 * (T.GamBar y * Designed.GamL T 0 τ y) + Designed.GamL T 0 τ y *
              Designed.GamL T 0 τ y) y /
            g.rad y = 0
          rw [Evolution.pd_eq_zero_of_vanish (fun y' hy' ↦ by
            rw [hGv τ hτ y' hy']; ring) 0 y hy]
          simp)
        (baseRes_rows_order_s_tr_3_aux_urDiv g T j hℓr2 _ (fun τ hτ y hy ↦
            Evolution.pd_eq_zero_of_vanish (fun y' hy' ↦ by
              rw [hGv τ hτ y' hy']; ring) 0 y hy)
          (SolutionConstruction.designed_residual_rows_aux_ur_pd T.pl.Tstar j 0 _ urP)))
  have urT4 := baseRes_rows_order_s_tr_3_aux_urDiv g T j hℓr2 _
      (fun τ hτ y hy ↦ by grind)
      (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar j _ _ (urVel 1) urO')
  have urT5 := baseRes_rows_order_s_tr_3_aux_urDiv g T j hℓr2 _
      (fun τ hτ y hy ↦ by grind)
      (SolutionConstruction.designed_residual_rows_aux_ur_mul T.pl.Tstar j _ _ (urV' 1) urW)
  have urFΩ := SolutionConstruction.designed_residual_rows_aux_ur_congr T.pl.Tstar j _
      (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T) 0)
      (by
        funext τ y
        simp only [Tower.fOmega, eom, egam, div_eq_mul_inv]
        ring_nf)
      (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
        (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
          (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
            (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
              (SolutionConstruction.designed_residual_rows_aux_ur_add T.pl.Tstar j _ _
                (SolutionConstruction.designed_residual_rows_aux_ur_pdt T.pl.Tstar j _ urO)
                (SolutionConstruction.designed_residual_rows_aux_ur_advect T.pl.Tstar j (fun τ y ↦
                  Tower.velLt T.vSt (Designed.vL T) 1 τ y)
                  (Designed.omL T 0) urVel urO'))
              (SolutionConstruction.designed_residual_rows_aux_ur_advect T.pl.Tstar j
                (Designed.vL T 0) T.omSt urV' urW))
            (SolutionConstruction.designed_residual_rows_aux_ur_const_mul T.pl.Tstar j (-1) _ urT4))
          (SolutionConstruction.designed_residual_rows_aux_ur_const_mul T.pl.Tstar j (-1) _ urT5))
        (SolutionConstruction.designed_residual_rows_aux_ur_const_mul T.pl.Tstar j (-1) _ urT6))
  obtain ⟨AΓ, hAΓ0, hAΓ⟩ := urFΓ
  obtain ⟨AΩ, hAΩ0, hAΩ⟩ := urFΩ
  obtain ⟨Cq, hCq0, hCq⟩ :=
    forceSumRows_exist_s_tr_2_aux_quot g k (hℓr2.trans (by linarith [g.r₀_pos]))
  refine ⟨Cq * AΓ j k + AΩ j k, by have := hAΓ0 j k; have := hAΩ0 j k; positivity, fun t ht ↦ ?_⟩
  obtain ⟨hΓsm, hΓbd⟩ := SolutionConstruction.designed_residual_rows_aux_ur_dtj T.pl.Tstar j _ AΓ
      hAΓ t ht j le_rfl
  obtain ⟨-, hΩbd⟩ := SolutionConstruction.designed_residual_rows_aux_ur_dtj T.pl.Tstar j _ AΩ
      hAΩ t ht j le_rfl
  have hΓv : ∀ y : R2, b.ell0 < ‖y‖ →
      SolutionConstruction.Designed.dtj j
        (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0) t
        y = 0 := by
    intro y hy
    simp only [SolutionConstruction.Designed.dtj]
    rw [iteratedDerivWithin_congr (g := fun _ ↦ (0 : ℝ))
        (s := Ici 0) (fun s hs ↦ (hres s hs y hy).1) ht.1]
    simp
  have hq := (hCq _ hΓsm hΓv).2 (AΓ j k) (hAΓ0 j k) (hΓbd k)
  have e : SolutionConstruction.Designed.dtj j (fun τ y ↦
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0 τ y / g.rad y) t =
      fun y ↦ SolutionConstruction.Designed.dtj j
        (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0) t
        y / g.rad y := by
    funext y
    have e1 :
        (fun τ ↦ Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) 0 τ y / g.rad y) =
        (g.rad y)⁻¹ • fun τ ↦ Tower.fGamma T.GamBar T.vSt (Designed.vL T)
          (Designed.GamL T) 0 τ y := by
      funext s; simp [div_eq_inv_mul]
    simp only [SolutionConstruction.Designed.dtj]
    rw [e1, iteratedDerivWithin_const_smul_field, smul_eq_mul, inv_mul_eq_div]
  rw [cnorm_eq_cm24, cnorm_eq_cm24, e]
  have h1 := hAΩ0 j k
  have h2 := mul_nonneg hCq0 (hAΓ0 j k)
  exact ⟨hq.trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hΩbd k).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- Before `t (n + 1)` the designed swirl, vorticity and velocity are the truncated sums over the
first `n + 2` layers. -/
private theorem forceSumRows_exist_s_tr_2_aux_finsum {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g} (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n : ℕ) (τ : ℝ)
    (hτ : τ < T.pl.t (n + 1)) (y : R2) :
    Designed.Gam T τ y = Tower.gammaLt T.GamBar (Designed.GamL T) (n + 2) τ y ∧
    Designed.om T τ y = Tower.omegaLt T.omSt (Designed.omL T) (n + 2) τ y ∧
    Designed.vel T τ y = Tower.velLt T.vSt (Designed.vL T) (n + 2) τ y := by
  have hcut : ∀ m, n + 2 ≤ m → ¬ T.pl.tIn m ≤ τ := by
    intro m hm h
    have hmono : T.pl.t (n + 1) ≤ T.pl.t (m - 1) :=
      (hT.state (m - 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
    exact absurd (lt_of_lt_of_le hτ hmono) (not_lt.2 h)
  have hG : ∀ m ∉ Finset.range (n + 2), Designed.GamL T m τ y = 0 := fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm; simp [Designed.GamL, hcut m hm]
  have hO : ∀ m ∉ Finset.range (n + 2), Designed.omL T m τ y = 0 := fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm; simp [Designed.omL, hcut m hm]
  have hV : ∀ m ∉ Finset.range (n + 2), Designed.vL T m τ y = 0 := fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm; simp [Designed.vL, hcut m hm]
  refine ⟨?_, ?_, ?_⟩
  · unfold Designed.Gam Tower.gammaLt; rw [tsum_eq_sum hG]
  · unfold Designed.om Tower.omegaLt; rw [tsum_eq_sum hO]
  · unfold Designed.vel Tower.velLt; rw [tsum_eq_sum hV]

/-- Before `t (n + 1)` the designed forces split into the steering terms `fSteerPhi` and `rSt`
plus the layer residuals `fGamma / r` and `fOmega` of the first `n + 2` layers. -/
theorem forceSumRows_exist_s_tr_2_aux_total {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g} (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (t : ℝ) (y : R2) (n : ℕ)
    (ht1 : t < T.pl.t (n + 1))
    (hΓt : ∀ i < n + 2, DifferentiableWithinAt ℝ (fun τ ↦ Designed.GamL T i τ y) (Ici 0) t)
    (hΓx : ∀ i < n + 2, DifferentiableAt ℝ (Designed.GamL T i t) y)
    (hωt : ∀ i < n + 2, DifferentiableWithinAt ℝ (fun τ ↦ Designed.omL T i τ y) (Ici 0) t)
    (hωx : ∀ i < n + 2, DifferentiableAt ℝ (Designed.omL T i t) y)
    (hΓb : DifferentiableAt ℝ T.GamBar y)
    (hstt : DifferentiableWithinAt ℝ (fun τ ↦ T.omSt τ y) (Ici 0) t)
    (hstx : DifferentiableAt ℝ (T.omSt t) y) :
    Designed.fphi T t y = Designed.fSteerPhi T t y +
        ∑ m ∈ Finset.range (n + 2), Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m
          t y / g.rad y ∧
    Designed.Fom T t y = Designed.rSt T t y +
        ∑ m ∈ Finset.range (n + 2),
          Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T)
          (Designed.omL T) m t y := by
  have hfs := fun τ (hτ : τ < T.pl.t (n + 1)) y' ↦
      forceSumRows_exist_s_tr_2_aux_finsum NStar Cr Cg T hT n τ hτ y'
  have hnb : ∀ᶠ τ in 𝓝[Ici 0] t, τ < T.pl.t (n + 1) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht1)
  have hGam_t : Designed.Gam T t = Tower.gammaLt T.GamBar (Designed.GamL T) (n + 2) t :=
    funext fun y' ↦ (hfs t ht1 y').1
  have hom_t : Designed.om T t = Tower.omegaLt T.omSt (Designed.omL T) (n + 2) t :=
    funext fun y' ↦ (hfs t ht1 y').2.1
  have hvel_t : Designed.vel T t = Tower.velLt T.vSt (Designed.vL T) (n + 2) t :=
    funext fun y' ↦ (hfs t ht1 y').2.2
  have hpdtG : pdt (Designed.Gam T) t y =
      pdt (Tower.gammaLt T.GamBar (Designed.GamL T) (n + 2)) t y := by
    unfold pdt
    refine Filter.EventuallyEq.derivWithin_eq ?_ (hfs t ht1 y).1
    filter_upwards [hnb] with τ hτ using (hfs τ hτ y).1
  have hpdtO : pdt (Designed.om T) t y =
      pdt (Tower.omegaLt T.omSt (Designed.omL T) (n + 2)) t y := by
    unfold pdt
    refine Filter.EventuallyEq.derivWithin_eq ?_ (hfs t ht1 y).2.1
    filter_upwards [hnb] with τ hτ using (hfs τ hτ y).2.1
  have h63g := Tower.sum_fGamma_eq T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) (n + 2)
      t y hΓt hΓx hΓb
  have h63o := Tower.sum_fOmega_eq g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T)
      (Designed.omL T) (n + 2) t y
    hωt hωx hΓx hΓb hstt hstx
  constructor
  · unfold Designed.fphi Designed.FGam Designed.fSteerPhi
    rw [hpdtG, hGam_t, hvel_t, ← Finset.sum_div, h63g]
    ring
  · unfold Designed.Fom Designed.rSt
    rw [hpdtO, hom_t, hvel_t, hGam_t, h63o]
    ring

end SolutionConstruction
end Ring
end EulerBlowup
