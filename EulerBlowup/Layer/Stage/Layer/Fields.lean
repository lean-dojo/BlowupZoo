/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import EulerBlowup.Layer.Stage.Corrector

/-!
# The ring layer and Proposition 4.9 (i)

The fields of a ring layer: the swirl `gamLayer`, the vorticity `omegaLayerR` corrected by a bump
`IsCorrectorBumpN`, the velocity `vLayer`, the corrector velocity `corrVelR`, the corrector
residuals `corrResGam`, `corrResOm` and the layer forces `FlayerGam` and `FlayerOm`. The layer is
flat at its insertion time (`layer_flat_at_insertion_ring`). Admissible sources form a vector space
on which the velocity law is additive, and the background plus the layer solves the ring equations
with the layer forces (Proposition 4.9 (i), `add_layer_solves_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The swirl of the ring layer: the realized swirl of the pieces up to `M`. -/
@[expose] def gamLayer (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  gamUpTo Pr p R Nprev p.M t x

/-- A corrector bump at the node: smooth, supported in the disc of radius `R₀ / 2`, with integral 1.
-/
structure IsCorrectorBumpN (g : RingGeom) (χ₀ : R2 → ℝ) : Prop where
  /-- The bump is smooth. -/
  smooth : ContDiff ℝ ∞ χ₀
  /-- It is supported in the disc of radius `R₀ / 2`. -/
  supp : tsupport χ₀ ⊆ Metric.ball (0 : R2) (g.R₀ / 2)
  /-- Its integral is 1. -/
  integral_one : ∫ x, χ₀ x = 1

/-- Every ring geometry has a corrector bump at the node. -/
theorem correctorBumpN_exists (g : RingGeom) : ∃ χ₀ : R2 → ℝ, IsCorrectorBumpN g χ₀ := by
  have hR := g.R₀_pos
  let f : ContDiffBump (0 : R2) := ⟨g.R₀ / 8, g.R₀ / 4, by positivity, by linarith⟩
  refine ⟨f.normed volume, ⟨f.contDiff_normed, ?_, f.integral_normed⟩⟩
  rw [f.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by change g.R₀ / 4 < g.R₀ / 2; linarith)

/-- The vorticity of the ring layer: the vorticity of the pieces corrected to total integral zero by
the bump `χ₀`. -/
@[expose] def omegaLayerR (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (χ₀ : R2 → ℝ)
    (t : ℝ) (x : R2) : ℝ :=
  omegaCorrected χ₀ (omegaPiecesR Pr p R Nprev) t x

/-- The velocity of the ring layer: the velocity law at the node applied to the corrected vorticity.
-/
@[expose] def vLayer (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (χ₀ : R2 → ℝ) (t : ℝ) : R2 → R2 :=
  velFormRing Kop (B.xc t) (omegaLayerR Pr p R Nprev χ₀ t)

/-- The velocity of the corrector bump, the velocity law at the node applied to `χ₀`. -/
@[expose]
def corrVelR (Kop : (R2 → ℝ) → R2 → R2) (B : NodeBackground g) (χ₀ : R2 → ℝ) (t : ℝ) : R2 → R2 :=
  velFormRing Kop (B.xc t) χ₀

/-- The swirl residual of the corrector: the correction coefficient times the advection of
background plus layer swirl by the bump velocity. -/
@[expose] def corrResGam (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) (χ₀ : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  corrCoeffN Pr p R Nprev t *
    advect (corrVelR Kop B χ₀ t) (fun y ↦ B.Th t y + gamLayer Pr p R Nprev t y) x

/-- The vorticity residual of the corrector: transport of the correction `c χ₀` by the total
velocity, the bump velocity transporting the vorticity, and the time derivative and ring stretching
terms of the correction. -/
@[expose] def corrResOm (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) (χ₀ : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t) t * χ₀ x +
    advect (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) (fun y ↦
      corrCoeffN Pr p R Nprev t * χ₀ y) x +
    corrCoeffN Pr p R Nprev t *
      advect (corrVelR Kop B χ₀ t) (fun y ↦ B.Om t y + omegaPiecesR Pr p R Nprev t y) x -
    stretchFrame g B (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) t x *
      (corrCoeffN Pr p R Nprev t * χ₀ x) -
    corrCoeffN Pr p R Nprev t * ((corrVelR Kop B χ₀ t x) 1 / g.radN (B.xc t) x) *
      (B.Om t x + omegaPiecesR Pr p R Nprev t x)

/-- The swirl force of the ring layer: the force through level `M` plus the corrector residual. -/
@[expose] def FlayerGam (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) (χ₀ : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  forceGamThrough Kop Pr p R Nprev p.M t x + corrResGam Kop Pr p R Nprev χ₀ t x

/-- The vorticity force of the ring layer: the force through level `M` plus the corrector residual.
-/
@[expose] def FlayerOm (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) (χ₀ : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  forceOmThrough Kop Pr p R Nprev p.M t x + corrResOm Kop Pr p R Nprev χ₀ t x

/-- Every piece vanishes at the insertion time. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_van (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ i, 1 ≤ i → ∀ (l : ℕ) (q : Fin 2) (x : R2),
      (piece Pr p R Nprev i).th.g l q B.tIn x = 0 ∧
      (piece Pr p R Nprev i).om.g l q B.tIn x = 0 := by
  intro i hi l q x
  have hw : ramp Pr B Nprev B.tIn = 0 := by
    unfold ramp BoussinesqBlowup.Layer.ramp; simp [Pr.hw.zero 0 le_rfl]
  rcases Nat.exists_eq_add_of_le hi with ⟨k, rfl⟩
  rcases k with _ | k
  · have hpiece : piece Pr p R Nprev (1 + 0) = mainPiece Pr p R Nprev := by simp [piece, pieceFam]
    rw [hpiece]
    unfold mainPiece Layer.Pres2.smulTime Analysis.Pres.smulFun
    simp [hw]
  · have hpiece : piece Pr p R Nprev (1 + (k + 1)) =
        Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev (k + 1)) (k + 1) := by
      rw [show 1 + (k + 1) = (k + 1) + 1 by ring]
      simp [piece, pieceFam]
    rw [hpiece]
    unfold Def46r.nextPiece Layer.duhamel
    simp [intervalIntegral.integral_same]

/-- A Duhamel envelope is at most `Abar (t - tIn)`, times `ν l` for the vorticity, when the
propagator times the source coefficients stays below `Abar`. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_duh {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (H : Layer.Pres2) (l : ℕ) (q : Fin 2) (t : ℝ)
    (ht : B.tIn ≤ t) (x : R2)
    (Abar : ℝ)
    (hA : ∀ s ∈ Icc B.tIn t, ∀ y : R2,
      ‖R.Rhat t s‖ * (|H.th.coef l q s y| + |H.om.coef l q s y / (B.nu κ N * l)|) ≤ Abar) :
    |(duhamel R N H).th.g l q t x| ≤ Abar * (t - B.tIn) ∧
      |(duhamel R N H).om.g l q t x| ≤ |B.nu κ N * l| * (Abar * (t - B.tIn)) := by
  set y : ℝ → R2 := fun s ↦ R.backLabel t s x
  have h1 : (duhamel R N H).th.g l q t x =
      ∫ s in B.tIn..t, R.Rhat t s ((H.th.coef l q s (y s)) • e 0 +
        (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1) 0 := rfl
  have h2 : (duhamel R N H).om.g l q t x =
      ∫ s in B.tIn..t, (B.nu κ N * l) *
        R.Rhat t s ((H.th.coef l q s (y s)) • e 0 + (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1)
          1 := rfl
  have hv : ∀ s, ‖(H.th.coef l q s (y s)) • e 0 + (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1‖ ≤
      |H.th.coef l q s (y s)| + |H.om.coef l q s (y s) / (B.nu κ N * l)| := by
    intro s
    have he : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by simp [e]
    calc ‖(H.th.coef l q s (y s)) • e 0 + (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1‖
        ≤ ‖(H.th.coef l q s (y s)) • e 0‖ + ‖(H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1‖ :=
          norm_add_le _ _
      _ = |H.th.coef l q s (y s)| + |H.om.coef l q s (y s) / (B.nu κ N * l)| := by
          rw [norm_smul, norm_smul, he 0, he 1, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
  have hcomp : ∀ s ∈ Icc B.tIn t, ∀ i : Fin 2,
      |R.Rhat t s ((H.th.coef l q s (y s)) • e 0 + (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1)
          i| ≤ Abar := by
    intro s hs i
    have h := hA s hs (y s)
    calc |R.Rhat t s ((H.th.coef l q s (y s)) • e 0 +
          (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1) i|
        ≤ ‖R.Rhat t s ((H.th.coef l q s (y s)) • e 0 +
          (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1)‖ := by
          have := PiLp.norm_apply_le
            (R.Rhat t s ((H.th.coef l q s (y s)) • e 0 +
              (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1)) i
          simpa [Real.norm_eq_abs] using this
      _ ≤ ‖R.Rhat t s‖ * ‖(H.th.coef l q s (y s)) • e 0 +
          (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖R.Rhat t s‖ * (|H.th.coef l q s (y s)| + |H.om.coef l q s (y s) / (B.nu κ N * l)|) :=
          mul_le_mul_of_nonneg_left (hv s) (norm_nonneg _)
      _ ≤ Abar := h
  have hI : ∀ s ∈ Set.uIoc B.tIn t, s ∈ Icc B.tIn t := fun s hs ↦ by grind
  constructor
  · rw [h1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.tIn) (b := t) (C := Abar)
      (f := fun s ↦ R.Rhat t s ((H.th.coef l q s (y s)) • e 0 +
        (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1) 0)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hcomp s (hI s hs) 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht)] at this
    exact this
  · rw [h2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.tIn) (b := t)
        (C := |B.nu κ N * l| * Abar)
      (f := fun s ↦ (B.nu κ N * l) *
        R.Rhat t s ((H.th.coef l q s (y s)) • e 0 +
          (H.om.coef l q s (y s) / (B.nu κ N * l)) • e 1) 1)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hcomp s (hI s hs) 1) (abs_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht)] at this
    linarith [this]

/-- Finitely many functions continuous on `[a, b] × R2`, vanishing at time `a` and outside a fixed
ball, are uniformly small for times near `a`. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_unif {ι : Type*} (S : Finset ι)
    (f : ι → ℝ × R2 → ℝ) (a b r : ℝ)
    (hf : ∀ i ∈ S, ContinuousOn (f i) (Icc a b ×ˢ univ)) (h0 : ∀ i ∈ S, ∀ y, f i (a, y) = 0)
    (hsupp : ∀ i ∈ S, ∀ s ∈ Icc a b, ∀ y : R2, r < ‖y‖ → f i (s, y) = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ i ∈ S, ∀ s ∈ Icc a b, s < a + δ → ∀ y, |f i (s, y)| ≤ ε := by
  classical
  intro ε hε
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | insert i₀ S hi₀ ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) (fun i hi ↦
        hsupp i (Finset.mem_insert_of_mem hi))
    have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R2) r) :=
      isCompact_Icc.prod (isCompact_closedBall 0 r)
    have hc : ContinuousOn (f i₀) (Icc a b ×ˢ Metric.closedBall (0 : R2) r) :=
      (hf i₀ (Finset.mem_insert_self _ _)).mono (Set.prod_mono le_rfl (Set.subset_univ _))
    have huc := hK.uniformContinuousOn_of_continuous hc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₂, hδ₂, h₂⟩ := huc ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro i hi s hs hsd y
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · by_cases hy : r < ‖y‖
      · rw [hsupp i (Finset.mem_insert_self _ _) s hs y hy]; simp [hε.le]
      · push Not at hy
        have hy' : y ∈ Metric.closedBall (0 : R2) r := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hy
        have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
        have hd : dist (s, y) (a, y) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              abs_of_nonneg (by linarith [hs.1])]
          linarith [min_le_right δ₁ δ₂]
        have := h₂ (s, y) ⟨hs, hy'⟩ (a, y) ⟨ha, hy'⟩ hd
        rw [Real.dist_eq, h0 i (Finset.mem_insert_self _ _) y, sub_zero] at this
        exact this.le
    · exact h₁ i hi' s hs (by linarith [min_le_left δ₁ δ₂]) y

/-- Under the recipe hypotheses the propagator is bounded on the window. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_Rbound (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, ‖R.Rhat t s‖ ≤ CR := by
  obtain ⟨-, hRh⟩ := pjw_s_pot_6_auxdProps R hH.wf hH.coefSmooth.1 hH.coefSmooth.2.1
    hH.coefSmooth.2.2
  have hK : IsCompact (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hRh.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht s hs ↦ ?_⟩
  exact (hC (t, s) ⟨ht, hs⟩).trans (le_max_left _ _)

/-- The insertion ramp is `o(t - tIn)` at the insertion time. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_ramp (Pr : Layer.Profiles) {g : RingGeom}
    (B : NodeBackground g) (Nprev : ℝ)
    (hNp : 0 < Nprev) :
    ∀ η > 0, ∃ δ > 0, ∀ t, B.tIn ≤ t → t < B.tIn + δ → |ramp Pr B Nprev t| ≤ η * (t - B.tIn) := by
  intro η hη
  have hsm := Pr.hw.smooth
  have hdiff : DifferentiableAt ℝ Pr.wb 0 := (hsm.differentiable (by simp)) 0
  have hleft : HasDerivWithinAt Pr.wb 0 (Iic (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr (fun u hu ↦ Pr.hw.zero u hu)
      (Pr.hw.zero 0 le_rfl)
  have hd0 : deriv Pr.wb 0 = 0 := by
    have h1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Iic (0 : ℝ))
    exact (uniqueDiffOn_Iic (0 : ℝ) 0 Set.self_mem_Iic).eq_deriv _ h1 hleft
  have hD : HasDerivAt Pr.wb 0 0 := by
    have := hdiff.hasDerivAt; rwa [hd0] at this
  have hc : 0 < η / Nprev := div_pos hη hNp
  have hev := (hD.isLittleO.def hc)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ', hδ', hδ⟩ := hev
  refine ⟨δ' / Nprev, div_pos hδ' hNp, fun t ht1 ht2 ↦ ?_⟩
  have hw0 : Pr.wb 0 = 0 := Pr.hw.zero 0 le_rfl
  set u := Nprev * (t - B.tIn) with hu
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hNp.le (by linarith)
  have hud : dist u 0 < δ' := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0, hu]
    calc Nprev * (t - B.tIn) < Nprev * (δ' / Nprev) := mul_lt_mul_of_pos_left (by linarith) hNp
      _ = δ' := mul_div_cancel₀ _ hNp.ne'
  have hb := hδ hud
  simp only [hw0, sub_zero, smul_zero, Real.norm_eq_abs] at hb
  change |Pr.wb (Nprev * (t - B.tIn))| ≤ η * (t - B.tIn)
  rw [← hu]
  calc |Pr.wb u| ≤ η / Nprev * |u| := hb
    _ = η * (t - B.tIn) := by rw [abs_of_nonneg hu0, hu]; field_simp

/-- The first piece is at most `|ramp| ‖Rhat‖ θ_seed`, times `|ν|` for the vorticity. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_main_bd (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (l : ℕ)
    (q : Fin 2) (x : R2) :
    |(piece Pr p R Nprev 1).th.g l q t x| ≤ |ramp Pr B Nprev t| * ‖R.Rhat t B.tIn‖ * p.thetaSeed ∧
    |(piece Pr p R Nprev 1).om.g l q t x| ≤ |ramp Pr B Nprev t| * ‖R.Rhat t B.tIn‖ * p.thetaSeed *
        |B.nu κ p.N| := by
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  set y := R.backLabel t B.tIn x
  have hcθ : ∀ z, |(seedMode Pr p).th.coef l q B.tIn z| ≤ p.thetaSeed ∧
      (¬ l ≤ 1 → (seedMode Pr p).th.coef l q B.tIn z = 0) := by
    intro z
    have hf := Pr.hf.range (p.ell⁻¹ • z)
    constructor
    · dsimp only [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef]
      split_ifs
      · rw [abs_neg, abs_mul, abs_of_nonneg hΘ, abs_of_nonneg hf.1]
        nlinarith [hf.2]
      · rw [abs_zero]; exact hΘ
      · rw [abs_zero]; exact hΘ
    · intro hl
      dsimp only [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef]
      rw [ite_eq_right hl]
  have hcω : ∀ z, (seedMode Pr p).om.coef l q B.tIn z = 0 := by
    intro z; dsimp only [BoussinesqBlowup.Layer.seedMode,
        Analysis.Pres.coef, Analysis.Pres.zero]; split_ifs <;> rfl
  set c := (seedMode Pr p).th.coef l q B.tIn y
  set v : R2 := c • e 0 + ((seedMode Pr p).om.coef l q B.tIn y / (B.nu κ p.N * l)) • e 1 with hv
  have hv' : v = c • e 0 := by rw [hv, hcω y]; simp
  have hvn : ‖v‖ ≤ p.thetaSeed := by
    rw [hv', norm_smul, Real.norm_eq_abs]
    have : ‖(e 0 : R2)‖ = 1 := by simp [e]
    rw [this, mul_one]; exact (hcθ y).1
  have hRv : ∀ i : Fin 2, |R.Rhat t B.tIn v i| ≤ ‖R.Rhat t B.tIn‖ * p.thetaSeed := by
    intro i
    calc |R.Rhat t B.tIn v i| ≤ ‖R.Rhat t B.tIn v‖ := by
          have := PiLp.norm_apply_le (R.Rhat t B.tIn v) i; simpa [Real.norm_eq_abs] using this
      _ ≤ ‖R.Rhat t B.tIn‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖R.Rhat t B.tIn‖ * p.thetaSeed := mul_le_mul_of_nonneg_left hvn (norm_nonneg _)
  have hth : (piece Pr p R Nprev 1).th.g l q t x = ramp Pr B Nprev t * R.Rhat t B.tIn v 0 := by rfl
  have hom : (piece Pr p R Nprev 1).om.g l q t x =
      ramp Pr B Nprev t * ((B.nu κ p.N * l) * R.Rhat t B.tIn v 1) := by
    rfl
  constructor
  · rw [hth, abs_mul]
    calc |ramp Pr B Nprev t| * |R.Rhat t B.tIn v 0| ≤
          |ramp Pr B Nprev t| * (‖R.Rhat t B.tIn‖ * p.thetaSeed) :=
          mul_le_mul_of_nonneg_left (hRv 0) (abs_nonneg _)
      _ = _ := by ring
  · rw [hom]
    by_cases hl : l ≤ 1
    · rw [abs_mul, abs_mul]
      have hl1 : |B.nu κ p.N * l| ≤ |B.nu κ p.N| := by
        rw [abs_mul]
        have : |(l : ℝ)| ≤ 1 := by rw [Nat.abs_cast]; exact_mod_cast hl
        calc |B.nu κ p.N| * |(l : ℝ)| ≤
              |B.nu κ p.N| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = _ := mul_one _
      calc |ramp Pr B Nprev t| * (|B.nu κ p.N * l| * |R.Rhat t B.tIn v 1|)
          ≤ |ramp Pr B Nprev t| * (|B.nu κ p.N| * (‖R.Rhat t B.tIn‖ * p.thetaSeed)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hl1 (hRv 1) (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    · have hc0 : c = 0 := (hcθ y).2 hl
      have hv0 : v = 0 := by rw [hv', hc0, zero_smul]
      rw [hv0, map_zero]
      simp only [PiLp.zero_apply, mul_zero, abs_zero]
      positivity

/-- If all pieces vanish at a time, every piece force vanishes there. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_F8 (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ)
    (hP : ∀ i, 1 ≤ i → ∀ (l : ℕ) (q : Fin 2) (x : R2),
      (piece Pr p R Nprev i).th.g l q t x = 0 ∧ (piece Pr p R Nprev i).om.g l q t x = 0) (j : ℕ) :
    ∀ (l : ℕ) (q : Fin 2) (x : R2), (Ftilde Pr p R Nprev j).th.g l q t x = 0 ∧
    (Ftilde Pr p R Nprev j).om.g l q t x = 0 := by
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ (∅ : Set R2),
      ((pieceFam Pr p R Nprev j i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ (∅ : Set R2),
        ((pieceFam Pr p R Nprev j i).om).g l sl t x = 0) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [(hstab 0).1 (Nat.zero_le _)]
      exact ⟨Layer.pres_zero_eq_zero_off t _, Layer.pres_zero_eq_zero_off t _⟩
    rcases le_or_gt i j with hij | hij
    · rw [(hstab i).1 hij]
      exact ⟨fun l sl x _ ↦ (hP i hpos l sl x).1, fun l sl x _ ↦ (hP i hpos l sl x).2⟩
    · rw [(hstab i).2 hij]
      exact ⟨Layer.pres_zero_eq_zero_off t _, Layer.pres_zero_eq_zero_off t _⟩
  have hF := Ft_eq_zero_off_ring R p.N isClosed_empty hZ j
  intro l q x
  exact ⟨hF.1 l q x (Set.notMem_empty x), hF.2 l q x (Set.notMem_empty x)⟩

/-- `|ν l|⁻¹ ≤ |ν|⁻¹` for `l ≥ 1`. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_invnl (ν : ℝ)
    (l : ℕ) : |ν * (l : ℝ)|⁻¹ ≤ |ν|⁻¹ := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rcases eq_or_ne ν 0 with rfl | hν
    · simp
    · rw [abs_mul, Nat.abs_cast]
      apply inv_anti₀ (abs_pos.2 hν)
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      nlinarith [abs_pos.2 hν]

/-- Piece `j + 1` is `o(t - tIn)` at the insertion time, uniformly in the offset. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_duh_small (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg)
    (j : ℕ) (hj : 1 ≤ j) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc B.tIn B.τ, t < B.tIn + δ → ∀ (l : ℕ) (q : Fin 2) (x : R2),
      |(piece Pr p R Nprev (j + 1)).th.g l q t x| ≤ ε * (t - B.tIn) ∧
      |(piece Pr p R Nprev (j + 1)).om.g l q t x| ≤ ε * (t - B.tIn) := by
  classical
  intro ε hε
  obtain ⟨CR, hCR0, hCR⟩ := layer_flat_at_insertion_ring_s_cyl_3_aux_Rbound p R K Nprev Cg hH
  have hpiece : piece Pr p R Nprev (j + 1) =
      Layer.duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev j)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    change pieceFam Pr p R Nprev (k + 1 + 1) (k + 1 + 1) = _
    rw [pieceFam]
    have h1 : ¬ (k + 1 + 1 ≤ k + 1) := by omega
    have h2 : ¬ (k + 1 = 0) := by omega
    simp only [h1, ite_false, ite_true, h2, Def46r.nextPiece, Ftilde]
  set F := Ftilde Pr p R Nprev j
  set Lm : ℕ := max F.th.L F.om.L with hLm
  have hLth : F.th.L ≤ Lm := le_max_left _ _
  have hLom : F.om.L ≤ Lm := le_max_right _ _
  clear_value Lm
  set fam : ℕ × Fin 2 × Bool → ℝ × R2 → ℝ := fun i z ↦
    if i.2.2 then F.th.g i.1 i.2.1 z.1 z.2 else F.om.g i.1 i.2.1 z.1 z.2 with hfam
  set S : Finset (ℕ × Fin 2 × Bool) :=
    (Finset.range (Lm + 1)) ×ˢ (Finset.univ ×ˢ Finset.univ) with hS
  clear_value fam S
  have hjs := piece_jointSmooth_ring Pr p.β Cg p rfl R K Nprev hH j hj
  have hvan : ∀ (l : ℕ) (q : Fin 2) (y : R2), F.th.g l q B.tIn y = 0 ∧ F.om.g l q B.tIn y = 0 :=
    layer_flat_at_insertion_ring_s_cyl_3_aux_F8 Pr p R Nprev B.tIn
      (layer_flat_at_insertion_ring_s_cyl_3_aux_van Pr p R Nprev) j
  have hcont : ∀ i ∈ S, ContinuousOn (fam i) (Icc B.tIn B.τ ×ˢ univ) := by
    intro i _
    rcases i with ⟨l, q, b⟩
    cases b
    · simpa [hfam] using (hjs l q).2.2.2.continuousOn
    · simpa [hfam] using (hjs l q).2.2.1.continuousOn
  have h0 : ∀ i ∈ S, ∀ y, fam i (B.tIn, y) = 0 := by grind
  have hsupp : ∀ i ∈ S, ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, p.gammaStar * p.ell < ‖y‖ →
      fam i (s, y) = 0 := by
    intro i _ s hs y hy
    obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
    obtain ⟨-, -, h3, h4⟩ := hrows j hj i.1 i.2.1
    have hy' : y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hy.le
    rcases i with ⟨l, q, b⟩
    cases b
    · simpa [hfam] using image_eq_zero_of_notMem_tsupport (fun h ↦ hy' (hseed (h4 h)))
    · simpa [hfam] using image_eq_zero_of_notMem_tsupport (fun h ↦ hy' (hseed (h3 h)))
  set ν := B.nu κ p.N with hν
  clear_value ν
  set D : ℝ := CR * (2 + |ν|⁻¹ + |ν| * Lm) + 1 with hD
  have hD0 : 0 < D := by
    have : 0 ≤ CR * (2 + |ν|⁻¹ + |ν| * Lm) := mul_nonneg hCR0 (by positivity)
    rw [hD]; linarith
  clear_value D
  obtain ⟨δ, hδ, hsmall⟩ :=
    layer_flat_at_insertion_ring_s_cyl_3_aux_unif S fam B.tIn B.τ (p.gammaStar * p.ell)
    hcont h0 hsupp (ε / D) (div_pos hε hD0)
  refine ⟨δ, hδ, fun t ht htδ l q x ↦ ?_⟩
  set η := ε / D with hη
  have hη0 : 0 ≤ η := (div_pos hε hD0).le
  rw [hpiece]
  have hcoef : ∀ s ∈ Icc B.tIn t, ∀ y : R2,
      |(Layer.Pres2.neg F).th.coef l q s y| ≤ (if l ≤ Lm then η else 0) ∧
      |(Layer.Pres2.neg F).om.coef l q s y| ≤ (if l ≤ Lm then η else 0) := by
    intro s hs y
    have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hsδ : s < B.tIn + δ := lt_of_le_of_lt hs.2 htδ
    constructor
    · change |(if l ≤ (Analysis.Pres.neg F.th).L then
          (Analysis.Pres.neg F.th).g l q s y else 0)| ≤ _
      change |(if l ≤ F.th.L then -F.th.g l q s y else 0)| ≤ _
      by_cases hl : l ≤ F.th.L
      · have hlm : l ≤ Lm := hl.trans hLth
        rw [ite_eq_left hl, ite_eq_left hlm, abs_neg]
        have hmem : (l, q, true) ∈ S := by grind
        simpa [hfam] using hsmall (l, q, true) hmem s hs' hsδ y
      · rw [ite_eq_right hl, abs_zero]; split_ifs <;> simp [hη0]
    · change |(if l ≤ (Analysis.Pres.neg F.om).L then
          (Analysis.Pres.neg F.om).g l q s y else 0)| ≤ _
      change |(if l ≤ F.om.L then -F.om.g l q s y else 0)| ≤ _
      by_cases hl : l ≤ F.om.L
      · have hlm : l ≤ Lm := hl.trans hLom
        rw [ite_eq_left hl, ite_eq_left hlm, abs_neg]
        have hmem : (l, q, false) ∈ S := by grind
        simpa [hfam] using hsmall (l, q, false) hmem s hs' hsδ y
      · rw [ite_eq_right hl, abs_zero]; split_ifs <;> simp [hη0]
  by_cases hl : l ≤ Lm
  · set Abar : ℝ := CR * (η + η * |ν * l|⁻¹) with hAbar
    have hA : ∀ s ∈ Icc B.tIn t, ∀ y : R2,
        ‖R.Rhat t s‖ * (|(Layer.Pres2.neg F).th.coef l q s y| +
          |(Layer.Pres2.neg F).om.coef l q s y / (B.nu κ p.N * l)|) ≤ Abar := by
      intro s hs y
      have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
      obtain ⟨h1, h2⟩ := hcoef s hs y
      rw [ite_eq_left hl] at h1 h2
      have h2' : |(Layer.Pres2.neg F).om.coef l q s y / (B.nu κ p.N * l)| ≤ η * |ν * l|⁻¹ := by
        rw [abs_div, div_eq_mul_inv, ← hν]
        exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (abs_nonneg _))
      calc ‖R.Rhat t s‖ * (|(Layer.Pres2.neg F).th.coef l q s y| +
          |(Layer.Pres2.neg F).om.coef l q s y / (B.nu κ p.N * l)|)
          ≤ CR * (η + η * |ν * l|⁻¹) :=
            mul_le_mul (hCR t ht s hs') (add_le_add h1 h2') (by positivity) hCR0
        _ = Abar := rfl
    obtain ⟨bth, bom⟩ := layer_flat_at_insertion_ring_s_cyl_3_aux_duh R p.N (Layer.Pres2.neg F) l q
        t ht.1 x Abar hA
    have hinv := layer_flat_at_insertion_ring_s_cyl_3_aux_invnl ν l
    have hlm : (l : ℝ) ≤ Lm := by exact_mod_cast hl
    have htt : 0 ≤ t - B.tIn := sub_nonneg.2 ht.1
    have hk1 : Abar ≤ CR * (η + η * |ν|⁻¹) := by
      rw [hAbar]; exact mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hinv hη0) η) hCR0
    have hk2 : |B.nu κ p.N * l| * Abar ≤ CR * (|ν| * Lm * η + η) := by
      rw [hAbar, ← hν]
      have e1 : |ν * l| * (CR * (η + η * |ν * l|⁻¹)) =
          CR * (|ν * l| * η + η * (|ν * l| * |ν * l|⁻¹)) := by ring
      rw [e1]
      have hh : |ν * l| * |ν * l|⁻¹ ≤ 1 := by
        rcases eq_or_ne (|ν * (l : ℝ)|) 0 with h | h
        · rw [h]; simp
        · rw [mul_inv_cancel₀ h]
      have hνl : |ν * l| ≤ |ν| * Lm := by
        rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hlm (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hCR0
      exact add_le_add (mul_le_mul_of_nonneg_right hνl hη0) (mul_le_of_le_one_right hη0 hh)
    have hst1 : CR * (1 + |ν|⁻¹) ≤ D := by
      have : 0 ≤ CR * (1 + |ν| * Lm) + 1 := by positivity
      linarith
    have hst2 : CR * (|ν| * Lm + 1) ≤ D := by
      have : 0 ≤ CR * (1 + |ν|⁻¹) + 1 := by positivity
      linarith
    have hηD : η * D = ε := by rw [hη]; field_simp
    have hfin1 : CR * (η + η * |ν|⁻¹) ≤ ε := by
      have : CR * (η + η * |ν|⁻¹) = η * (CR * (1 + |ν|⁻¹)) := by ring
      rw [this, ← hηD]; exact mul_le_mul_of_nonneg_left hst1 hη0
    have hfin2 : CR * (|ν| * Lm * η + η) ≤ ε := by
      have : CR * (|ν| * Lm * η + η) = η * (CR * (|ν| * Lm + 1)) := by ring
      rw [this, ← hηD]; exact mul_le_mul_of_nonneg_left hst2 hη0
    constructor
    · exact bth.trans (mul_le_mul_of_nonneg_right (hk1.trans hfin1) htt)
    · calc |(Layer.duhamel R p.N (Layer.Pres2.neg F)).om.g l q t x| ≤
            |B.nu κ p.N * l| * (Abar * (t - B.tIn)) := bom
        _ = (|B.nu κ p.N * l| * Abar) * (t - B.tIn) := by ring
        _ ≤ ε * (t - B.tIn) := mul_le_mul_of_nonneg_right (hk2.trans hfin2) htt
  · have hA : ∀ s ∈ Icc B.tIn t, ∀ y : R2,
        ‖R.Rhat t s‖ * (|(Layer.Pres2.neg F).th.coef l q s y| +
          |(Layer.Pres2.neg F).om.coef l q s y / (B.nu κ p.N * l)|) ≤ 0 := by
      intro s hs y
      obtain ⟨h1, h2⟩ := hcoef s hs y
      rw [ite_eq_right hl] at h1 h2
      have e1 : (Layer.Pres2.neg F).th.coef l q s y = 0 := abs_nonpos_iff.1 h1
      have e2 : (Layer.Pres2.neg F).om.coef l q s y = 0 := abs_nonpos_iff.1 h2
      rw [e1, e2]; simp
    obtain ⟨bth, bom⟩ := layer_flat_at_insertion_ring_s_cyl_3_aux_duh R p.N (Layer.Pres2.neg F) l
        q t ht.1 x 0 hA
    have htt : 0 ≤ ε * (t - B.tIn) := mul_nonneg hε.le (sub_nonneg.2 ht.1)
    constructor
    · exact bth.trans (by simpa using htt)
    · exact bom.trans (by simpa using htt)

/-- The first piece is `o(t - tIn)` at the insertion time, uniformly in the offset. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_main_small (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc B.tIn B.τ, t < B.tIn + δ → ∀ (l : ℕ) (q : Fin 2) (x : R2),
      |(piece Pr p R Nprev 1).th.g l q t x| ≤ ε * (t - B.tIn) ∧
      |(piece Pr p R Nprev 1).om.g l q t x| ≤ ε * (t - B.tIn) := by
  intro ε hε
  obtain ⟨CR, hCR0, hCR⟩ := layer_flat_at_insertion_ring_s_cyl_3_aux_Rbound p R K Nprev Cg hH
  have hNp : 0 < Nprev := by linarith [hH.gauge.Nprev.1]
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  set D : ℝ := CR * p.thetaSeed * (1 + |B.nu κ p.N|) + 1
  have hD0 : 0 < D := by positivity
  obtain ⟨δ, hδ, hw⟩ := layer_flat_at_insertion_ring_s_cyl_3_aux_ramp Pr B Nprev hNp (ε / D)
      (div_pos hε hD0)
  refine ⟨δ, hδ, fun t ht htδ l q x ↦ ?_⟩
  obtain ⟨b1, b2⟩ := layer_flat_at_insertion_ring_s_cyl_3_aux_main_bd Pr p R Nprev t l q x
  have hwt := hw t ht.1 htδ
  have hR := hCR t ht B.tIn ⟨le_rfl, hH.wf.tIn_lt.le⟩
  have htt : 0 ≤ t - B.tIn := sub_nonneg.2 ht.1
  have hkey : |ramp Pr B Nprev t| * ‖R.Rhat t B.tIn‖ * p.thetaSeed * (1 + |B.nu κ p.N|) ≤
      ε * (t - B.tIn) := by
    calc |ramp Pr B Nprev t| * ‖R.Rhat t B.tIn‖ * p.thetaSeed * (1 + |B.nu κ p.N|)
        ≤ (ε / D * (t - B.tIn)) * CR * p.thetaSeed * (1 + |B.nu κ p.N|) := by
          gcongr
      _ = ε / D * (CR * p.thetaSeed * (1 + |B.nu κ p.N|)) * (t - B.tIn) := by ring
      _ ≤ ε / D * D * (t - B.tIn) := by grind
      _ = ε * (t - B.tIn) := by rw [div_mul_cancel₀ _ hD0.ne']
  have hnn : 0 ≤ |ramp Pr B Nprev t| * ‖R.Rhat t B.tIn‖ * p.thetaSeed := by positivity
  constructor
  · refine b1.trans (le_trans ?_ hkey)
    have : (1 : ℝ) ≤ 1 + |B.nu κ p.N| := by linarith [abs_nonneg (B.nu κ p.N)]
    exact le_mul_of_one_le_right hnn this
  · refine b2.trans (le_trans ?_ hkey)
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (B.nu κ p.N)]) hnn

/-- All pieces up to `J` are `o(t - tIn)` at the insertion time, uniformly. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_small_all (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ (J : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc B.tIn B.τ, t < B.tIn + δ → ∀ j, 1 ≤ j → j ≤ J →
      ∀ (l : ℕ) (q : Fin 2) (x : R2),
      |(piece Pr p R Nprev j).th.g l q t x| ≤ ε * (t - B.tIn) ∧
      |(piece Pr p R Nprev j).om.g l q t x| ≤ ε * (t - B.tIn) := by
  intro J
  induction J with
  | zero => intro ε _; exact ⟨1, one_pos, fun t _ _ j hj hj0 ↦ absurd (hj.trans hj0) (by omega)⟩
  | succ J ih =>
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ : ∃ δ > 0, ∀ t ∈ Icc B.tIn B.τ, t < B.tIn + δ →
        ∀ (l : ℕ) (q : Fin 2) (x : R2),
        |(piece Pr p R Nprev (J + 1)).th.g l q t x| ≤ ε * (t - B.tIn) ∧
        |(piece Pr p R Nprev (J + 1)).om.g l q t x| ≤ ε * (t - B.tIn) := by
      rcases Nat.eq_zero_or_pos J with hJ | hJ
      · subst hJ; exact layer_flat_at_insertion_ring_s_cyl_3_aux_main_small Pr p R K
            Nprev Cg hH ε hε
      · exact layer_flat_at_insertion_ring_s_cyl_3_aux_duh_small Pr p R K Nprev Cg hH J hJ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht htδ j hj hjJ l q x ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hjJ with hlt | heq
    · exact h₁ t ht (lt_of_lt_of_le htδ (by linarith [min_le_left δ₁ δ₂])) j hj (by omega) l q x
    · rw [heq]; exact h₂ t ht (lt_of_lt_of_le htδ (by linarith [min_le_right δ₁ δ₂])) l q x

/-- A function vanishing at `a` with `|f t| ≤ ε (t - a)` near `a` for every `ε` has zero right
derivative at `a`. -/
private theorem layer_flat_at_insertion_ring_s_cyl_3_aux_deriv0 (f : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (h0 : f a = 0)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc a b, t < a + δ → |f t| ≤ ε * (t - a)) :
    derivWithin f (Icc a b) a = 0 := by
  have hd : HasDerivWithinAt f 0 (Icc a b) a := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδ'⟩ := h c hc
    have hmem : Icc a b ∩ Iio (a + δ) ∈ 𝓝[Icc a b] a :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
    refine Filter.mem_of_superset hmem ?_
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have := hδ' t ht1 ht2
    simp only [Set.mem_ofPred_eq, h0, sub_zero, smul_zero, Real.norm_eq_abs]
    rwa [abs_of_nonneg (by linarith [ht1.1] : (0 : ℝ) ≤ t - a)]
  exact hd.derivWithin (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le))

/-- The ring layer is flat at insertion: its swirl, its uncorrected vorticity and the correction
coefficient have zero time derivative at the insertion time. -/
theorem layer_flat_at_insertion_ring (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    (∀ x, derivWithin (fun s ↦ gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) B.tIn = 0) ∧
    (∀ x, derivWithin (fun s ↦ omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) B.tIn = 0) ∧
    derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) B.tIn = 0 := by
  classical
  have hlt : B.tIn < B.τ := hH.wf.tIn_lt
  have hvan := layer_flat_at_insertion_ring_s_cyl_3_aux_van Pr p R Nprev
  set T : ℝ := ∑ j ∈ Finset.range p.M,
      ((((piece Pr p R Nprev (j + 1)).th.L : ℝ) + 1) * 2 +
        (((piece Pr p R Nprev (j + 1)).om.L : ℝ) + 1) * 2) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ by positivity
  clear_value T
  have hsmall := layer_flat_at_insertion_ring_s_cyl_3_aux_small_all Pr p R K Nprev Cg hH p.M
  have hΓ : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc B.tIn B.τ, t < B.tIn + δ → ∀ x,
      |gamLayer Pr p R Nprev t x| ≤ T * ε * (t - B.tIn) ∧ |omegaPiecesR Pr p R Nprev t x| ≤
          T * ε * (t - B.tIn) := by
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := hsmall ε hε
    refine ⟨δ, hδ, fun t ht htδ x ↦ ?_⟩
    have htt : 0 ≤ t - B.tIn := sub_nonneg.2 ht.1
    have hb : ∀ j ∈ Finset.range p.M, ∀ (l : ℕ) (q : Fin 2),
        |(piece Pr p R Nprev (j + 1)).th.g l q t x * Real.sin (Layer.Pres2.phase R.X p.N l q t x)| ≤
            ε * (t - B.tIn) ∧
        |(piece Pr p R Nprev (j + 1)).om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤
            ε * (t - B.tIn) := by
      intro j hj l q
      have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.mp hj; omega
      obtain ⟨h1, h2⟩ := hs t ht htδ (j + 1) (by omega) hjM l q x
      constructor
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h1
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2
    have hsumbound : ∀ (_ : Layer.Pres2) (L : ℕ) (g : ℕ → Fin 2 → ℝ),
        (∀ l q, |g l q| ≤ ε * (t - B.tIn)) →
        |∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2, g l q| ≤
          ((L : ℝ) + 1) * 2 * (ε * (t - B.tIn)) := by
      intro _ L g hg
      calc |∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2, g l q|
          ≤ ∑ l ∈ Finset.range (L + 1), |∑ q : Fin 2, g l q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2, |g l q| :=
            Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (L + 1), ∑ _ : Fin 2, ε * (t - B.tIn) :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun q _ ↦ hg l q
        _ = ((L : ℝ) + 1) * 2 * (ε * (t - B.tIn)) := by cas
    constructor
    · have e : gamLayer Pr p R Nprev t x = ∑ j ∈ Finset.range p.M,
          Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x := by
        rfl
      rw [e]
      calc |∑ j ∈ Finset.range p.M, Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x|
          ≤ ∑ j ∈ Finset.range p.M, |Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range p.M, (((piece Pr p R Nprev (j + 1)).th.L : ℝ) + 1) * 2 *
            (ε * (t - B.tIn)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            unfold Layer.Pres2.realTh
            exact hsumbound (piece Pr p R Nprev (j + 1)) _ _ (fun l q ↦ (hb j hj l q).1)
        _ ≤ T * ε * (t - B.tIn) := by
            rw [hT, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have : 0 ≤ (((piece Pr p R Nprev (j + 1)).om.L : ℝ) + 1) * 2 * (ε * (t - B.tIn)) := by
              positivity
            nlinarith
    · have e : omegaPiecesR Pr p R Nprev t x = ∑ j ∈ Finset.range p.M,
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t x := by
        rfl
      rw [e]
      calc |∑ j ∈ Finset.range p.M, Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t x|
          ≤ ∑ j ∈ Finset.range p.M, |Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range p.M, (((piece Pr p R Nprev (j + 1)).om.L : ℝ) + 1) * 2 *
            (ε * (t - B.tIn)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            unfold Layer.Pres2.realOm
            exact hsumbound (piece Pr p R Nprev (j + 1)) _ _ (fun l q ↦ (hb j hj l q).2)
        _ ≤ T * ε * (t - B.tIn) := by
            rw [hT, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have : 0 ≤ (((piece Pr p R Nprev (j + 1)).th.L : ℝ) + 1) * 2 * (ε * (t - B.tIn)) := by
              positivity
            nlinarith
  have hΓ0 : ∀ x, gamLayer Pr p R Nprev B.tIn x = 0 ∧ omegaPiecesR Pr p R Nprev B.tIn x = 0 := by
    intro x
    constructor
    · simp only [gamLayer, gamUpTo, Layer.Pres2.realTh]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦
          Finset.sum_eq_zero fun q _ ↦ ?_
      rw [(hvan (j + 1) (by omega) l q x).1, zero_mul]
    · simp only [omegaPiecesR, omUpTo, Layer.Pres2.realOm]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦
          Finset.sum_eq_zero fun q _ ↦ ?_
      rw [(hvan (j + 1) (by omega) l q x).2, zero_mul]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · refine layer_flat_at_insertion_ring_s_cyl_3_aux_deriv0 _ _ _ hlt (hΓ0 x).1 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hΓ (ε / (T + 1)) (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun t ht htδ ↦ ((h t ht htδ x).1).trans ?_⟩
    have htt : 0 ≤ t - B.tIn := sub_nonneg.2 ht.1
    apply mul_le_mul_of_nonneg_right _ htt
    rw [mul_div_assoc']
    exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
  · refine layer_flat_at_insertion_ring_s_cyl_3_aux_deriv0 _ _ _ hlt (hΓ0 x).2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hΓ (ε / (T + 1)) (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun t ht htδ ↦ ((h t ht htδ x).2).trans ?_⟩
    have htt : 0 ≤ t - B.tIn := sub_nonneg.2 ht.1
    apply mul_le_mul_of_nonneg_right _ htt
    rw [mul_div_assoc']
    exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
  · set r : ℝ := p.gammaStar * p.ell with hr
    set S : Set R2 := Metric.closedBall (0 : R2) r with hS
    have hSvol : MeasureTheory.volume S < ⊤ := by rw [hS]; exact measure_closedBall_lt_top
    set V : ℝ := (MeasureTheory.volume S).toReal with hV
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hzero : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ S, omegaPiecesR Pr p R Nprev t x = 0 := by
      intro t ht x hx
      simp only [omegaPiecesR, omUpTo, Layer.Pres2.realOm]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦
          Finset.sum_eq_zero fun q _ ↦ ?_
      have h :=
        (pjw_s_pot_6_auxdSupp Pr p R K Nprev Cg hH (j + 1) (j + 1) t ht l q x
            (by rwa [hS, hr] at hx)).2
      have e : pieceFam Pr p R Nprev (j + 1) (j + 1) = piece Pr p R Nprev (j + 1) := rfl
      rw [e] at h
      rw [h, zero_mul]
    have hc0 : corrCoeffN Pr p R Nprev B.tIn = 0 := by
      unfold corrCoeffN corrCoeffR
      have : (fun x ↦ omegaPiecesR Pr p R Nprev B.tIn x) = fun _ ↦ 0 := funext fun x ↦ (hΓ0 x).2
      rw [this]; simp
    refine layer_flat_at_insertion_ring_s_cyl_3_aux_deriv0 _ _ _ hlt hc0 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hΓ (ε / ((T + 1) * (V + 1))) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun t ht htδ ↦ ?_⟩
    have htt : 0 ≤ t - B.tIn := sub_nonneg.2 ht.1
    set Cb : ℝ := T * (ε / ((T + 1) * (V + 1))) * (t - B.tIn) with hCb
    have hbound : ∀ x ∈ S, ‖omegaPiecesR Pr p R Nprev t x‖ ≤ Cb := fun x _ ↦ by
      rw [Real.norm_eq_abs]; exact (h t ht htδ x).2
    have hint : ∫ x in S, omegaPiecesR Pr p R Nprev t x = ∫ x, omegaPiecesR Pr p R Nprev t x :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero t ht x hx
    unfold corrCoeffN corrCoeffR
    rw [abs_neg, ← hint]
    calc |∫ x in S, omegaPiecesR Pr p R Nprev t x| ≤ Cb * V := by
          rw [← Real.norm_eq_abs, hV]
          exact MeasureTheory.norm_setIntegral_le_of_norm_le_const hSvol hbound
      _ ≤ ε * (t - B.tIn) := by
          rw [hCb]
          have h1 : T * (ε / ((T + 1) * (V + 1))) * (t - B.tIn) * V =
              (T / (T + 1)) * (V / (V + 1)) * (ε * (t - B.tIn)) := by grind
          rw [h1]
          have h2 : T / (T + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          have h3 : V / (V + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          calc T / (T + 1) * (V / (V + 1)) * (ε * (t - B.tIn)) ≤ 1 * 1 * (ε * (t - B.tIn)) := by
                gcongr
            _ = ε * (t - B.tIn) := by ring

/-- The half-plane `x 1 > -3 r₀ / 4` is open and contains the node offset 0. -/
theorem isOpen_halfPlane_zero_mem (g : RingGeom) : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
    (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  constructor
  · change IsOpen {x : R2 | -(3 * g.r₀ / 4) < x 1}
    exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  · change -(3 * g.r₀ / 4) < (0 : R2) 1
    have := g.r₀_pos
    simp only [PiLp.zero_apply]
    linarith

/-- Iterated partial derivatives of a jointly smooth field on `[a, b] × V` are jointly smooth, and
its jets at the node are smooth in time. -/
theorem contDiffOn_iteratedPartialDeriv_jets (g : ℝ → ℝ^2 → ℝ) (a b : ℝ) (hab : a < b)
    (V : Set (ℝ^2)) (hV : IsOpen V)
    (h0 : (0 : ℝ^2) ∈ V) (hg : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ g z.1 z.2) (Icc a b ×ˢ V))
    (L : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ iteratedPartialDeriv L (g z.1) z.2) (Icc a b ×ˢ V) ∧
      ∀ p q : ℕ, ContDiffOn ℝ ∞ (fun t ↦ Analysis.mixedPartial p q (g t) 0) (Icc a b) := by
  have key : ∀ L' : List (Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ^2 ↦ iteratedPartialDeriv L' (g z.1) z.2) (Icc a b ×ˢ V) := by
    intro L'
    induction L' with
    | nil => simpa [iteratedPartialDeriv_word] using hg
    | cons i w ih =>
      have h :=
        (Kit.fderiv_slice_contDiffOn_open (fun t x ↦
            iteratedPartialDeriv w (g t) x) a b hab V hV ih).2
      have h2 := h.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))
      simpa [iteratedPartialDeriv_word, PDE.partialDeriv] using h2
  refine ⟨key L, fun p q ↦ ?_⟩
  have h1 := (key (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2))).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, h0⟩)
  simpa [Analysis.mixedPartial, Function.comp_def] using h1

/-- Admissible sources form a vector space. -/
theorem admSrc_smul_add_smul {r₀ : ℝ} {f h : R2 → ℝ} (hf : Ring3D.AdmSrc r₀ f)
    (hh : Ring3D.AdmSrc r₀ h)
    (a b : ℝ) : Ring3D.AdmSrc r₀ (a • f + b • h) := by
  obtain ⟨hfs, hfc, hft⟩ := hf
  obtain ⟨hhs, hhc, hht⟩ := hh
  have hsub : tsupport (a • f + b • h) ⊆ tsupport f ∪ tsupport h := by
    refine closure_minimal (fun y hy ↦ ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    apply hy
    simp [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
  refine ⟨?_, (hfc.union hhc).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (Set.union_subset hft hht)⟩
  change ContDiff ℝ ∞ (fun y ↦ a * f y + b * h y)
  exact (contDiff_const.mul hfs).add (contDiff_const.mul hhs)

/-- Zero is an admissible source. -/
theorem admSrc_zero (r₀ : ℝ) : Ring3D.AdmSrc r₀ (0 : R2 → ℝ) := by
  refine ⟨contDiff_const, HasCompactSupport.intro isCompact_empty (fun x _ ↦ rfl), ?_⟩
  intro y hy
  rw [tsupport, Function.support_zero, closure_empty] at hy
  exact hy.elim

/-- The velocity law is additive on finite sums of admissible sources, and the sum is admissible. -/
theorem velocity_law_finset_sum {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K) {ι : Type*}
    (s : Finset ι) (f : ι → R2 → ℝ) (hf : ∀ i ∈ s, Ring3D.AdmSrc r₀ (f i)) :
    K (∑ i ∈ s, f i) = ∑ i ∈ s, K (f i) ∧ Ring3D.AdmSrc r₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_, admSrc_zero r₀⟩
    have h := hK.linear 0 0 0 0 (admSrc_zero r₀)
        (admSrc_zero r₀)
    simpa using h
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hlin := hK.linear (f a) (∑ i ∈ s, f i) 1 1 hfa ih2
    simp only [one_smul] at hlin
    refine ⟨by rw [hlin, ih1], ?_⟩
    have := admSrc_smul_add_smul hfa ih2 1 1
    simpa using this

/-- A smooth function supported in the disc of radius `R₀ / 2`, translated to an admissible node, is
admissible. -/
theorem admSrc_comp_sub_node (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) {f : R2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hft : tsupport f ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2)) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) := by
  have hcomp : (fun y ↦ f (y - xc)) = f ∘ Homeomorph.subRight xc := by rfl
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport f) hft
  have hts : tsupport (fun y ↦ f (y - xc)) = Homeomorph.subRight xc ⁻¹' tsupport f := by
    rw [hcomp, tsupport, tsupport, Function.support_comp_eq_preimage, Homeomorph.preimage_closure]
  refine ⟨hf.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · rw [hcomp]; exact hfc.comp_homeomorph _
  · intro y hy
    rw [hts] at hy
    have h1 : y - xc ∈ Metric.closedBall (0 : R2) (g.R₀ / 2) := hft (by simpa using hy)
    have h2 : ‖y - xc‖ ≤ g.R₀ / 2 := by simpa using h1
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h4 : ‖y‖ ≤ ‖y - xc‖ + ‖xc‖ := by
      have := norm_add_le (y - xc) xc; rwa [sub_add_cancel] at this
    have h5 : |y 1| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 1; simpa using this
    change -g.r₀ < y 1
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp h5).1
    linarith

/-- The realized vorticity of each piece is smooth, supported in the closed ball of radius `γ* ℓ`,
and `γ* ℓ ≤ R₀ / 2`. -/
private theorem prop49_i_ring_s_pot_0_aux_om (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
      tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∧ p.gammaStar * p.ell ≤ g.R₀ / 2 := by
  have hph := hH.phase t ht
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hph.hx
  have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hph.ℓ'_le.trans (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have henv : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) ∧
      ∀ y, y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      (piece Pr p R Nprev j).om.g l q t y = 0 := by
    intro l q
    obtain ⟨-, ⟨hs, -⟩, -, -⟩ := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj t ht l q
    refine ⟨hs, fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hh ↦ hy ?_⟩
    exact hseed ((hsup j hj l q).2.1 hh)
  refine ⟨?_, ?_, hℓ⟩
  · unfold Layer.Pres2.realOm
    refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ (henv l q).1.mul ?_
    unfold Layer.Pres2.phase
    exact Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const)
  · have hzero : ∀ y, y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t y = 0 := by
      intro y hy
      unfold Layer.Pres2.realOm
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [(henv l q).2 y hy, zero_mul]
    exact closure_minimal (fun y (hy : _ ≠ 0) ↦ by_contra fun hn ↦
      hy (hzero y fun hb ↦ hn (Metric.ball_subset_closedBall hb))) Metric.isClosed_closedBall

/-- The layer velocity is the velocity of the pieces plus the correction coefficient times the bump
velocity. -/
theorem vLayer_eq (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x, vLayer Kop Pr p R Nprev χ₀ t x =
      velUpTo Kop Pr p R Nprev p.M t x + corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t x := by
  intro t ht x
  have hxc := hH.wf.node_ok t ht
  have hadm : ∀ j ∈ Finset.range p.M, Ring3D.AdmSrc g.r₀
      (fun y ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t (y - B.xc t)) := by
    intro j _
    obtain ⟨h1, h2, hℓ⟩ := prop49_i_ring_s_pot_0_aux_om g Pr p R K Nprev Cg hH (j + 1)
        (by omega) t ht
    exact admSrc_comp_sub_node g (B.xc t) hxc h1
        (h2.trans (Metric.closedBall_subset_closedBall hℓ))
  have hχadm : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc t)) :=
    admSrc_comp_sub_node g (B.xc t) hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨hKsum, hsadm⟩ := velocity_law_finset_sum hK (Finset.range p.M)
    (fun j ↦ fun y ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t (y - B.xc t)) hadm
  have hfun : (fun y ↦ omegaLayerR Pr p R Nprev χ₀ t (y - B.xc t)) =
      (1 : ℝ) • (∑ j ∈ Finset.range p.M,
        fun y ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t (y - B.xc t)) +
      corrCoeffN Pr p R Nprev t • (fun y ↦ χ₀ (y - B.xc t)) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul]
    unfold omegaLayerR omegaCorrected corrCoeffN omegaPiecesR omUpTo
    rfl
  have hlin := hK.linear _ _ 1 (corrCoeffN Pr p R Nprev t) hsadm hχadm
  unfold vLayer velFormRing KN
  rw [hfun, hlin, hKsum]
  simp only [one_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rfl

/-- The correction coefficient is differentiable within the window. -/
theorem differentiableWithinAt_corrCoeffN (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, DifferentiableWithinAt ℝ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) t := by
  intro t ht
  have hjs := piece_jointSmooth_ring Pr p.β Cg p rfl R K Nprev hH
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hsuppg : ∀ j (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (piece Pr p R Nprev (j + 1)).om.g l q τ x = 0 := by
    intro j l q τ hτ x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH τ hτ
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp (j + 1) (Nat.succ_pos j) l q).2.1 h)))
  have hkey := fun (j l : ℕ) (q : Fin 2) ↦ Layer.hasDerivWithinAt_integral_mul_cos_phase hab R.X
    (corrector_small_N_s_for_2_aux_Xjoint R hwf) p.N l q ((piece Pr p R Nprev (j + 1)).om.g l q)
    (p.gammaStar * p.ell) (((hjs (j + 1) (Nat.succ_pos j) l q).2.1).of_le
      (by exact_mod_cast le_top))
    (hsuppg j l q)
  choose F' _ hintg _ hder using hkey
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range p.M) fun j _ ↦
    HasDerivWithinAt.fun_sum (u := Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1)) fun l _ ↦
      HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun q _ ↦ hder j l q t ht
  have heq : ∀ τ ∈ Icc B.tIn B.τ, corrCoeffN Pr p R Nprev τ =
      -(∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        ∫ x, (piece Pr p R Nprev (j + 1)).om.g l q τ x *
          Real.cos (Layer.Pres2.phase R.X p.N l q τ x)) := by
    intro τ hτ
    unfold corrCoeffN corrCoeffR
    congr 1
    have h1 : (fun x ↦ omegaPiecesR Pr p R Nprev τ x) = fun x ↦ ∑ j ∈ Finset.range p.M,
        ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
          (piece Pr p R Nprev (j + 1)).om.g l q τ x *
            Real.cos (Layer.Pres2.phase R.X p.N l q τ x) := by
      rfl
    rw [show (∫ x, omegaPiecesR Pr p R Nprev τ x) = ∫ x,
        (fun x ↦ omegaPiecesR Pr p R Nprev τ x) x from rfl, h1]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ ?_]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact integral_finsetSum _ fun q _ ↦ hintg j l q τ hτ
      · exact integrable_finsetSum _ fun q _ ↦ hintg j l q τ hτ
    · exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hintg j l q τ hτ
  exact (hsum.neg.congr_of_mem (fun τ hτ ↦ heq τ hτ) ht).differentiableWithinAt

/-- Advection is linear in the velocity. -/
private theorem prop49_i_ring_s_pot_0_aux_advect_v (v w : R2 → R2) (c : ℝ) (f : R2 → ℝ) (x : R2) :
    advect (fun y ↦ v y + c • w y) f x = advect v f x + c * advect w f x := by
  simp only [advect, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Proposition 4.9 (i) on the ring: past a threshold in `N`, background plus layer solves the ring
equations with the layer forces. At every time of the stage and every offset with `r > 0`, the layer
swirl has time derivative `FlayerGam` minus its advection by the total velocity and the advection of
the background swirl by the layer velocity, and the layer vorticity satisfies the analogous equation
with the ring stretching and torque terms. -/
theorem add_layer_solves_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
        (χ₀ : R2 → ℝ), IsCorrectorBumpN g χ₀ →
      RecipeHyp p R K Nprev Cg →
      ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
        HasDerivWithinAt (fun s ↦ gamLayer Pr p R Nprev s x)
          (FlayerGam Kop Pr p R Nprev χ₀ t x
            - advect (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) (gamLayer Pr p R Nprev t) x
            - advect (vLayer Kop Pr p R Nprev χ₀ t) (B.Th t) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ omegaLayerR Pr p R Nprev χ₀ s x)
          (FlayerOm Kop Pr p R Nprev χ₀ t x
            + (stretchFrame g B (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) t x *
                  (B.Om t x + omegaLayerR Pr p R Nprev χ₀ t x)
                - stretchFrame g B (B.U t) t x * B.Om t x)
            + (torqueFrame g (B.xc t) (fun y ↦ B.Th t y + gamLayer Pr p R Nprev t y) x
                - torqueFrame g (B.xc t) (B.Th t) x)
            - advect (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y)
              (omegaLayerR Pr p R Nprev χ₀ t) x
            - advect (vLayer Kop Pr p R Nprev χ₀ t) (B.Om t) x) (Icc B.tIn B.τ) t := by
  refine ⟨0, ?_⟩
  intro p _ _ κ B R K Nprev χ₀ hχ hH t ht x hx
  have hwf := hH.wf
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  obtain ⟨hDth, hDom⟩ := gamUpTo_solves_ring Pr Cg p R K Nprev Kop hK hH p.M hM1 t ht x hx
  have I3 : ∀ y, vLayer Kop Pr p R Nprev χ₀ t y =
      velUpTo Kop Pr p R Nprev p.M t y + corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t y :=
    vLayer_eq g Kop hK Pr p R K Nprev Cg χ₀ hχ hH t ht
  have hc : HasDerivWithinAt (corrCoeffN Pr p R Nprev)
      (derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) t)
      (Icc B.tIn B.τ) t :=
        (differentiableWithinAt_corrCoeffN g Pr p R K Nprev Cg hH t ht).hasDerivWithinAt
  obtain ⟨hThx, hOmx⟩ := differentiableAt_Th_Om hwf _ ht _ hx
  have hΩd : Differentiable ℝ (omegaPiecesR Pr p R Nprev t) := by
    have hfun : omegaPiecesR Pr p R Nprev t =
        fun y ↦ ∑ j ∈ Finset.range p.M,
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
      rfl
    rw [hfun]
    refine Differentiable.fun_sum fun j _ ↦ ?_
    exact (prop49_i_ring_s_pot_0_aux_om g Pr p R K Nprev Cg hH
        (j + 1) (by omega) t ht).1.differentiable
      (by simp)
  have hΓd : Differentiable ℝ (gamLayer Pr p R Nprev t) := by
    have hph := hH.phase t ht
    have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hph.hx
    have hfun : gamLayer Pr p R Nprev t =
        fun y ↦ ∑ j ∈ Finset.range p.M,
          Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
      rfl
    rw [hfun]
    refine Differentiable.fun_sum fun j _ ↦ ?_
    have hcd : ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t) := by
      unfold Layer.Pres2.realTh
      refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
      obtain ⟨⟨hs, -⟩, -, -, -⟩ :=
        piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH (j + 1) (by omega) t ht l q
      exact hs.mul (Real.contDiff_sin.comp ((contDiff_const.mul hXs).add contDiff_const))
    exact hcd.differentiable (by simp)
  have hχd : Differentiable ℝ (fun y ↦ corrCoeffN Pr p R Nprev t * χ₀ y) :=
    (hχ.smooth.differentiable (by simp)).const_mul _
  have hflat : t = B.tIn → derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) t = 0 := by
    intro h0
    rw [h0]
    exact (layer_flat_at_insertion_ring Pr p R K Nprev Cg hH).2.2
  have hcausal : derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t) t =
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) t := by
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · have he : Icc B.tIn t \ {t} = ∅ := by rw [← h0, Set.Icc_self, Set.sdiff_self]
      have hnot : ¬AccPt t (Filter.principal (Icc B.tIn t)) := by
        rw [accPt_principal_iff_clusterPt, he, clusterPt_principal_iff]
        push Not
        exact ⟨Set.univ, Filter.univ_mem, by simp⟩
      rw [derivWithin_zero_of_not_accPt hnot, hflat h0.symm]
    · exact ((hc.mono (Set.Icc_subset_Icc_right ht.2)).derivWithin
          (uniqueDiffOn_Icc hpos t ⟨ht.1, le_rfl⟩))
  have I1' : gamLayer Pr p R Nprev t = gamUpTo Pr p R Nprev p.M t := rfl
  have I2' : omegaPiecesR Pr p R Nprev t = omUpTo Pr p R Nprev p.M t := rfl
  have I3' : vLayer Kop Pr p R Nprev χ₀ t =
      fun y ↦ velUpTo Kop Pr p R Nprev p.M t y + corrCoeffN Pr p R Nprev t •
        corrVelR Kop B χ₀ t y := funext I3
  constructor
  · refine hDth.congr_deriv ?_
    unfold FlayerGam corrResGam
    rw [BoussinesqBlowup.advect_add_apply _ hThx (hΓd x)]
    simp only [I1', I3', Layer.advect_add_add_smul, prop49_i_ring_s_pot_0_aux_advect_v]
    ring
  · have hfun : (fun s ↦ omegaLayerR Pr p R Nprev χ₀ s x) =
        fun s ↦ omUpTo Pr p R Nprev p.M s x + corrCoeffN Pr p R Nprev s * χ₀ x := by rfl
    rw [hfun]
    refine (hDom.add (hc.mul_const (χ₀ x))).congr_deriv ?_
    unfold FlayerOm corrResOm
    rw [hcausal]
    have hω : omegaLayerR Pr p R Nprev χ₀ t =
        fun y ↦ omegaPiecesR Pr p R Nprev t y + corrCoeffN Pr p R Nprev t * χ₀ y := by rfl
    rw [hω, BoussinesqBlowup.advect_add_apply _ (hΩd x) (hχd x),
      BoussinesqBlowup.advect_add_apply _ hOmx (hΩd x)]
    simp only [I1', I2', I3', Layer.advect_add_add_smul, prop49_i_ring_s_pot_0_aux_advect_v]
    unfold stretchFrame
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The recentred velocity law of a finite sum of admissible sources is the sum of the velocities.
-/
theorem layer_node_census_s_cyl_3_xL5_KN_sum {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K) (xc : R2)
    {ι : Type*} (s : Finset ι) (f : ι → R2 → ℝ)
    (hf : ∀ i ∈ s, Ring3D.AdmSrc r₀ (fun y ↦ f i (y - xc))) :
    KN K xc (fun y ↦ ∑ i ∈ s, f i y) = fun x ↦ ∑ i ∈ s, KN K xc (f i) x := by
  funext x
  unfold KN
  have hfun : (fun y ↦ ∑ i ∈ s, f i (y - xc)) = ∑ i ∈ s, (fun y ↦ f i (y - xc)) := by
    funext y; simp [Finset.sum_apply]
  rw [hfun, (velocity_law_finset_sum hK s (fun i ↦ fun y ↦ f i (y - xc)) hf).1]
  simp [Finset.sum_apply]

/-- The recentred velocity law is linear on admissible sources. -/
theorem layer_node_census_s_cyl_3_xL5_KN_add_smul {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K) (xc : R2)
    {f h : R2 → ℝ} (hf : Ring3D.AdmSrc r₀ (fun y ↦ f (y - xc)))
    (hh : Ring3D.AdmSrc r₀ (fun y ↦ h (y - xc))) (c : ℝ) :
    KN K xc (fun y ↦ f y + c * h y) = fun x ↦ KN K xc f x + c • KN K xc h x := by
  funext x
  unfold KN
  have hfun : (fun y ↦ f (y - xc) + c * h (y - xc)) = (1 : ℝ) • (fun y ↦ f (y - xc)) +
      c • (fun y ↦ h (y - xc)) := by
    funext y; simp
  rw [hfun, hK.linear _ _ 1 c hf hh]
  simp

/-- The recentred velocity law of an admissible source is differentiable at offsets within `R₀ / 2`
of an admissible node. -/
theorem layer_node_census_s_cyl_3_xL5_KN_diffAt (g : RingGeom) {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (xc : R2) (hxc : g.NodeOK xc) {f : R2 → ℝ} (hf : Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)))
    (y : R2) (hy : ‖y‖ ≤ g.R₀ / 2) : DifferentiableAt ℝ (KN K xc f) y := by
  have hopen : IsOpen (Ring3D.halfPlane g.r₀) := by
    have hc : Continuous (fun x : R2 ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    exact isOpen_lt continuous_const hc
  have hmem : xc + y ∈ Ring3D.halfPlane g.r₀ := by
    change -g.r₀ < (xc + y) 1
    have h5 : |(xc + y) 1| ≤ ‖xc + y‖ := by
      have := PiLp.norm_apply_le (xc + y) 1; simpa using this
    have h6 : ‖xc + y‖ ≤ ‖xc‖ + ‖y‖ := norm_add_le _ _
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp h5).1
    linarith
  have hsm := hK.smooth _ hf
  have hd : DifferentiableAt ℝ (K fun z ↦ f (z - xc)) (xc + y) :=
    (hsm.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  unfold KN
  exact hd.comp y ((differentiableAt_const xc).add differentiableAt_id)

/-- The shear map `Layer.shearCLM ξ` has norm at most 2. -/
theorem ivsh_s_lit3_5_aux_shear_norm (ξ : R2) : ‖Layer.shearCLM ξ‖ ≤ 2 := by
  unfold Layer.shearCLM
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hperp : ‖Layer.perp ξ‖ ≤ 2 * ‖ξ‖ := by
    unfold Layer.perp
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    have h0 : |ξ 0| ≤ ‖ξ‖ := by have := PiLp.norm_apply_le ξ 0; simpa using this
    have h1 : |ξ 1| ≤ ‖ξ‖ := by have := PiLp.norm_apply_le ξ 1; simpa using this
    rw [abs_neg]; linarith
  rw [norm_smul, norm_inv, norm_pow, norm_norm,
      ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- The phase gradient at the node is the normalised wave vector, and `N` times it is the wave
vector. -/
theorem layer_node_census_s_cyl_3_xL5_gradV {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N t : ℝ) :
    Layer.gradV (R.X t) 0 = R.xiN t ∧ N • Layer.gradV (R.X t) 0 = R.xi N t := by
  have hpd : ∀ i : Fin 2, pd i (R.X t) 0 = R.xiN t i := by
    intro i
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt t)
    fin_cases i
    · exact h.1
    · exact h.2
  have h1 : Layer.gradV (R.X t) 0 = R.xiN t := by
    rw [BoussinesqBlowup.eq_smul_e_add_smul_e (R.xiN t)]; unfold Layer.gradV; rw [hpd 0, hpd 1]
  exact ⟨h1, by rw [h1]; rfl⟩

/-- The vorticity envelope of the first piece: a single mode `(1, 0)` with explicit value, and band
1. -/
theorem layer_node_census_s_cyl_3_xL5_main_coef {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (Nprev t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).om.g 1 0 t x =
        -(ramp Pr B Nprev t * (B.nu κ p.N * 1 *
          (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) → (piece Pr p R Nprev 1).om.g l q t x = 0) ∧
    (piece Pr p R Nprev 1).om.L = 1 := by
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  rw [hp]
  obtain ⟨-, h2, h3, -, h5⟩ := R.layerKin.smulTime_solOp_seedMode_coef Pr p (ramp Pr B Nprev)
      (P := mainPiece Pr p R Nprev) rfl t x
  exact ⟨h2, fun l q hne ↦ (h3 l q hne).2, h5⟩

/-- The realized vorticity of a presentation is the sum over its modes of packets. -/
theorem layer_node_census_s_cyl_3_xL5_realOm_packets (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Layer.Pres2) (t : ℝ) :
    Layer.Pres2.realOm X N P t = fun y ↦ ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
      Layer.packet N l (X t) (Analysis.slotPhase q) (P.om.g l q t) y := by
  funext y
  unfold Layer.Pres2.realOm Layer.packet Layer.phaseΦ Layer.Pres2.phase Layer.phiL
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring_nf

/-- The vorticity of the pieces is the sum of their realized vorticities. -/
theorem layer_node_census_s_cyl_3_xL5_omegaPieces {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (Nprev t : ℝ) :
    omegaPiecesR Pr p R Nprev t = fun y ↦
      ∑ j ∈ Finset.range p.M, Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by rfl

/-- A finite sum of admissible translated sources is admissible. -/
theorem layer_node_census_s_cyl_3_xL5_adm_sum {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K) (xc : R2)
    {ι : Type*} (s : Finset ι) (f : ι → R2 → ℝ)
    (hf : ∀ i ∈ s, Ring3D.AdmSrc r₀ (fun y ↦ f i (y - xc))) :
    Ring3D.AdmSrc r₀ (fun y ↦ (∑ i ∈ s, f i) (y - xc)) := by
  have h := (velocity_law_finset_sum hK s (fun i ↦ fun y ↦ f i (y - xc)) hf).2
  have hfun : (fun y ↦ (∑ i ∈ s, f i) (y - xc)) = ∑ i ∈ s, (fun y ↦ f i (y - xc)) := by
    funext y; simp [Finset.sum_apply]
  rw [hfun]; exact h

/-- The vorticity envelopes of the pieces are smooth, supported in the ball of radius `γ* ℓ`, and
`γ* ℓ ≤ R₀ / 2`. -/
theorem layer_node_census_s_cyl_3_xL5_env {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (j : ℕ) (hj : 1 ≤ j) (l : ℕ) (q : Fin 2) :
    ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) ∧
    tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
    p.gammaStar * p.ell ≤ g.R₀ / 2 := by
  obtain ⟨-, ⟨hs, -⟩, -, -⟩ := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj t ht l q
  obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    (hH.phase t ht).ℓ'_le.trans
      (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  exact ⟨hs, ((hsup j hj l q).2.1).trans hseed, hℓ⟩

/-- A packet with an envelope supported in the ball of radius `ρ ≤ R₀ / 2` is smooth, supported in
the closed disc of radius `R₀ / 2`, and admissible after translation to the node. -/
theorem layer_node_census_s_cyl_3_xL5_packet_adm (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc)
    {X env : R2 → ℝ}
    (hX : ContDiff ℝ ∞ X) (henv : ContDiff ℝ ∞ env) {ρ : ℝ}
    (hsupp : tsupport env ⊆ Metric.ball (0 : R2) ρ)
    (hρ : ρ ≤ g.R₀ / 2) (N : ℝ) (l : ℕ) (ϑ : ℝ) :
    ContDiff ℝ ∞ (Layer.packet N l X ϑ env) ∧
    tsupport (Layer.packet N l X ϑ env) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) ∧
    Ring3D.AdmSrc g.r₀ (fun y ↦ Layer.packet N l X ϑ env (y - xc)) := by
  have hsm : ContDiff ℝ ∞ (Layer.packet N l X ϑ env) := by
    unfold Layer.packet Layer.phaseΦ Layer.phiL
    exact henv.mul (Real.contDiff_cos.comp
        ((contDiff_const.mul (contDiff_const.mul hX)).add contDiff_const))
  have hts : tsupport (Layer.packet N l X ϑ env) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    unfold Layer.packet
    refine (tsupport_mul_subset_left).trans (hsupp.trans ?_)
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ)
  exact ⟨hsm, hts, admSrc_comp_sub_node g xc hxc hsm hts⟩

end EulerBlowup.Ring.Layer
