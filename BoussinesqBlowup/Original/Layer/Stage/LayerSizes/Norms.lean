/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation

public import BoussinesqBlowup.Original.Layer.Stage.Corrector
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation.Parity

/-!
# Exact equation and `C^k` norms of the layer

Defines the temperature `thetaLayer` and the forces `FlayerTh`, `FlayerOm` of the layer, with the
site gradient `siteGrad` and the shear matrix `shearCLM`, and proves that background plus layer
solves the forced equations exactly (`add_layer_solves`). It bounds the `C^k` norms of the layer's
temperature and vorticity (`cnorm_thetaLayer_le`, `cnorm_omegaLayer_le`) and prepares the
velocity gradient at the site: the Biot–Savart velocity of a harmonic 1 packet with `X(0) = 0`
and of the realised vorticity of a presentation (`biotSavart_realOm_eq_sum`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The temperature of the layer, the sum of the realised temperatures of pieces 0 to `M`. -/
@[expose] def thetaLayer (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  ∑ j ∈ Finset.range (p.M + 1), Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x

/-- The temperature residual of the zero mean correction: the correction coefficient times the
advection of background plus layer temperature by the velocity `corrVel` of the bump `χ_c`. -/
@[expose] def corrResTh (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  corrCoeff Pr p R Nprev t * advect (corrVel Pr) (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) x

/-- The whole temperature force of the layer: the force of all `M` pieces plus the corrector
residual. -/
@[expose] def FlayerTh (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  forceThUpTo Pr p R Nprev p.M t x + corrResTh Pr p R Nprev t x

/-- The whole vorticity force of the layer: the force of all `M` pieces plus the corrector
residual. -/
@[expose] def FlayerOm (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  forceOmUpTo Pr p R Nprev p.M t x + corrResOm Pr p R Nprev t x

/-- The gradient `(∂₀g(0), ∂₁g(0))` of a function at the origin, the site of the layer. -/
@[expose] def siteGrad (g : R2 → ℝ) : R2 := (pd 0 g 0) • e 0 + (pd 1 g 0) • e 1

/-- The shear matrix of a wave vector, `v ↦ ⟨ξ, v⟩ ξ^⊥/|ξ|²`. A plane wave of vorticity amplitude
`Ω` and wave vector `ξ` has velocity gradient `-Ω shear(ξ)` at the origin. -/
@[expose] def shearCLM (ξ : R2) : R2 →L[ℝ] R2 :=
  (‖ξ‖ ^ 2)⁻¹ • ((innerSL ℝ ξ).smulRight (perp ξ))

/-- The Biot–Savart law commutes with constant multiples. -/
theorem biotSavart_const_mul {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (c : ℝ) :
    biotSavart (fun x ↦ c * f x) = fun x ↦ c • biotSavart f x := by
  have hP := Lit.potential_theory_R2
  have hs : ContDiff ℝ ∞ (fun x ↦ c * f x) := contDiff_const.mul hf
  have hsc : HasCompactSupport (fun x ↦ c * f x) := hfc.mul_left
  funext x
  rw [biotSavart_kernel hP _ hs hsc x, biotSavart_kernel hP f hf hfc x, ← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_smul _ _ _)

/-- A finite sum of smooth compactly supported functions is smooth, compactly supported, and
has as velocity the sum of the velocities. -/
theorem biotSavart_finset_sum {ι : Type*} (s : Finset ι) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, F i x) ∧ HasCompactSupport (fun x ↦ ∑ i ∈ s, F i x) ∧
    biotSavart (fun x ↦ ∑ i ∈ s, F i x) = fun x ↦ ∑ i ∈ s, biotSavart (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    have h := biotSavart_const_mul (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero 0
    simp only [mul_zero, zero_smul] at h
    exact h
  | insert a s ha ih =>
    have hfa := hF a (Finset.mem_insert_self a s)
    obtain ⟨hc, hs, hb⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    refine ⟨hfa.1.add hc, hfa.2.add hs, ?_⟩
    rw [biotSavart_add _ _ hfa.1 hfa.2 hc hs, hb]

/-- Above a threshold, the correction coefficient `corrCoeff` is differentiable in time within the
stage. -/
private theorem exists_differentiable_corrCoeff (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, DifferentiableWithinAt ℝ (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t := by
  obtain ⟨N1, h1⟩ := piece_jointSmooth Pr β Cg
  refine ⟨N1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH t ht
  have hjs := h1 p hpβ hpN R K Nprev hG hH
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hsuppg : ∀ j (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (piece Pr p R Nprev (j + 1)).om.g l q τ x = 0 := by
    intro j l q τ hτ x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH τ hτ
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp (j + 1) (Nat.succ_pos j) l q).2.1 h)))
  have hkey := fun (j l : ℕ) (q : Fin 2) ↦ hasDerivWithinAt_integral_mul_cos_phase hab R.X
    (corrector_small_aux_Xjoint R hwf) p.N l q ((piece Pr p R Nprev (j + 1)).om.g l q)
      (p.gammaStar * p.ell)
    (((hjs (j + 1) (Nat.succ_pos j) l q).2.1).of_le (by exact_mod_cast le_top)) (hsuppg j l q)
  choose F' _ hintg _ hder using hkey
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range p.M) fun j _ ↦
    HasDerivWithinAt.fun_sum (u := Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1)) fun l _ ↦
      HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun q _ ↦ hder j l q t ht
  have heq : ∀ τ ∈ Icc B.tIn B.τ, corrCoeff Pr p R Nprev τ =
      -(∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        ∫ x, (piece Pr p R Nprev (j + 1)).om.g l q τ x *
          Real.cos (Pres2.phase R.X p.N l q τ x)) := by
    intro τ hτ
    unfold corrCoeff
    congr 1
    have h1 : (fun x ↦ omegaPieces Pr p R Nprev τ x) = fun x ↦ ∑ j ∈ Finset.range p.M,
        ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
          (piece Pr p R Nprev (j + 1)).om.g l q τ x * Real.cos (Pres2.phase R.X p.N l q τ x) := by
      funext x
      unfold omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) τ x = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
      rfl
    rw [show (∫ x, omegaPieces Pr p R Nprev τ x) = ∫ x,
        (fun x ↦ omegaPieces Pr p R Nprev τ x) x from rfl, h1]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ ?_]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact integral_finsetSum _ fun q _ ↦ hintg j l q τ hτ
      · exact integrable_finsetSum _ fun q _ ↦ hintg j l q τ hτ
    · exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hintg j l q τ hτ
  exact (hsum.neg.congr_of_mem (fun τ hτ ↦ heq τ hτ) ht).differentiableWithinAt

/-- Advection is additive in the advected function at points of differentiability. -/
theorem advect_add_apply (u : R2 → R2) {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : advect u (fun y ↦ f y + g y) x =
      advect u f x + advect u g x := by
  simp only [advect, pd]
  rw [show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg]
  simp only [add_apply]
  ring

/-- Advection by `u + (v + c w)` splits as advection by `u + v` plus `c` times advection by `w`. -/
theorem advect_add_add_smul (u v w : R2 → R2) (c : ℝ) (f : R2 → ℝ) (x : R2) :
    advect (fun y ↦ u y + (v y + c • w y)) f x = advect (fun y ↦ u y + v y) f x +
      c * advect w f x := by
  simp only [advect, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The background vorticity is differentiable at each time of the stage. -/
private theorem differentiable_background_Om (B : Background) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ, Differentiable ℝ (B.Om t) := by
  intro t ht
  have hUt : ContDiff ℝ ∞ (B.U t) :=
    hB.smoothU.comp_contDiff (contDiff_prodMk_right t) (fun y ↦ Set.mk_mem_prod ht (mem_univ y))
  have hUi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ B.U t y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hUt
  have hpd : ∀ (j i : Fin 2), ContDiff ℝ ∞ (pd j (fun y ↦ B.U t y i)) := fun j i ↦
    (contDiff_infty_iff_fderiv.mp (hUi i)).2.clm_apply contDiff_const
  have hcurl : ContDiff ℝ ∞ (curl2 (B.U t)) := (hpd 0 1).sub (hpd 1 0)
  have heq : B.Om t = curl2 (B.U t) := funext (hB.Om_eq t ht)
  rw [heq]
  exact hcurl.differentiable (by simp)

/-- Proposition 4.9(i), the exact equation. Above a threshold, if the background solves the forced
Boussinesq equations with forces `FoldTh`, `FoldOm`, then background plus layer solves them with
forces `FoldTh + FlayerTh` and `FoldOm + FlayerOm`. The equation is exact and nonlinear, the layer's
own advection included. -/
theorem add_layer_solves (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ)
        (FoldTh FoldOm : ℝ → R2 → ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ B.Th s x) (FoldTh t x - advect (B.U t) (B.Th t) x)
          (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ B.Om s x)
          (FoldOm t x + κ * pd 0 (B.Th t) x - advect (B.U t) (B.Om t) x) (Icc B.tIn B.τ) t) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ B.Th s x + thetaLayer Pr p R Nprev s x)
          (FoldTh t x + FlayerTh Pr p R Nprev t x
            - advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
                (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ B.Om s x + omegaLayer Pr p R Nprev s x)
          (FoldOm t x + FlayerOm Pr p R Nprev t x
            + κ * pd 0 (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) x
            - advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
                (fun y ↦ B.Om t y + omegaLayer Pr p R Nprev t y) x) (Icc B.tIn B.τ) t := by
  obtain ⟨N47, h47⟩ := add_thetaUpTo_solves Pr β Cg
  obtain ⟨Ns, hs⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨Nc, hcd⟩ := exists_differentiable_corrCoeff Pr β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  refine ⟨max (max N47 Ns) (max Nc N0), ?_⟩
  intro p hpβ hpN κ B R K Nprev FoldTh FoldOm hG hH hP hold t ht x
  have hN47 : N47 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hNs : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNc : Nc ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN0 : N0 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hwf := hH.wf
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  obtain ⟨hΩs, -, -⟩ := hs p hpβ hNs R K Nprev hG hH t ht
  have hc : HasDerivWithinAt (corrCoeff Pr p R Nprev)
      (derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t)
      (Icc B.tIn B.τ) t := (hcd p hpβ hNc R K Nprev hG hH t ht).hasDerivWithinAt
  obtain ⟨hDth, hDom⟩ := h47 p hpβ hN47 R K Nprev FoldTh FoldOm hG hH hP hold p.M hM1 t ht x
  have I1 : ∀ s y, thetaLayer Pr p R Nprev s y = thetaUpTo Pr p R Nprev p.M s y := by
    intro s y
    unfold thetaLayer thetaUpTo
    rw [Finset.sum_range_succ']
    have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) s y = 0 := by
      simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
    rw [hz, add_zero]
  have I2 : ∀ s y, omegaPieces Pr p R Nprev s y = omegaUpTo Pr p R Nprev p.M s y := by
    intro s y
    unfold omegaPieces omegaUpTo
    rw [Finset.sum_range_succ']
    have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) s y = 0 := by
      simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
    rw [hz, add_zero]
  have hXs := uLayer_decay_X_aux R t
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  have hpc : ∀ j ∈ Finset.range p.M,
      ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) ∧
      HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) := by
    intro j _
    have hpos : 1 ≤ j + 1 := Nat.succ_pos j
    constructor
    · unfold Pres2.realOm
      refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
      obtain ⟨-, ⟨hs', -⟩, -⟩ := hsm (j + 1) hpos t ht l q
      exact hs'.mul (Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const))
    · refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
        (isClosed_tsupport _) (closure_minimal (fun y hy ↦ by_contra fun h' ↦
          (Function.mem_support.mp hy) ?_) Metric.isClosed_closedBall)
      unfold Pres2.realOm
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hy' : y ∉ tsupport ((piece Pr p R Nprev (j + 1)).om.g l q t) := fun h ↦
        h' (Metric.ball_subset_closedBall (hball ((hsp (j + 1) hpos l q).2.1 h)))
      rw [image_eq_zero_of_notMem_tsupport hy', zero_mul]
  obtain ⟨-, hSc, hbs⟩ := biotSavart_finset_sum (Finset.range p.M)
    (fun j ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) hpc
  have e2 : omegaPieces Pr p R Nprev t =
      fun y ↦ ∑ j ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y :=
    funext fun y ↦ I2 t y
  have hΩc : HasCompactSupport (omegaPieces Pr p R Nprev t) := by rw [e2]; exact hSc
  have I3fun : uLayer Pr p R Nprev t =
      fun y ↦ velUpTo Pr p R Nprev p.M t y + corrCoeff Pr p R Nprev t • corrVel Pr y := by
    change biotSavart (fun y ↦
        omegaPieces Pr p R Nprev t y + corrCoeff Pr p R Nprev t * Pr.χc y) = _
    rw [biotSavart_add _ _ hΩs hΩc (contDiff_const.mul Pr.hχc.smooth)
        Pr.hχc.compact.mul_left, e2, hbs,
      biotSavart_const_mul Pr.hχc.smooth Pr.hχc.compact]
    rfl
  have I3 : ∀ y, uLayer Pr p R Nprev t y = velUpTo Pr p R Nprev p.M t y + corrCoeff Pr p R Nprev t •
      corrVel Pr y :=
    fun y ↦ congrFun I3fun y
  have hΩd : Differentiable ℝ (omegaPieces Pr p R Nprev t) := hΩs.differentiable (by simp)
  have hOmd := differentiable_background_Om B hwf t ht
  have hχd : Differentiable ℝ (fun y ↦ corrCoeff Pr p R Nprev t * Pr.χc y) :=
    (Pr.hχc.smooth.differentiable (by simp)).const_mul _
  constructor
  · have hfun : (fun s ↦ B.Th s x + thetaLayer Pr p R Nprev s x) =
        fun s ↦ B.Th s x + thetaUpTo Pr p R Nprev p.M s x := by
      funext s; rw [I1]
    rw [hfun]
    refine hDth.congr_deriv ?_
    unfold FlayerTh corrResTh
    simp only [I1, I3, advect_add_add_smul]
    ring
  · have hfun : (fun s ↦ B.Om s x + omegaLayer Pr p R Nprev s x) =
        fun s ↦ (B.Om s x + omegaUpTo Pr p R Nprev p.M s x) +
          corrCoeff Pr p R Nprev s * Pr.χc x := by
      funext s; unfold omegaLayer; rw [I2]; ring
    rw [hfun]
    refine (hDom.add (hc.mul_const (Pr.χc x))).congr_deriv ?_
    unfold FlayerOm corrResOm
    have hsplit : advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
          (fun y ↦ B.Om t y + omegaLayer Pr p R Nprev t y) x
        = advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
            (fun y ↦ B.Om t y + omegaPieces Pr p R Nprev t y) x
          + advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
            (fun y ↦ corrCoeff Pr p R Nprev t * Pr.χc y) x := by
      have hω : (fun y ↦ B.Om t y + omegaLayer Pr p R Nprev t y) =
          fun y ↦ (B.Om t y + omegaPieces Pr p R Nprev t y) +
            corrCoeff Pr p R Nprev t * Pr.χc y := by
        funext y; unfold omegaLayer; ring
      rw [hω]
      exact advect_add_apply _ ((hOmd x).add (hΩd x)) (hχd x)
    rw [hsplit]
    simp only [I1, I2, I3, advect_add_add_smul]
    ring

/-- A bound `cnorm j g ≤ r` gives `cn j g ≤ max r 0`. -/
theorem cn_le_max_of_cnorm_le {j : ℕ} {g : R2 → ℝ} {r : ℝ}
    (h : Analysis.cnorm j g ≤ ENNReal.ofReal r) : Analysis.cn j g ≤ max r 0 := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal'] at this

/-- A finite sum of `C^k` compactly supported functions is `C^k`, compactly supported, with `cn k`
at most the sum. -/
theorem cn_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → R2 → ℝ) (k : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ k (f i) ∧ HasCompactSupport (f i)) :
    ContDiff ℝ k (fun x ↦ ∑ i ∈ s, f i x) ∧ HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) ∧
      Analysis.cn k (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, Analysis.cn k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.sum_empty]; exact contDiff_const
    · simp only [Finset.sum_empty]; exact HasCompactSupport.zero
    · simp only [Finset.sum_empty]
      have h := Analysis.cn_smul (j := k) (g := fun _ ↦ (0 : ℝ)) 0
      simp only [mul_zero, abs_zero, zero_mul] at h
      exact h.le
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hc, hs, hb⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    refine ⟨hfa.1.add hc, hfa.2.add hs, ?_⟩
    exact (Analysis.cn_add_le hfa.1 hc (Analysis.cnorm_lt_top hfa.1 hfa.2).ne
        (Analysis.cnorm_lt_top hc hs).ne).trans
      (add_le_add le_rfl hb)

/-- Absorbing a factor `0 < e ≤ 1`: `max (C L ^ C P e) 0 ≤ max C 0 L ^ Ct P` for `Ct ≥ max C 0` and
`L ≥ 1`. -/
theorem max_mul_rpow_mul_le_of_le_one {C Ct L P e : ℝ} (hC : max C 0 ≤ Ct) (hL : 1 ≤ L) (hP : 0 ≤ P)
    (he0 : 0 < e) (he : e ≤ 1) : max (C * L ^ C * P * e) 0 ≤ max C 0 * L ^ Ct * P := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hCt : 0 ≤ Ct := (le_max_right _ _).trans hC
  have hR : 0 ≤ max C 0 * L ^ Ct * P :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL0 _)) hP
  refine max_le ?_ hR
  rcases le_or_gt 0 C with h | h
  · rw [max_eq_left h] at hC ⊢
    calc C * L ^ C * P * e ≤ C * L ^ C * P * 1 := by gcongr
      _ = C * L ^ C * P := mul_one _
      _ ≤ C * L ^ Ct * P := by gcongr
  · have : C * L ^ C * P * e ≤ 0 := by
      have h1 : 0 ≤ L ^ C * P * e := mul_nonneg (mul_nonneg (Real.rpow_nonneg hL0 _) hP) he0.le
      nlinarith
    exact this.trans hR

/-- Proposition 4.9(iii) for the temperature. Above a threshold, for every `k` there is `C` with
`‖thetaLayer‖_(C^k) ≤ C (log N) ^ C θ_park N ^ k` on the stage. -/
theorem cnorm_thetaLayer_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ k : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (thetaLayer Pr p R Nprev t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.thetaPark * p.N ^ (k : ℝ)) := by
  classical
  obtain ⟨N0, h0⟩ := piece_size_th Pr β Cg
  obtain ⟨N1, h1⟩ := piece_smooth Pr β Cg
  choose C hC using h0
  refine ⟨max N0 N1, fun k ↦ ?_⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Ct : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 1 ≤ j then max (C k j h) 0 else 0) with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp
  have hCj : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C k j h) 0 ≤ Ct := by
    intro j h hj
    have := Finset.single_le_sum (f := fun j ↦ if h : 1 ≤ j then max (C k j h) 0 else 0)
      (fun j _ ↦ by split_ifs <;> simp) hj
    simpa [h] using this
  refine ⟨Ct, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have hN0 : N0 ≤ p.N := (le_max_left _ _).trans hpN
  have hN1 : N1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1' : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hsm := h1 p hpβ hN1 R K Nprev hG hH
  have hXs := uLayer_decay_X_aux R t
  set P : ℝ := p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) with hPdef
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
  have hpiece : ∀ j ∈ Finset.range (p.M + 1),
      (ContDiff ℝ k (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t)) ∧
      Analysis.cn k (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
        (if h : 1 ≤ j then max (C k j h) 0 else 0) * Real.log p.N ^ Ct * P := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hpos
    · subst hj0
      have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t = fun _ ↦ 0 := by
        funext x; simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
      rw [hz]
      refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
      have h := Analysis.cn_smul (j := k) (g := fun _ ↦ (0 : ℝ)) 0
      simp only [mul_zero, abs_zero, zero_mul] at h
      rw [dite_eq_right (by omega), zero_mul, zero_mul]
      exact h.le
    · have hsmooth : ContDiff ℝ ∞ (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) := by
        unfold Pres2.realTh
        refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
        obtain ⟨⟨hs, -⟩, -⟩ := hsm j hpos t ht l q
        exact hs.mul (Real.contDiff_sin.comp ((contDiff_const.mul hXs).add contDiff_const))
      have hsupp : HasCompactSupport (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) := by
        obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
          (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by_contra fun h' ↦
            (Function.mem_support.mp hx) ?_) Metric.isClosed_closedBall)
        unfold Pres2.realTh
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hx' : x ∉ tsupport ((piece Pr p R Nprev j).th.g l q t) := fun h ↦
          h' (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).1 h)))
        rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
      have hk : ContDiff ℝ k (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) :=
        hsmooth.of_le (by exact_mod_cast le_top)
      refine ⟨⟨hk, hsupp⟩, ?_⟩
      have hsize := hC k j hpos p hpβ hN0 R K Nprev hG hH hA t ht
      have hcn := cn_le_max_of_cnorm_le hsize
      rw [dite_eq_left (show 1 ≤ j from hpos)]
      refine hcn.trans ?_
      have he0 : 0 < p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := Real.rpow_pos_of_pos hNpos _
      have he : p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
        have : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        have := p.β_pos
        nlinarith
      have hmem : j ∈ Finset.range (Mβ + 1) := by rwa [← hM]
      have := max_mul_rpow_mul_le_of_le_one (hCj j hpos hmem) hlog hP he0 he (C := C k j hpos)
      calc max (C k j hpos * Real.log p.N ^ C k j hpos * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) *
              p.N ^ (-(2 * p.β * ((j : ℝ) - 1)))) 0
          = max (C k j hpos * Real.log p.N ^ C k j hpos * P * p.N ^
            (-(2 * p.β * ((j : ℝ) - 1)))) 0 := by
            rw [hPdef]; ring_nf
        _ ≤ max (C k j hpos) 0 * Real.log p.N ^ Ct * P := this
  obtain ⟨-, -, hsum⟩ := cn_finset_sum_le (Finset.range (p.M + 1))
    (fun j ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) k (fun j hj ↦ (hpiece j hj).1)
  obtain ⟨hcd, hcs, -⟩ := cn_finset_sum_le (Finset.range (p.M + 1))
    (fun j ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) k (fun j hj ↦ (hpiece j hj).1)
  have hbound : Analysis.cn k (thetaLayer Pr p R Nprev t) ≤ Ct * Real.log p.N ^ Ct * P := by
    refine hsum.trans ?_
    calc ∑ j ∈ Finset.range (p.M + 1), Analysis.cn k (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t)
        ≤ ∑ j ∈ Finset.range (p.M + 1), (if h : 1 ≤ j then max (C k j h) 0 else 0) *
          Real.log p.N ^ Ct * P :=
          Finset.sum_le_sum fun j hj ↦ (hpiece j hj).2
      _ = Ct * Real.log p.N ^ Ct * P := by rw [← Finset.sum_mul, ← Finset.sum_mul, hCt, hM]
  have hrhs : 0 ≤ Ct * Real.log p.N ^ Ct * P :=
    mul_nonneg (mul_nonneg hCt0 (Real.rpow_nonneg (zero_le_one.trans hlog) _)) hP
  have hfin : Analysis.cnorm k (thetaLayer Pr p R Nprev t) ≠ ⊤ := (Analysis.cnorm_lt_top hcd hcs).ne
  rw [show C = C from rfl] at hC
  have := (Analysis.cnorm_le_ofReal_iff hfin hrhs).2 hbound
  simpa [hPdef, LayerParams.thetaPark, mul_assoc] using this

/-- Absorbing a factor `0 < e ≤ 1` with `Q ≤ P`: `max (C L ^ C Q e) 0 ≤ max C 0 L ^ Ct P`. -/
theorem max_mul_rpow_mul_le_of_le {C Ct L Q P e : ℝ} (hC : max C 0 ≤ Ct) (hL : 1 ≤ L) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ P) (he0 : 0 < e) (he : e ≤ 1) : max (C * L ^ C * Q * e) 0 ≤ max C 0 * L ^ Ct * P := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hP : 0 ≤ P := hQ0.trans hQ
  have hR : 0 ≤ max C 0 * L ^ Ct * P :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL0 _)) hP
  refine max_le ?_ hR
  rcases le_or_gt 0 C with h | h
  · rw [max_eq_left h] at hC ⊢
    calc C * L ^ C * Q * e ≤ C * L ^ C * Q * 1 := by gcongr
      _ = C * L ^ C * Q := mul_one _
      _ ≤ C * L ^ Ct * P := by gcongr
  · have : C * L ^ C * Q * e ≤ 0 := by
      have h1 : 0 ≤ L ^ C * Q * e := mul_nonneg (mul_nonneg (Real.rpow_nonneg hL0 _) hQ0) he0.le
      nlinarith
    exact this.trans hR

/-- Under the gauge hypotheses, `N ^ (β + k)` is at most
`log N ^ |Cg| * ν * (N ^ (-1 + β) * N ^ k)`, where
`ν = N * √(κ / A)` is the vorticity scale. -/
theorem GaugeHyp.rpow_le_log_nu_mul {κ : ℝ} {p : LayerParams} {B : Background}
    {K : S4Const} {Nprev Cg : ℝ}
    (hG : GaugeHyp κ p B K Nprev Cg) (k : ℕ) :
    p.N ^ (p.β + k) ≤ Real.log p.N ^ |Cg| * B.nu κ p.N * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)) := by
  have hNpos : 0 < p.N := Real.exp_pos _
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hP : 0 ≤ p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
  have hgauge : 0 < p.gauge Cg := by
    unfold LayerParams.gauge; exact Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hκ0, -, hκinv⟩ := hG.kappa
  obtain ⟨hA1, hAle⟩ := hG.Aflat
  have hA0 : 0 < B.Aflat := by linarith
  have hsq : (p.gauge Cg)⁻¹ ≤ Real.sqrt (κ / B.Aflat) := by
    rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ hA0]
    calc (p.gauge Cg)⁻¹ ^ 2 * B.Aflat ≤ (p.gauge Cg)⁻¹ ^ 2 * p.gauge Cg := by gcongr
      _ = (p.gauge Cg)⁻¹ := by field_simp
      _ ≤ κ := hκinv
  have hone : 1 ≤ p.gauge Cg * Real.sqrt (κ / B.Aflat) := by
    calc (1 : ℝ) = p.gauge Cg * (p.gauge Cg)⁻¹ := (mul_inv_cancel₀ hgauge.ne').symm
      _ ≤ p.gauge Cg * Real.sqrt (κ / B.Aflat) := by gcongr
  have hg' : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hsplit : p.N ^ (p.β + k) = p.N * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)) := by
    rw [Real.rpow_add hNpos, ← mul_assoc]
    congr 1
    conv_lhs => rw [show p.β = 1 + (-1 + p.β) by ring]
    rw [Real.rpow_add hNpos, Real.rpow_one]
  calc p.N ^ (p.β + k) = 1 * (p.N * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) := by rw [hsplit, one_mul]
    _ ≤ (p.gauge Cg * Real.sqrt (κ / B.Aflat)) * (p.N * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hone (by positivity)
    _ = p.gauge Cg * (B.nu κ p.N * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) := by
      unfold Background.nu; ring
    _ ≤ Real.log p.N ^ |Cg| * (B.nu κ p.N * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hg' (mul_nonneg hnu hP)
    _ = _ := by ring

/-- The `C^k` norm of a vorticity layer `F + c * χ`, made of pieces `F` with `C^k` norm at most
`Ct * L ^ Ct * (L ^ |Cg| * ν * P)` and a corrector `c * χ` with a smooth compactly supported bump
`χ` and `|c| ≤ ν * G`, `G ≤ a * θ`, `θ ≤ P`: it is at most `C * L ^ C * (ν * P)` with
`C = Ct + |Cg| + a * ‖χ‖_{C^k} + 1`. -/
theorem cnorm_pieces_add_corr_le {F χ : R2 → ℝ} {k : ℕ} {c G θ Ct Cg a L ν P : ℝ}
    (hF : ContDiff ℝ k F)
    (hFc : HasCompactSupport F) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hL : 1 ≤ L)
    (hCt0 : 0 ≤ Ct)
    (ha : 0 ≤ a) (hν : 0 ≤ ν) (hP : 0 ≤ P)
    (hFcn : Analysis.cn k F ≤ Ct * L ^ Ct * (L ^ |Cg| * ν * P))
    (hc : |c| ≤ ν * G) (hGθ : G ≤ a * θ) (hθP : θ ≤ P) :
    Analysis.cnorm k (fun x ↦ F x + c * χ x) ≤
      ENNReal.ofReal ((Ct + |Cg| + a * Analysis.cn k χ + 1) *
      L ^ (Ct + |Cg| + a * Analysis.cn k χ + 1) * (ν * P)) := by
  set cχ : ℝ := Analysis.cn k χ
  have hcχ0 : 0 ≤ cχ := Analysis.cn_nonneg _ _
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hχk : ContDiff ℝ k χ := hχ.of_le (by exact_mod_cast le_top)
  have hck : ContDiff ℝ k (fun x ↦ c * χ x) := contDiff_const.mul hχk
  have hcs2 : HasCompactSupport (fun x ↦ c * χ x) := hχc.mul_left
  have hcorr_cn : Analysis.cn k (fun x ↦ c * χ x) ≤ a * cχ * (ν * P) := by
    rw [Analysis.cn_smul]
    calc |c| * cχ ≤ ν * G * cχ := mul_le_mul_of_nonneg_right hc hcχ0
      _ ≤ ν * (a * θ) * cχ := by gcongr
      _ ≤ ν * (a * P) * cχ := by gcongr
      _ = a * cχ * (ν * P) := by ring
  have hνP : 0 ≤ ν * P := mul_nonneg hν hP
  have hL1 : L ^ Ct * L ^ |Cg| ≤ L ^ (Ct + |Cg| + a * cχ + 1) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL (by nlinarith [mul_nonneg ha hcχ0])
  have hL2 : 1 ≤ L ^ (Ct + |Cg| + a * cχ + 1) := Real.one_le_rpow hL (by positivity)
  have htot : Analysis.cn k (fun x ↦ F x + c * χ x) ≤
      (Ct + |Cg| + a * cχ + 1) * L ^ (Ct + |Cg| + a * cχ + 1) * (ν * P) := by
    calc Analysis.cn k (fun x ↦ F x + c * χ x)
        ≤ Analysis.cn k F + Analysis.cn k (fun x ↦ c * χ x) :=
          Analysis.cn_add_le hF hck (Analysis.cnorm_lt_top hF hFc).ne
            (Analysis.cnorm_lt_top hck hcs2).ne
      _ ≤ Ct * L ^ Ct * (L ^ |Cg| * ν * P) + a * cχ * (ν * P) := add_le_add hFcn hcorr_cn
      _ = Ct * (L ^ Ct * L ^ |Cg|) * (ν * P) + a * cχ * 1 * (ν * P) := by ring
      _ ≤ Ct * L ^ (Ct + |Cg| + a * cχ + 1) * (ν * P) +
          a * cχ * L ^ (Ct + |Cg| + a * cχ + 1) * (ν * P) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 hCt0) hνP)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) hνP)
      _ = (Ct + a * cχ) * L ^ (Ct + |Cg| + a * cχ + 1) * (ν * P) := by ring
      _ ≤ (Ct + |Cg| + a * cχ + 1) * L ^ (Ct + |Cg| + a * cχ + 1) * (ν * P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cg])
            (Real.rpow_nonneg hL0 _)) hνP
  exact (Analysis.cnorm_le_ofReal_iff (Analysis.cnorm_lt_top (hF.add hck) (hFc.add hcs2)).ne
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hL0 _)) hνP)).2 htot

/-- Proposition 4.9(iii) for the vorticity. Above a threshold, for every `k` there is `C` with
`‖omegaLayer‖_(C^k) ≤ C (log N) ^ C ν θ_park N ^ k` on the stage. -/
theorem cnorm_omegaLayer_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ k : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (omegaLayer Pr p R Nprev t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * B.nu κ p.N * p.thetaPark * p.N ^ (k : ℝ)) := by
  classical
  obtain ⟨N0, h0⟩ := piece_size_om Pr β Cg
  obtain ⟨N1, h1⟩ := piece_smooth Pr β Cg
  obtain ⟨N2, h2⟩ := corrector_small Pr β Cg 0
  choose C hC using h0
  refine ⟨max (max N0 N1) N2, fun k ↦ ?_⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Ct : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 1 ≤ j then max (C k j h) 0 else 0) with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp
  have hCj : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C k j h) 0 ≤ Ct := by
    intro j h hj
    have := Finset.single_le_sum (f := fun j ↦ if h : 1 ≤ j then max (C k j h) 0 else 0)
      (fun j _ ↦ by split_ifs <;> simp) hj
    simpa [h] using this
  set cχ : ℝ := Analysis.cn k Pr.χc
  refine ⟨Ct + |Cg| + 2 * cχ + 1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have hN0 : N0 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN1 : N1 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hN2 : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1' : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hsm := h1 p hpβ hN1 R K Nprev hG hH
  have hXs := uLayer_decay_X_aux R t
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  set P : ℝ := p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) with hPdef
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
  set P' : ℝ := Real.log p.N ^ |Cg| * B.nu κ p.N * P
  have hkey : p.N ^ (p.β + k) ≤ P' := hG.rpow_le_log_nu_mul k
  have hpiece : ∀ j ∈ Finset.range (p.M + 1),
      (ContDiff ℝ k (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t)) ∧
      Analysis.cn k (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
        (if h : 1 ≤ j then max (C k j h) 0 else 0) * Real.log p.N ^ Ct * P' := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hpos
    · subst hj0
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t = fun _ ↦ 0 := by
        funext x; simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz]
      refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
      have h := Analysis.cn_smul (j := k) (g := fun _ ↦ (0 : ℝ)) 0
      simp only [mul_zero, abs_zero, zero_mul] at h
      rw [dite_eq_right (by omega), zero_mul, zero_mul]
      exact h.le
    · have hsmooth : ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) := by
        unfold Pres2.realOm
        refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
        obtain ⟨-, ⟨hs, -⟩, -⟩ := hsm j hpos t ht l q
        exact hs.mul (Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const))
      have hsupp : HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) := by
        obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
          (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by_contra fun h' ↦
            (Function.mem_support.mp hx) ?_) Metric.isClosed_closedBall)
        unfold Pres2.realOm
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hx' : x ∉ tsupport ((piece Pr p R Nprev j).om.g l q t) := fun h ↦
          h' (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).2.1 h)))
        rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
      have hk : ContDiff ℝ k (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) :=
        hsmooth.of_le (by exact_mod_cast le_top)
      refine ⟨⟨hk, hsupp⟩, ?_⟩
      have hsize := hC k j hpos p hpβ hN0 R K Nprev hG hH hA t ht
      have hcn := cn_le_max_of_cnorm_le hsize
      rw [dite_eq_left (show 1 ≤ j from hpos)]
      refine hcn.trans ?_
      have he0 : 0 < p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := Real.rpow_pos_of_pos hNpos _
      have he : p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
        have : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        have := p.β_pos
        nlinarith
      have hmem : j ∈ Finset.range (Mβ + 1) := by rwa [← hM]
      exact max_mul_rpow_mul_le_of_le (hCj j hpos hmem) hlog
          (Real.rpow_nonneg hNpos.le _) hkey he0 he
  obtain ⟨hcd, hcs, hsum⟩ := cn_finset_sum_le (Finset.range (p.M + 1))
    (fun j ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) k (fun j hj ↦ (hpiece j hj).1)
  have hpieces_cn : Analysis.cn k (omegaPieces Pr p R Nprev t) ≤ Ct * Real.log p.N ^ Ct * P' := by
    refine hsum.trans ?_
    calc ∑ j ∈ Finset.range (p.M + 1), Analysis.cn k (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t)
        ≤ ∑ j ∈ Finset.range (p.M + 1),
            (if h : 1 ≤ j then max (C k j h) 0 else 0) * Real.log p.N ^ Ct * P' :=
          Finset.sum_le_sum fun j hj ↦ (hpiece j hj).2
      _ = Ct * Real.log p.N ^ Ct * P' := by rw [← Finset.sum_mul, ← Finset.sum_mul, hCt, hM]
  have hcorr := (h2 p hpβ hN2 R K Nprev hG hH hA t ht).1
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hcorr
  have hpark : p.thetaPark ≤ P := by
    rw [hPdef]; unfold LayerParams.thetaPark
    exact le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _)
        (Real.one_le_rpow hN1' (Nat.cast_nonneg k))
  have := cnorm_pieces_add_corr_le (F := omegaPieces Pr p R Nprev t)
      (c := corrCoeff Pr p R Nprev t) hcd hcs
    Pr.hχc.smooth Pr.hχc.compact hlog hCt0 zero_le_two hnu hP hpieces_cn hcorr (hA t ht).2 hpark
  rw [show Analysis.cn k Pr.χc = cχ from rfl] at this
  change Analysis.cnorm k (fun x ↦
      omegaPieces Pr p R Nprev t x + corrCoeff Pr p R Nprev t * Pr.χc x) ≤ _
  simpa [hPdef, LayerParams.thetaPark, mul_assoc] using this

/-- `max (C L ^ C Q e) 0 ≤ max C 0 L ^ Ct Q e` for `Ct ≥ max C 0`, `L ≥ 1`, `Q, e ≥ 0`. -/
theorem max_mul_rpow_mul_mul_le {C Ct L Q e : ℝ} (hC : max C 0 ≤ Ct) (hL : 1 ≤ L)
    (hQ : 0 ≤ Q) (he : 0 ≤ e) :
    max (C * L ^ C * Q * e) 0 ≤ max C 0 * L ^ Ct * Q * e := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hR : 0 ≤ max C 0 * L ^ Ct * Q * e :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL0 _)) hQ) he
  refine max_le ?_ hR
  rcases le_or_gt 0 C with h | h
  · rw [max_eq_left h] at hC ⊢
    gcongr
  · have : C * L ^ C * Q * e ≤ 0 := by
      have h1 : 0 ≤ L ^ C * Q * e := mul_nonneg (mul_nonneg (Real.rpow_nonneg hL0 _) hQ) he
      nlinarith
    exact this.trans hR

/-- If all partial derivatives of the components of `v` at `x` are at most `b`, then
`‖Dv(x)‖ ≤ 4b`. -/
theorem norm_fderiv_le_four_mul {v : R2 → R2} {x : R2} (hv : DifferentiableAt ℝ v x)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i k : Fin 2, |pd k (fun y ↦ v y i) x| ≤ b) : ‖fderiv ℝ v x‖ ≤ 4 * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = (w 0) • e 0 + (w 1) • e 1 := eq_smul_e_add_smul_e w
  have hcol : ∀ k : Fin 2, ‖fderiv ℝ v x (e k)‖ ≤ 2 * b := by
    intro k
    have hdec := eq_smul_e_add_smul_e (fderiv ℝ v x (e k))
    rw [hdec]
    refine (norm_smul_e_add_smul_e_le _ _).trans ?_
    rw [fderiv_e_apply_eq_pd hv k 0, fderiv_e_apply_eq_pd hv k 1]
    linarith [h 0 k, h 1 k]
  have h0 : |w 0| ≤ ‖w‖ := abs_apply_le_norm w 0
  have h1 : |w 1| ≤ ‖w‖ := abs_apply_le_norm w 1
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  calc ‖w 0 • fderiv ℝ v x (e 0) + w 1 • fderiv ℝ v x (e 1)‖
      ≤ |w 0| * ‖fderiv ℝ v x (e 0)‖ + |w 1| * ‖fderiv ℝ v x (e 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖w‖ * (2 * b) + ‖w‖ * (2 * b) :=
        add_le_add (mul_le_mul h0 (hcol 0) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul h1 (hcol 1) (norm_nonneg _) (norm_nonneg _))
    _ = 4 * b * ‖w‖ := by ring

/-- A bound `cnormV 0 v ≤ b` bounds the components of `v`, and `cnormV 1 v ≤ b` bounds their first
partial derivatives. -/
theorem abs_le_of_cnormV_le {v : R2 → R2} {b : ℝ} (hb : 0 ≤ b) :
    (cnormV 0 v ≤ ENNReal.ofReal b → ∀ x (i : Fin 2), |v x i| ≤ b) ∧
    (cnormV 1 v ≤ ENNReal.ofReal b → ∀ x (i k : Fin 2), |pd k (fun y ↦ v y i) x| ≤ b) := by
  constructor
  · intro h x i
    have hi : Analysis.cnorm 0 (fun y ↦ v y i) ≤ ENNReal.ofReal b := by
      fin_cases i
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h
    have hfin : Analysis.cnorm 0 (fun y ↦ v y i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
    have h1 := Analysis.abs_iterPartial_le_cn hfin [] (by simp) x
    have h2 : Analysis.cn 0 (fun y ↦ v y i) ≤ b := (Analysis.cnorm_le_ofReal_iff hfin hb).1 hi
    exact h1.trans h2
  · intro h x i k
    have hi : Analysis.cnorm 1 (fun y ↦ v y i) ≤ ENNReal.ofReal b := by
      fin_cases i
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h
    have hfin : Analysis.cnorm 1 (fun y ↦ v y i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
    have h1 := Analysis.abs_iterPartial_le_cn hfin [k] (by simp) x
    have h2 : Analysis.cn 1 (fun y ↦ v y i) ≤ b := (Analysis.cnorm_le_ofReal_iff hfin hb).1 hi
    exact h1.trans h2

/-- A bound `velCnorm 1 v ≤ b` bounds every first partial derivative of the components of `v` by
`b`. -/
private theorem abs_pd_le_of_velCnorm_le {v : R2 → R2} {b : ℝ} (hb : 0 ≤ b)
    (h : velCnorm 1 v ≤ ENNReal.ofReal b) :
    ∀ x (i k : Fin 2), |pd k (fun y ↦ v y i) x| ≤ b := by
  have h' : cnormV 1 v ≤ ENNReal.ofReal b := by
    unfold cnormV; unfold velCnorm at h
    exact max_le (le_trans le_self_add h) (le_trans le_add_self h)
  exact (abs_le_of_cnormV_le hb).2 h'

/-- Product rule bound `‖D(s w)(x)‖ ≤ |s x| ‖Dw(x)‖ + ‖Ds(x)‖ ‖w x‖`. -/
private theorem norm_fderiv_smul_le_of_differentiableAt {s : R2 → ℝ} {w : R2 → R2} {x : R2}
    (hs : DifferentiableAt ℝ s x)
    (hw : DifferentiableAt ℝ w x) :
    ‖fderiv ℝ (fun y ↦ s y • w y) x‖ ≤ |s x| * ‖fderiv ℝ w x‖ + ‖fderiv ℝ s x‖ * ‖w x‖ := by
  rw [(hs.hasFDerivAt.fun_smul hw.hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
  · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le

/-- The derivative of a function is the inner product with its gradient vector `gradV`. -/
theorem fderiv_eq_innerSL_gradV {X : R2 → ℝ} {x : R2} :
    fderiv ℝ X x = innerSL ℝ (gradV X x) := by
  ext v
  have hv : v = (v 0) • e 0 + (v 1) • e 1 := eq_smul_e_add_smul_e v
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [innerSL_apply_apply, gradV, pd]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h0 : inner ℝ (e 0 : R2) v = v 0 := by simp [e, EuclideanSpace.inner_single_left]
  have h1 : inner ℝ (e 1 : R2) v = v 1 := by simp [e, EuclideanSpace.inner_single_left]
  rw [h0, h1, smul_eq_mul, smul_eq_mul]
  ring

/-- For a phase with `X(0) = 0`, the frozen plane wave velocity of harmonic 1 has derivative
`g(0) shear(N ∇X(0))` at the origin. -/
private theorem fderiv_uFr_one_zero {X g : R2 → ℝ} {N : ℝ} (hX : Differentiable ℝ X)
    (hg : DifferentiableAt ℝ g 0)
    (hX0 : X 0 = 0) :
    DifferentiableAt ℝ (uFr (N • gradV X 0) 1 (phaseΦ N 1 X 0) g) 0 ∧
    fderiv ℝ (uFr (N • gradV X 0) 1 (phaseΦ N 1 X 0) g) 0 = g 0 • shearCLM (N • gradV X 0) := by
  set c : ℝ := ‖((1 : ℕ) : ℝ) • (N • gradV X 0)‖ ^ 2 with hc
  have hΦd : HasFDerivAt (fun x ↦ phaseΦ N 1 X 0 x) (N • fderiv ℝ X 0) 0 := by
    have : HasFDerivAt (fun x ↦ N * (((1 : ℕ) : ℝ) * X x) + 0)
        (N • ((((1 : ℕ) : ℝ)) • fderiv ℝ X 0)) 0 :=
      (((hX 0).hasFDerivAt.const_mul _).const_mul N).add_const 0
    simpa [phaseΦ, phiL] using this
  have hΦ0 : phaseΦ N 1 X 0 0 = 0 := by simp [phaseΦ, phiL, hX0]
  have hs0 := hg.hasFDerivAt.fun_mul hΦd.sin
  have hs1 := hs0.mul_const c⁻¹
  have hfun : uFr (N • gradV X 0) 1 (phaseΦ N 1 X 0) g =
      fun x ↦ (g x * Real.sin (phaseΦ N 1 X 0 x) * c⁻¹) •
        perp (((1 : ℕ) : ℝ) • (N • gradV X 0)) := by
    rfl
  have huFr := hs1.smul_const (perp (((1 : ℕ) : ℝ) • (N • gradV X 0)))
  rw [hfun]
  refine ⟨huFr.differentiableAt, ?_⟩
  rw [huFr.fderiv, fderiv_eq_innerSL_gradV, hΦ0, Real.sin_zero, Real.cos_zero]
  have hc' : c = ‖N • gradV X 0‖ ^ 2 := by rw [hc]; simp
  clear_value c
  subst hc'
  ext v i
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, shearCLM,
      Nat.cast_one, real_inner_smul_left, smul_smul, zero_smul, add_zero,
    smul_eq_mul, PiLp.smul_apply, one_mul]
  ring

/-- Above a threshold, every vorticity coefficient of harmonic `l ≥ 1` of a piece `1 ≤ j ≤ M`
satisfies `EnvHyp` with size `ν l Cu (log N) ^ Cu envScale_j`, scale `N ^ (2β)` and radius
`γ* ℓ`. -/
theorem piece_om_envHyp (Pr : Profiles) (β Cg : ℝ) (imax : ℕ) :
    ∃ Nthr Cu : ℝ, 0 ≤ Cu ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 1 ≤ j → j ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        EnvHyp ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
          (B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R j t)) (p.N ^ (2 * p.β))
            (p.N * l) imax := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨Nenv, henv⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  choose C hC using henv
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cu : ℝ := ∑ j ∈ Finset.range (Mβ + 1), ∑ m ∈ Finset.range (imax + 1),
    (if h : 1 ≤ j then max (C m j h) 0 else 0) with hCu
  have hterm0 : ∀ j m, 0 ≤ (if h : 1 ≤ j then max (C m j h) 0 else 0) := fun j m ↦ by
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hterm0 j m
  have hCjm : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → ∀ m ∈ Finset.range (imax + 1),
      max (C m j h) 0 ≤ Cu := by
    intro j h hj m hm
    have h1 := Finset.single_le_sum (f := fun m' ↦ if h : 1 ≤ j then max (C m' j h) 0 else 0)
      (fun m' _ ↦ hterm0 j m') hm
    have h2 := Finset.single_le_sum
      (f := fun j' ↦ ∑ m' ∈ Finset.range (imax + 1), (if h : 1 ≤ j' then max (C m' j' h) 0 else 0))
      (fun j' _ ↦ Finset.sum_nonneg fun m' _ ↦ hterm0 j' m') hj
    simp only [h, ↓reduceDIte] at h1 h2
    exact h1.trans h2
  clear_value Cu
  refine ⟨max Nenv N0, Cu, hCu0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht j hj hjM l hl q
  have hNenv : Nenv ≤ p.N := (le_max_left _ _).trans hpN
  have hN0 : N0 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  obtain ⟨-, ⟨hs, -⟩, -⟩ := h0 p hpβ hN0 R K Nprev hG hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hes0 : 0 ≤ envScale p R j t :=
    mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le)
      (Real.rpow_nonneg hNpos.le _)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  exact {
    smooth := hs
    supp := ((hsp j hj l q).2.1).trans hball
    G0_nonneg :=
      mul_nonneg (mul_nonneg hnu hl0) (mul_nonneg (mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)) hes0)
    one_le_lam := Real.one_le_rpow hN1 (by linarith only [p.β_pos])
    lam_le := by
      have h1 : p.N ^ (2 * p.β) ≤ p.N := by
        conv_rhs => rw [← Real.rpow_one p.N]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
      exact h1.trans (le_mul_of_one_le_right hNpos.le (by exact_mod_cast hl))
    lam_ell := by
      unfold LayerParams.ell
      rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
        p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
      simp only [add_neg_cancel, Real.rpow_zero, mul_one]
      exact hγ1
    bound := fun i hi ↦ by
      have hmem : j ∈ Finset.range (Mβ + 1) := Finset.mem_range.2 (by omega)
      have him : i ∈ Finset.range (imax + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
      have hE := (hC i j hj p hpβ hNenv R K Nprev hG hH hA t ht l q).2
      refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
      have hlam : lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
        unfold lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      rw [hlam]
      have hkey : C i j hj * Real.log p.N ^ C i j hj ≤ Cu * Real.log p.N ^ Cu :=
        mul_rpow_le_mul_rpow_of_le (hCjm j hj hmem i him) hlog
      calc B.nu κ p.N * l * (C i j hj * Real.log p.N ^ C i j hj * envScale p R j t *
          (p.N ^ (2 * p.β)) ^ i)
          ≤ B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R j t * (p.N ^ (2 * p.β)) ^ i) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hes0)
              (pow_nonneg (Real.rpow_nonneg hNpos.le _) _)) (mul_nonneg hnu hl0)
        _ = B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R j t) *
            (p.N ^ (2 * p.β)) ^ i := by ring }

/-- A packet with a smooth envelope supported in a ball is smooth and compactly supported. -/
theorem contDiff_packet {X : R2 → ℝ} (hX : ContDiff ℝ ∞ X) {g : R2 → ℝ}
    (hg : ContDiff ℝ ∞ g) {ℓ' : ℝ}
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (N : ℝ) (l : ℕ) (ϑ : ℝ) :
    ContDiff ℝ ∞ (packet N l X ϑ g) ∧ HasCompactSupport (packet N l X ϑ g) := by
  have hgc : HasCompactSupport g := IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ')
    (isClosed_tsupport g) (hsupp.trans Metric.ball_subset_closedBall)
  constructor
  · unfold packet phaseΦ phiL
    exact hg.mul (Real.contDiff_cos.comp
        ((contDiff_const.mul (contDiff_const.mul hX)).add contDiff_const))
  · exact hgc.mul_right

/-- The velocity gradient at the origin of the Biot–Savart velocity of a packet is at most
`C (γ + CX) ^ e G0 (1 + 2 N l (λ/(N l))²)`. -/
theorem exists_norm_fderiv_biotSavart_packet_le : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) (1 + 2 * 1 + 2) → ∀ ϑ : ℝ,
      ‖fderiv ℝ (biotSavart (packet N l X ϑ g)) 0‖ ≤
        C * (γ + CX) ^ e * G0 * ((N * l) ^ 1 / (N * l) +
          (2 * N * l) ^ 1 * (lam / (N * l)) ^ (1 + 1)) := by
  have hP := Lit.potential_theory_R2
  obtain ⟨Cv, hCv, ev, hv⟩ := exists_velCnorm_biotSavart_packet_le 1 1
  refine ⟨4 * Cv, by positivity, ev, ?_⟩
  intro X M γ CX ℓ' h N hN l hl g G0 lam hE ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hG0 := hE.G0_nonneg
  have hb := hv X M γ CX ℓ' h N hN l hl g G0 lam hE ϑ
  have hlam0 : 0 ≤ lam := zero_le_one.trans hE.one_le_lam
  have hb0 : 0 ≤ Cv * (γ + CX) ^ ev * G0 *
      ((N * l) ^ 1 / (N * l) + (2 * N * l) ^ 1 * (lam / (N * l)) ^ (1 + 1)) := by positivity
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHyp X M γ CX ℓ' h
  obtain ⟨hpk, hpkc⟩ := contDiff_packet hXs hE.smooth hE.supp N l ϑ
  have hBd : Differentiable ℝ (biotSavart (packet N l X ϑ g)) :=
    (biotSavart_contDiff hP _ hpk hpkc).differentiable (by simp)
  refine (norm_fderiv_le_four_mul (hBd 0) hb0 (fun i k ↦
      abs_pd_le_of_velCnorm_le hb0 hb 0 i k)).trans ?_
  exact le_of_eq (by ring)

/-- For a harmonic 1 packet with `X(0) = 0`, the velocity gradient at the origin minus
`g(0) shear(N ∇X(0))` is at most `C (γ + CX) ^ e G0 (λ²/N + (ℓ'² + λ/N)(λ + N |∇X(0)|)/N)`. The main
piece has the shear of a plane wave. -/
theorem exists_norm_fderiv_biotSavart_packet_sub_shear_le : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' → X 0 = 0 →
    ∀ (N : ℝ), 1 ≤ N → ∀ (g : R2 → ℝ) (G0 lam : ℝ), EnvHyp g ℓ' G0 lam (N * (1 : ℕ)) 5 →
      ‖fderiv ℝ (biotSavart (packet N 1 X 0 g)) 0 - g 0 • shearCLM (N • gradV X 0)‖ ≤
        C * (γ + CX) ^ e * G0 * (lam ^ 2 / N + (ℓ' ^ 2 + lam / N) *
          (lam + N * ‖gradV X 0‖) / N) := by
  have hP := Lit.potential_theory_R2
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormV_biotSavart_packet_sub_uK_le 5
  obtain ⟨Cf, hCf, ef, hf⟩ := exists_cnormV_wS_vC_le 5
  refine ⟨16 * Cz + 16 * Cf, by positivity, ez + ef, ?_⟩
  intro X M γ CX ℓ' h hX0 N hN g G0 lam hE
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hℓ := h.ℓ'_pos
  have hN0 : 0 < N := by linarith
  have hg := hE.smooth
  have hsupp := hE.supp
  have hl : 1 ≤ (1 : ℕ) := le_rfl
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hsize := hz X M γ CX ℓ' h N hN 1 hl g G0 lam hE 1 1 0 (by norm_num)
  have hw0 := hf X M γ CX ℓ' h N hN 1 hl g G0 lam hE 0 1 (by norm_num)
  have hw1 := hf X M γ CX ℓ' h N hN 1 hl g G0 lam hE 1 1 (by norm_num)
  have e1 : Cz * (γ + CX) ^ ez *
      (G0 * (2 * N * ((1 : ℕ) : ℝ)) ^ 1 * (lam / (N * ((1 : ℕ) : ℝ))) ^ (1 + 1))
      = 2 * Cz * (γ + CX) ^ ez * G0 * (lam ^ 2 / N) := by grind
  have e2 : Cf * (γ + CX) ^ ef *
      (G0 / (N * ((1 : ℕ) : ℝ)) * (ℓ' ^ 2 + lam / (N * ((1 : ℕ) : ℝ))) * lam ^ 1)
      = Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) * lam / N) := by ring
  have e3 : Cf * (γ + CX) ^ ef *
      (G0 / (N * ((1 : ℕ) : ℝ)) * (ℓ' ^ 2 + lam / (N * ((1 : ℕ) : ℝ))) * lam ^ 0)
      = Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) / N) := by ring
  set bz : ℝ := 2 * Cz * (γ + CX) ^ ez * G0 * (lam ^ 2 / N) with hbz
  set b1 : ℝ := Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) * lam / N) with hb1
  set b0 : ℝ := Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) / N) with hb0
  have hbz0 : 0 ≤ bz := by positivity
  have hb10 : 0 ≤ b1 := by positivity
  have hb00 : 0 ≤ b0 := by positivity
  rw [e1] at hsize
  rw [e2] at hw1
  rw [e3] at hw0
  have hΦs : ContDiff ℝ ∞ (fun x ↦ phaseΦ N 1 X 0 x) := by
    unfold phaseΦ phiL; exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hΦd : HasFDerivAt (fun x ↦ phaseΦ N 1 X 0 x) (N • fderiv ℝ X 0) 0 := by
    have : HasFDerivAt (fun x ↦ N * (((1 : ℕ) : ℝ) * X x) + 0)
        (N • ((((1 : ℕ) : ℝ)) • fderiv ℝ X 0)) 0 :=
      (((hXd 0).hasFDerivAt.const_mul _).const_mul N).add_const 0
    simpa [phaseΦ, phiL] using this
  have hsinΦ : Differentiable ℝ (fun x ↦ Real.sin (phaseΦ N 1 X 0 x)) :=
    (hΦs.differentiable (by simp)).sin
  have hcosΦ : Differentiable ℝ (fun x ↦ Real.cos (phaseΦ N 1 X 0 x)) :=
    (hΦs.differentiable (by simp)).cos
  obtain ⟨hvS, hvC, -, -⟩ := contDiff_vS_vC X M γ CX ℓ' h N hN 1 hl g hg hsupp 1
  have hwSd : Differentiable ℝ (wS N 1 X g 1) := by
    have h1 : Differentiable ℝ (vS N 1 X g 1) := hvS.differentiable (by simp)
    set cc : ℝ := ‖(((1 : ℕ) : ℝ)) • (N • gradV X 0)‖ ^ 2
    have h2a : Differentiable ℝ (fun x ↦ g x / cc) := by fun_prop
    have h2 : Differentiable ℝ (fun x ↦ (g x / cc) • perp ((((1 : ℕ) : ℝ)) • (N • gradV X 0))) :=
      h2a.smul_const _
    exact h1.sub h2
  have hvCd : Differentiable ℝ (vC N 1 X g 1) := hvC.differentiable (by simp)
  set Wf : R2 → R2 := fun x ↦ Real.sin (phaseΦ N 1 X 0 x) • wS N 1 X g 1 x +
    Real.cos (phaseΦ N 1 X 0 x) • vC N 1 X g 1 x with hWf
  have hS_d : Differentiable ℝ (fun x ↦ Real.sin (phaseΦ N 1 X 0 x) • wS N 1 X g 1 x) :=
    hsinΦ.smul hwSd
  have hC_d : Differentiable ℝ (fun x ↦ Real.cos (phaseΦ N 1 X 0 x) • vC N 1 X g 1 x) :=
    hcosΦ.smul hvCd
  have hWd : Differentiable ℝ Wf := hS_d.add hC_d
  obtain ⟨hFrd, hFr⟩ := fderiv_uFr_one_zero (N := N) hXd (hgd 0) hX0
  have hfroz := uK_sub_uFr_eq X M γ CX ℓ' h N hN 1 hl g hg hsupp 1 0
  have hU : (fun x ↦ uK N (phiL 1 X) 0 g 1 x) =
      fun x ↦ uFr (N • gradV X 0) 1 (phaseΦ N 1 X 0) g x + Wf x := by
    funext x; exact sub_eq_iff_eq_add'.mp (hfroz x)
  obtain ⟨hpk, hpkc⟩ := contDiff_packet hXs hg hsupp N 1 0
  have hBd : Differentiable ℝ (biotSavart (packet N 1 X 0 g)) :=
    (biotSavart_contDiff hP _ hpk hpkc).differentiable (by simp)
  set Df : R2 → R2 := fun x ↦ biotSavart (packet N 1 X 0 g) x - uK N (phiL 1 X) 0 g 1 x with hDf
  have hUd0 : DifferentiableAt ℝ (fun x ↦ uK N (phiL 1 X) 0 g 1 x) 0 := by
    rw [hU]; exact hFrd.add (hWd 0)
  have hDd0 : DifferentiableAt ℝ Df 0 := (hBd 0).sub hUd0
  have hdecomp : fderiv ℝ (biotSavart (packet N 1 X 0 g)) 0 =
      fderiv ℝ Df 0 + (g 0 • shearCLM (N • gradV X 0) + fderiv ℝ Wf 0) := by
    have hB : biotSavart (packet N 1 X 0 g) = Df + fun x ↦ uK N (phiL 1 X) 0 g 1 x := by
      funext x; simp [hDf]
    rw [hB, fderiv_add hDd0 hUd0, hU]
    rw [show (fun x ↦ uFr (N • gradV X 0) 1 (phaseΦ N 1 X 0) g x + Wf x) =
      uFr (N • gradV X 0) 1 (phaseΦ N 1 X 0) g + Wf from rfl, fderiv_add hFrd (hWd 0), hFr]
  rw [hdecomp, show fderiv ℝ Df 0 + (g 0 • shearCLM (N • gradV X 0) + fderiv ℝ Wf 0) -
    g 0 • shearCLM (N • gradV X 0) = fderiv ℝ Df 0 + fderiv ℝ Wf 0 by abel]
  refine (norm_add_le _ _).trans ?_
  have hD : ‖fderiv ℝ Df 0‖ ≤ 4 * bz :=
    norm_fderiv_le_four_mul hDd0 hbz0 (fun i k ↦ (abs_le_of_cnormV_le hbz0).2 hsize 0 i k)
  have hgradΦ : ‖fderiv ℝ (fun x ↦ Real.sin (phaseΦ N 1 X 0 x)) 0‖ ≤ N * ‖gradV X 0‖ ∧
      ‖fderiv ℝ (fun x ↦ Real.cos (phaseΦ N 1 X 0 x)) 0‖ ≤ N * ‖gradV X 0‖ := by
    have hn : ‖N • fderiv ℝ X 0‖ = N * ‖gradV X 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN0,
          fderiv_eq_innerSL_gradV, innerSL_apply_norm]
    constructor
    · rw [hΦd.sin.fderiv, norm_smul, ← hn]
      exact mul_le_of_le_one_left (norm_nonneg _)
          (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    · rw [hΦd.cos.fderiv, norm_smul, ← hn]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [norm_neg, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hval : ∀ x, ‖wS N 1 X g 1 x‖ ≤ 2 * b0 ∧ ‖vC N 1 X g 1 x‖ ≤ 2 * b0 := by
    intro x
    have hS := (abs_le_of_cnormV_le hb00).1 hw0.1 x
    have hC := (abs_le_of_cnormV_le hb00).1 hw0.2 x
    constructor
    · rw [eq_smul_e_add_smul_e (wS N 1 X g 1 x)]
      refine (norm_smul_e_add_smul_e_le _ _).trans ?_
      linarith [hS 0, hS 1]
    · rw [eq_smul_e_add_smul_e (vC N 1 X g 1 x)]
      refine (norm_smul_e_add_smul_e_le _ _).trans ?_
      linarith [hC 0, hC 1]
  have hgrw : ‖fderiv ℝ (wS N 1 X g 1) 0‖ ≤ 4 * b1 ∧ ‖fderiv ℝ (vC N 1 X g 1) 0‖ ≤ 4 * b1 :=
    ⟨norm_fderiv_le_four_mul (hwSd 0) hb10 (fun i k ↦
      (abs_le_of_cnormV_le hb10).2 hw1.1 0 i k),
     norm_fderiv_le_four_mul (hvCd 0) hb10 (fun i k ↦
       (abs_le_of_cnormV_le hb10).2 hw1.2 0 i k)⟩
  have hW : ‖fderiv ℝ Wf 0‖ ≤ 8 * b1 + 4 * (N * ‖gradV X 0‖) * b0 := by
    have hsplit : fderiv ℝ Wf 0 =
        fderiv ℝ (fun x ↦ Real.sin (phaseΦ N 1 X 0 x) • wS N 1 X g 1 x) 0 +
        fderiv ℝ (fun x ↦ Real.cos (phaseΦ N 1 X 0 x) • vC N 1 X g 1 x) 0 := by
      rw [hWf]; exact fderiv_add (hS_d 0) (hC_d 0)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_fderiv_smul_le_of_differentiableAt (hsinΦ 0) (hwSd 0)
    have h2 := norm_fderiv_smul_le_of_differentiableAt (hcosΦ 0) (hvCd 0)
    have hs1 : |Real.sin (phaseΦ N 1 X 0 0)| ≤ 1 := Real.abs_sin_le_one _
    have hc1 : |Real.cos (phaseΦ N 1 X 0 0)| ≤ 1 := Real.abs_cos_le_one _
    have hNg : 0 ≤ N * ‖gradV X 0‖ := by positivity
    have t1 : |Real.sin (phaseΦ N 1 X 0 0)| * ‖fderiv ℝ (wS N 1 X g 1) 0‖ ≤ 1 * (4 * b1) :=
      mul_le_mul hs1 hgrw.1 (norm_nonneg _) zero_le_one
    have t2 : ‖fderiv ℝ (fun x ↦ Real.sin (phaseΦ N 1 X 0 x)) 0‖ * ‖wS N 1 X g 1 0‖ ≤
        (N * ‖gradV X 0‖) * (2 * b0) :=
      mul_le_mul hgradΦ.1 (hval 0).1 (norm_nonneg _) hNg
    have t3 : |Real.cos (phaseΦ N 1 X 0 0)| * ‖fderiv ℝ (vC N 1 X g 1) 0‖ ≤ 1 * (4 * b1) :=
      mul_le_mul hc1 hgrw.2 (norm_nonneg _) zero_le_one
    have t4 : ‖fderiv ℝ (fun x ↦ Real.cos (phaseΦ N 1 X 0 x)) 0‖ * ‖vC N 1 X g 1 0‖ ≤
        (N * ‖gradV X 0‖) * (2 * b0) :=
      mul_le_mul hgradΦ.2 (hval 0).2 (norm_nonneg _) hNg
    linarith
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (ez + ef) := pow_le_pow_right₀ hP1 (by omega)
  have hPf : (γ + CX) ^ ef ≤ (γ + CX) ^ (ez + ef) := pow_le_pow_right₀ hP1 (by omega)
  have hQ1 : 0 ≤ lam ^ 2 / N := by positivity
  have hQ2 : 0 ≤ (ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N := by positivity
  have hA : 4 * bz ≤ 8 * Cz * (γ + CX) ^ (ez + ef) * G0 * (lam ^ 2 / N) := by
    have := mul_le_mul_of_nonneg_left hPz (by positivity : 0 ≤ 8 * Cz * G0 * (lam ^ 2 / N))
    calc 4 * bz = 8 * Cz * G0 * (lam ^ 2 / N) * (γ + CX) ^ ez := by rw [hbz]; ring
      _ ≤ 8 * Cz * G0 * (lam ^ 2 / N) * (γ + CX) ^ (ez + ef) := this
      _ = _ := by ring
  have hB : 8 * b1 + 4 * (N * ‖gradV X 0‖) * b0 ≤
      8 * Cf * (γ + CX) ^ (ez + ef) * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N) := by
    have hnn : 0 ≤ Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) / N) * (N * ‖gradV X 0‖) := by
      positivity
    have heq : 8 * Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N)
        - (8 * b1 + 4 * (N * ‖gradV X 0‖) * b0)
        = 4 * (Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) / N) * (N * ‖gradV X 0‖)) := by ring
    have hid : 8 * b1 + 4 * (N * ‖gradV X 0‖) * b0 ≤
        8 * Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N) := by
      linarith
    refine hid.trans ?_
    have := mul_le_mul_of_nonneg_left hPf
      (by positivity : 0 ≤ 8 * Cf * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N))
    calc 8 * Cf * (γ + CX) ^ ef * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N)
        = 8 * Cf * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N) *
          (γ + CX) ^ ef := by ring
      _ ≤ 8 * Cf * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N) * (γ + CX) ^
          (ez + ef) := this
      _ = _ := by ring
  have hP0 : 0 ≤ (γ + CX) ^ (ez + ef) := by positivity
  have f1 := mul_nonneg (mul_nonneg (mul_nonneg hCz hP0) hG0) hQ1
  have f2 := mul_nonneg (mul_nonneg (mul_nonneg hCz hP0) hG0) hQ2
  have f3 := mul_nonneg (mul_nonneg (mul_nonneg hCf hP0) hG0) hQ1
  have f4 := mul_nonneg (mul_nonneg (mul_nonneg hCf hP0) hG0) hQ2
  have heq2 : (16 * Cz + 16 * Cf) * (γ + CX) ^ (ez + ef) * G0 *
        (lam ^ 2 / N + (ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N)
      - (8 * Cz * (γ + CX) ^ (ez + ef) * G0 * (lam ^ 2 / N) +
        8 * Cf * (γ + CX) ^ (ez + ef) * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N))
      = 8 * (Cz * (γ + CX) ^ (ez + ef) * G0 * (lam ^ 2 / N)) +
        16 * (Cz * (γ + CX) ^ (ez + ef) * G0 * ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N)) +
        16 * (Cf * (γ + CX) ^ (ez + ef) * G0 * (lam ^ 2 / N)) +
        8 * (Cf * (γ + CX) ^ (ez + ef) * G0 *
          ((ℓ' ^ 2 + lam / N) * (lam + N * ‖gradV X 0‖) / N)) := by ring
  have hfin := add_le_add hD hW
  linarith only [hfin, hA, hB, heq2, f1, f2, f3, f4]

/-- The Biot–Savart velocity of the realised vorticity of a presentation with smooth coefficients
supported in a ball is the sum of the velocities of its packets. -/
theorem biotSavart_realOm_eq_sum {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ) (P : Pres2) (t : ℝ) (hXs : ContDiff ℝ ∞ (R.X t)) {ρ : ℝ}
    (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) ∧ tsupport (P.om.g l q t) ⊆
      Metric.ball (0 : R2) ρ) :
    (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
      (packet N l (R.X t) (Analysis.slotPhase q) (P.om.g l q t)) ∧
      HasCompactSupport (packet N l (R.X t) (Analysis.slotPhase q) (P.om.g l q t))) ∧
    ContDiff ℝ ∞ (Pres2.realOm R.X N P t) ∧ HasCompactSupport (Pres2.realOm R.X N P t) ∧
    biotSavart (Pres2.realOm R.X N P t) = fun y ↦
      ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      biotSavart (packet N lq.1 (R.X t) (Analysis.slotPhase lq.2) (P.om.g lq.1 lq.2 t)) y := by
  have hpk : ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ (packet N l (R.X t) (Analysis.slotPhase q) (P.om.g l q t)) ∧
      HasCompactSupport (packet N l (R.X t) (Analysis.slotPhase q) (P.om.g l q t)) :=
    fun l q ↦ contDiff_packet hXs (hg l q).1 (hg l q).2 N l _
  have hreal : Pres2.realOm R.X N P t = fun y ↦
      ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      packet N lq.1 (R.X t) (Analysis.slotPhase lq.2) (P.om.g lq.1 lq.2 t) y := by
    funext y
    unfold Pres2.realOm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [packet, phaseΦ, phiL, Pres2.phase, mul_assoc]
  obtain ⟨hc, hs, hb⟩ :=
    biotSavart_finset_sum (Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)))
    (fun lq ↦ packet N lq.1 (R.X t) (Analysis.slotPhase lq.2) (P.om.g lq.1 lq.2 t))
      (fun lq _ ↦ hpk lq.1 lq.2)
  rw [hreal]
  exact ⟨hpk, hc, hs, hb⟩

/-- The Biot–Savart velocity of a packet with zero envelope vanishes. -/
theorem biotSavart_packet_zero (N : ℝ) (l : ℕ) (X : R2 → ℝ) (ϑ : ℝ) :
    biotSavart (packet N l X ϑ (fun _ ↦ 0)) = fun _ ↦ 0 := by
  have hpk : packet N l X ϑ (fun _ ↦ 0) = fun _ ↦ 0 := by funext x; simp [packet]
  rw [hpk]
  have h := biotSavart_const_mul (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero 0
  simp only [mul_zero, zero_smul] at h
  exact h

/-- `(lg ^ a) ^ n = lg ^ (n a)` for `lg ≥ 1`. -/
theorem rpow_pow_eq_rpow_nat_mul {lg a : ℝ} (hlg : 1 ≤ lg) (n : ℕ) :
    (lg ^ a) ^ n = lg ^ (n * a) := by
  cas

end Layer
end BoussinesqBlowup
