/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.DistributionTheory.TestFunction.IntegrationByParts
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Layer.Stage.InsertionForce

/-!
# The layer vorticity and nonstationary phase

Defines the vorticity of the layer `omegaLayer` with its zero mean correction `corrCoeff`, its
Biot-Savart velocity `uLayer`, the velocity `corrVel` of the correction bump and the residual
`corrResOm` of the correction; above a threshold the layer vorticity has integral zero
(`corrector_meanZero`). Repeated integration by parts with the operator `nspL` bounds the
oscillatory integrals of the pieces (`corrector_small_aux_nonstationary`,
`corrector_small_osc_aux`), so the correction coefficient is smaller than any power of `N`
(`corrector_small_aux_c`). The vorticity coefficients of the error and its transport term have the
derivative bounds the oscillatory bound needs (`corrector_small_aux_envFt`,
`corrector_small_aux_envA`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The vorticity of the pieces of the layer, the sum of the realised vorticities of pieces 0 to
`M`. -/
@[expose]
def omegaPieces (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  ∑ j ∈ Finset.range (p.M + 1), Pres2.realOm R.X p.N (piece Pr p R Nprev j) t x

/-- The correction coefficient `c(t)`, minus the integral of the vorticity of the pieces. -/
@[expose]
def corrCoeff (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) : ℝ :=
  -(∫ x, omegaPieces Pr p R Nprev t x)

/-- The vorticity of the layer: the pieces plus `c(t) χ_c`, which makes its integral zero. -/
@[expose] def omegaLayer (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  omegaPieces Pr p R Nprev t x + corrCoeff Pr p R Nprev t * Pr.χc x

/-- The velocity of the layer, the Biot–Savart velocity of its vorticity. -/
@[expose]
def uLayer (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ) : R2 → R2 :=
  biotSavart (omegaLayer Pr p R Nprev t)

/-- The velocity of the correction bump, the Biot–Savart velocity of `χ_c`. -/
@[expose] def corrVel (Pr : Profiles) : R2 → R2 := biotSavart Pr.χc

/-- The vorticity residual of the correction: `c'(t) χ_c`, plus the advection of `c χ_c` by
background plus layer velocity, plus `c` times the advection of background plus pieces vorticity by
`corrVel`. -/
@[expose] def corrResOm (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t * Pr.χc x +
    advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y) (fun y ↦
      corrCoeff Pr p R Nprev t * Pr.χc y) x +
    corrCoeff Pr p R Nprev t * advect (corrVel Pr) (fun y ↦
      B.Om t y + omegaPieces Pr p R Nprev t y) x

/-- Above a threshold, the vorticity of the layer has integral zero at every time of the stage. -/
theorem corrector_meanZero (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, ∫ x, omegaLayer Pr p R Nprev t x = 0 := by
  obtain ⟨N0, hN0⟩ := piece_smooth Pr β Cg
  refine ⟨N0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH t ht
  have hsm := hN0 p hpβ hpN R K Nprev hG hH
  have hXc : Continuous (R.X t) := (differentiable_X R t).continuous
  have hint : Integrable (omegaPieces Pr p R Nprev t) := by
    unfold omegaPieces
    refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t = fun _ ↦ 0 := by
        funext x; simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz]; exact integrable_zero _ _ _
    · unfold Pres2.realOm
      refine MeasureTheory.integrable_finsetSum _ fun l _ ↦
        MeasureTheory.integrable_finsetSum _ fun q _ ↦ ?_
      obtain ⟨-, ⟨hs, hc⟩, -⟩ := hsm j hpos t ht l q
      refine Continuous.integrable_of_hasCompactSupport (hs.continuous.mul ?_) hc.mul_right
      exact Real.continuous_cos.comp ((continuous_const.mul hXc).add continuous_const)
  have hχi : Integrable Pr.χc :=
    Pr.hχc.smooth.continuous.integrable_of_hasCompactSupport Pr.hχc.compact
  unfold omegaLayer corrCoeff
  rw [integral_add hint (hχi.const_mul _), integral_const_mul, Pr.hχc.integral_one]
  ring

/-- The integration by parts operator of nonstationary phase, `L f = Σᵢ ∂ᵢ (f ∂ᵢX/|∇X|²)`. Moving
one derivative from `cos (N X + ϑ)` onto `f` turns `∫ f cos` into `-N⁻¹ ∫ (L f) sin`. -/
private def nspL (X : R2 → ℝ) (f : R2 → ℝ) (x : R2) : ℝ :=
  ∑ i : Fin 2, pd i (fun y ↦ f y * (pd i X y / gradSq X y)) x

/-- Partial derivatives of `w sin (N X + ϑ)` and `w cos (N X + ϑ)` by the product and chain
rules. -/
private theorem corrector_small_pd_trig_aux {w X : R2 → ℝ} (hw : Differentiable ℝ w)
    (hX : Differentiable ℝ X)
    (N ϑ : ℝ) (i : Fin 2) (x : R2) :
    pd i (fun y ↦ w y * Real.sin (N * X y + ϑ)) x =
      pd i w x * Real.sin (N * X x + ϑ) + w x * (Real.cos (N * X x + ϑ) * (N * pd i X x)) ∧
    pd i (fun y ↦ w y * Real.cos (N * X y + ϑ)) x =
      pd i w x * Real.cos (N * X x + ϑ) - w x * (Real.sin (N * X x + ϑ) * (N * pd i X x)) := by
  have hΦ : DifferentiableAt ℝ (fun y ↦ N * X y + ϑ) x := ((hX x).const_mul N).add_const ϑ
  have hΦ' : fderiv ℝ (fun y ↦ N * X y + ϑ) x = N • fderiv ℝ X x := by
    rw [fderiv_add_const, fderiv_const_mul (hX x)]
  have hs : DifferentiableAt ℝ (fun y ↦ Real.sin (N * X y + ϑ)) x := hΦ.sin
  have hc : DifferentiableAt ℝ (fun y ↦ Real.cos (N * X y + ϑ)) x := hΦ.cos
  unfold pd
  constructor
  · rw [fderiv_fun_mul (hw x) hs, fderiv_sin hΦ, hΦ']
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · rw [fderiv_fun_mul (hw x) hc, fderiv_cos hΦ, hΦ']
    simp only [add_apply, smul_apply, neg_apply,
      smul_eq_mul, neg_smul]
    ring

/-- One step of nonstationary phase: where `∇X` does not vanish on the support of `f`,
`∫ f cos (N X + ϑ) = -N⁻¹ ∫ (L f) sin (N X + ϑ)` and
`∫ f sin (N X + ϑ) = N⁻¹ ∫ (L f) cos (N X + ϑ)`. -/
private theorem corrector_small_ibp_aux {X f : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hX : ContDiff ℝ 2 X)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hsub : tsupport f ⊆ U)
    (hgrad : ∀ x ∈ U, gradSq X x ≠ 0) {N : ℝ} (hN : N ≠ 0) (ϑ : ℝ) :
    ∫ x, f x * Real.cos (N * X x + ϑ) = -(N⁻¹ * ∫ x, nspL X f x * Real.sin (N * X x + ϑ)) ∧
    ∫ x, f x * Real.sin (N * X x + ϑ) = N⁻¹ * ∫ x, nspL X f x * Real.cos (N * X x + ϑ) := by
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hpdX : ∀ i, ContDiff ℝ 1 (pd i X) := fun i ↦ by
    unfold pd
    exact (hX.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgs : ContDiff ℝ 1 (gradSq X) := by
    unfold gradSq; exact ((hpdX 0).pow 2).add ((hpdX 1).pow 2)
  have hq : ∀ i, ContDiffOn ℝ 1 (fun y ↦ pd i X y / gradSq X y) U := fun i ↦
    (hpdX i).contDiffOn.div hgs.contDiffOn hgrad
  set w : Fin 2 → R2 → ℝ := fun i y ↦ f y * (pd i X y / gradSq X y) with hw
  have hwreg : ∀ i, ContDiff ℝ 1 (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ tsupport f :=
    fun i ↦ contDiff_mul_of_contDiffOn_tsupport (n := 1) hU hsub hf hfc (hq i)
  have hrec : ∀ x, ∑ i : Fin 2, w i x * pd i X x = f x := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hg := hgrad x (hsub hx)
      simp only [hw, Fin.sum_univ_two]
      unfold gradSq at hg ⊢
      field_simp
    · have : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hw, this]
  have hXc : Continuous X := hXd.continuous
  have htrig : ∀ (b : Bool), Continuous fun x : R2 ↦
      if b then Real.sin (N * X x + ϑ) else Real.cos (N * X x + ϑ) := by
    intro b; cases b
    · exact Real.continuous_cos.comp ((continuous_const.mul hXc).add continuous_const)
    · exact Real.continuous_sin.comp ((continuous_const.mul hXc).add continuous_const)
  have hsinc : Continuous fun x : R2 ↦ Real.sin (N * X x + ϑ) := by simpa using htrig true
  have hcosc : Continuous fun x : R2 ↦ Real.cos (N * X x + ϑ) := by simpa using htrig false
  have hint : ∀ {g : R2 → ℝ}, Continuous g → HasCompactSupport g → ∀ {h : R2 → ℝ}, Continuous h →
      Integrable (fun x ↦ g x * h x) :=
        fun hg hgc h hh ↦ (hg.mul hh).integrable_of_hasCompactSupport hgc.mul_right
  have hwc : ∀ i, Continuous (w i) := fun i ↦ (hwreg i).1.continuous
  have hpdwc : ∀ i, Continuous (pd i (w i)) := fun i ↦ by
    unfold pd; exact ((hwreg i).1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdwcs : ∀ i, HasCompactSupport (pd i (w i)) := fun i ↦ by
    change HasCompactSupport (fun x ↦ fderiv ℝ (w i) x (e i))
    exact (hwreg i).2.1.fderiv_apply (𝕜 := ℝ) (e i)
  have hpdXc : ∀ i, Continuous (pd i X) := fun i ↦ (hpdX i).continuous
  constructor
  · have hF : ∀ i, ContDiff ℝ 1 (fun x ↦ w i x * Real.sin (N * X x + ϑ)) ∧
        HasCompactSupport (fun x ↦ w i x * Real.sin (N * X x + ϑ)) := fun i ↦
      ⟨(hwreg i).1.mul ((contDiff_const.mul (hX.of_le (by norm_num))).add contDiff_const).sin,
        (hwreg i).2.1.mul_right⟩
    have hzero : ∀ i, ∫ x, pd i (fun x ↦ w i x * Real.sin (N * X x + ϑ)) x = 0 := fun i ↦
      PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport i (hF i).1 (hF i).2
    have hexp : ∀ i x, pd i (fun x ↦ w i x * Real.sin (N * X x + ϑ)) x =
        pd i (w i) x * Real.sin (N * X x + ϑ) + w i x * (Real.cos (N * X x + ϑ) * (N * pd i X x)) :=
      fun i x ↦ (corrector_small_pd_trig_aux ((hwreg i).1.differentiable one_ne_zero) hXd N ϑ i x).1
    have hL : ∀ x, nspL X f x = pd 0 (w 0) x + pd 1 (w 1) x := fun x ↦ by cas
    have hIa : ∀ i, Integrable fun x ↦ pd i (w i) x * Real.sin (N * X x + ϑ) := fun i ↦
      hint (hpdwc i) (hpdwcs i) hsinc
    have hIb : ∀ i, Integrable fun x ↦ w i x * (Real.cos (N * X x + ϑ) * (N * pd i X x)) := fun i ↦
      hint (hwc i) (hwreg i).2.1 (hcosc.mul (continuous_const.mul (hpdXc i)))
    have h1 : ∀ i, (∫ x, pd i (w i) x * Real.sin (N * X x + ϑ)) +
        ∫ x, w i x * (Real.cos (N * X x + ϑ) * (N * pd i X x)) = 0 := by
      intro i
      rw [← integral_add (hIa i) (hIb i), ← hzero i]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hexp i x).symm)
    have hA : ∫ x, nspL X f x * Real.sin (N * X x + ϑ) =
        (∫ x, pd 0 (w 0) x * Real.sin (N * X x + ϑ)) + ∫ x,
          pd 1 (w 1) x * Real.sin (N * X x + ϑ) := by
      have e : (fun x ↦ nspL X f x * Real.sin (N * X x + ϑ)) =
          fun x ↦ pd 0 (w 0) x * Real.sin (N * X x + ϑ) + pd 1 (w 1) x * Real.sin (N * X x + ϑ) :=
        funext fun x ↦ by rw [hL x]; ring
      rw [e, integral_add (hIa 0) (hIa 1)]
    have hB : N * ∫ x, f x * Real.cos (N * X x + ϑ) =
        (∫ x, w 0 x * (Real.cos (N * X x + ϑ) * (N * pd 0 X x))) +
          ∫ x, w 1 x * (Real.cos (N * X x + ϑ) * (N * pd 1 X x)) := by
      have e : (fun x ↦ N * (f x * Real.cos (N * X x + ϑ))) =
          fun x ↦ w 0 x * (Real.cos (N * X x + ϑ) * (N * pd 0 X x)) +
            w 1 x * (Real.cos (N * X x + ϑ) * (N * pd 1 X x)) := by
        funext x
        have := hrec x
        simp only [Fin.sum_univ_two] at this
        rw [← this]; ring
      rw [← integral_const_mul, e, integral_add (hIb 0) (hIb 1)]
    have hkey : (∫ x, nspL X f x * Real.sin (N * X x + ϑ)) + N * ∫ x,
        f x * Real.cos (N * X x + ϑ) = 0 := by
      rw [hA, hB]; linarith [h1 0, h1 1]
    field_simp
    linarith
  · have hF : ∀ i, ContDiff ℝ 1 (fun x ↦ w i x * Real.cos (N * X x + ϑ)) ∧
        HasCompactSupport (fun x ↦ w i x * Real.cos (N * X x + ϑ)) := fun i ↦
      ⟨(hwreg i).1.mul ((contDiff_const.mul (hX.of_le (by norm_num))).add contDiff_const).cos,
        (hwreg i).2.1.mul_right⟩
    have hzero : ∀ i, ∫ x, pd i (fun x ↦ w i x * Real.cos (N * X x + ϑ)) x = 0 := fun i ↦
      PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport i (hF i).1 (hF i).2
    have hexp : ∀ i x, pd i (fun x ↦ w i x * Real.cos (N * X x + ϑ)) x =
        pd i (w i) x * Real.cos (N * X x + ϑ) - w i x * (Real.sin (N * X x + ϑ) * (N * pd i X x)) :=
      fun i x ↦ (corrector_small_pd_trig_aux ((hwreg i).1.differentiable one_ne_zero) hXd N ϑ i x).2
    have hL : ∀ x, nspL X f x = pd 0 (w 0) x + pd 1 (w 1) x := fun x ↦ by cas
    have hIa : ∀ i, Integrable fun x ↦ pd i (w i) x * Real.cos (N * X x + ϑ) := fun i ↦
      hint (hpdwc i) (hpdwcs i) hcosc
    have hIb : ∀ i, Integrable fun x ↦ w i x * (Real.sin (N * X x + ϑ) * (N * pd i X x)) := fun i ↦
      hint (hwc i) (hwreg i).2.1 (hsinc.mul (continuous_const.mul (hpdXc i)))
    have h1 : ∀ i, (∫ x, pd i (w i) x * Real.cos (N * X x + ϑ)) -
        ∫ x, w i x * (Real.sin (N * X x + ϑ) * (N * pd i X x)) = 0 := by
      intro i
      rw [← integral_sub (hIa i) (hIb i), ← hzero i]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hexp i x).symm)
    have hA : ∫ x, nspL X f x * Real.cos (N * X x + ϑ) =
        (∫ x, pd 0 (w 0) x * Real.cos (N * X x + ϑ)) + ∫ x,
          pd 1 (w 1) x * Real.cos (N * X x + ϑ) := by
      have e : (fun x ↦ nspL X f x * Real.cos (N * X x + ϑ)) =
          fun x ↦ pd 0 (w 0) x * Real.cos (N * X x + ϑ) + pd 1 (w 1) x * Real.cos (N * X x + ϑ) :=
        funext fun x ↦ by rw [hL x]; ring
      rw [e, integral_add (hIa 0) (hIa 1)]
    have hB : N * ∫ x, f x * Real.sin (N * X x + ϑ) =
        (∫ x, w 0 x * (Real.sin (N * X x + ϑ) * (N * pd 0 X x))) +
          ∫ x, w 1 x * (Real.sin (N * X x + ϑ) * (N * pd 1 X x)) := by
      have e : (fun x ↦ N * (f x * Real.sin (N * X x + ϑ))) =
          fun x ↦ w 0 x * (Real.sin (N * X x + ϑ) * (N * pd 0 X x)) +
            w 1 x * (Real.sin (N * X x + ϑ) * (N * pd 1 X x)) := by
        funext x
        have := hrec x
        simp only [Fin.sum_univ_two] at this
        rw [← this]; ring
      rw [← integral_const_mul, e, integral_add (hIb 0) (hIb 1)]
    have hkey : (∫ x, nspL X f x * Real.cos (N * X x + ϑ)) - N * ∫ x,
        f x * Real.sin (N * X x + ϑ) = 0 := by
      rw [hA, hB]; linarith [h1 0, h1 1]
    field_simp
    linarith

/-- `L f` loses one derivative: it is `C^n` for `f ∈ C^(n+1)` and `X ∈ C^(n+2)`, compactly supported
in the support of `f`. -/
private theorem corrector_small_Lreg_aux {n : ℕ} {X f : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hX : ContDiff ℝ (n + 2) X) (hf : ContDiff ℝ (n + 1) f) (hfc : HasCompactSupport f)
    (hsub : tsupport f ⊆ U) (hgrad : ∀ x ∈ U, gradSq X x ≠ 0) :
    ContDiff ℝ n (nspL X f) ∧ HasCompactSupport (nspL X f) ∧ tsupport (nspL X f) ⊆ tsupport f := by
  have hpdX : ∀ i, ContDiff ℝ (n + 1) (pd i X) := fun i ↦ by
    unfold pd
    exact (hX.fderiv_right (m := n + 1) (by norm_cast)).clm_apply contDiff_const
  have hgs : ContDiff ℝ (n + 1) (gradSq X) := by
    unfold gradSq; exact ((hpdX 0).pow 2).add ((hpdX 1).pow 2)
  have hq : ∀ i, ContDiffOn ℝ (n + 1) (fun y ↦ pd i X y / gradSq X y) U := fun i ↦
    (hpdX i).contDiffOn.div hgs.contDiffOn hgrad
  have hw : ∀ i, ContDiff ℝ (n + 1) (fun y ↦ f y * (pd i X y / gradSq X y)) ∧
      HasCompactSupport (fun y ↦ f y * (pd i X y / gradSq X y)) ∧
      tsupport (fun y ↦ f y * (pd i X y / gradSq X y)) ⊆ tsupport f := fun i ↦
    contDiff_mul_of_contDiffOn_tsupport (n := n + 1) hU hsub (by exact_mod_cast hf) hfc (hq i)
  have hpw : ∀ i, ContDiff ℝ n (pd i (fun y ↦ f y * (pd i X y / gradSq X y))) ∧
      HasCompactSupport (pd i (fun y ↦ f y * (pd i X y / gradSq X y))) ∧
      tsupport (pd i (fun y ↦ f y * (pd i X y / gradSq X y))) ⊆ tsupport f := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hw i
    refine ⟨?_, ?_, ?_⟩
    · unfold pd; exact (h1.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const
    · change HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ f y * (pd i X y / gradSq X y)) x (e i))
      exact h2.fderiv_apply (𝕜 := ℝ) (e i)
    · refine (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ).trans h3)
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h; apply hx; change fderiv ℝ _ x (e i) = 0; rw [h]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold nspL
    exact ContDiff.sum fun i _ ↦ (hpw i).1
  · have : nspL X f = fun x ↦ pd 0 (fun y ↦ f y * (pd 0 X y / gradSq X y)) x +
        pd 1 (fun y ↦ f y * (pd 1 X y / gradSq X y)) x := by cas
    rw [this]; exact (hpw 0).2.1.add (hpw 1).2.1
  · have : nspL X f = (pd 0 (fun y ↦ f y * (pd 0 X y / gradSq X y))) +
        pd 1 (fun y ↦ f y * (pd 1 X y / gradSq X y)) := by
      funext x; simp only [nspL, Fin.sum_univ_two, Pi.add_apply]
    rw [this]
    exact (tsupport_add _ _).trans (union_subset (hpw 0).2.2 (hpw 1).2.2)

/-- Nonstationary phase to order `K`: for `f ∈ C^K` supported where `∇X ≠ 0`, `|∫ f cos (N X + ϑ)|`
and `|∫ f sin (N X + ϑ)|` are at most `|N| ^ (-K) ∫ |L^K f|`. -/
private theorem corrector_small_aux_nonstationary (K : ℕ) {X : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hX : ∀ n : ℕ, ContDiff ℝ n X) (hgrad : ∀ x ∈ U, gradSq X x ≠ 0) {N : ℝ} (hN : N ≠ 0) (ϑ : ℝ) :
    ∀ f : R2 → ℝ, ContDiff ℝ K f → HasCompactSupport f → tsupport f ⊆ U →
      ContDiff ℝ 0 ((nspL X)^[K] f) ∧ HasCompactSupport ((nspL X)^[K] f) ∧
      tsupport ((nspL X)^[K] f) ⊆ tsupport f ∧
      |∫ x, f x * Real.cos (N * X x + ϑ)| ≤ |N|⁻¹ ^ K * ∫ x, |((nspL X)^[K] f) x| ∧
      |∫ x, f x * Real.sin (N * X x + ϑ)| ≤ |N|⁻¹ ^ K * ∫ x, |((nspL X)^[K] f) x| := by
  induction K with
  | zero =>
      intro f hf hfc _
      have hI : Integrable fun x ↦ |f x| :=
        (hf.continuous.abs).integrable_of_hasCompactSupport hfc.abs
      have hc : ∀ x, |f x * Real.cos (N * X x + ϑ)| ≤ |f x| := fun x ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hs : ∀ x, |f x * Real.sin (N * X x + ϑ)| ≤ |f x| := fun x ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      simp only [pow_zero, one_mul, Function.iterate_zero_apply]
      exact ⟨hf, hfc, subset_rfl,
        (abs_integral_le_integral_abs).trans
          (integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) hI
          (ae_of_all _ hc)),
        (abs_integral_le_integral_abs).trans
          (integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) hI
          (ae_of_all _ hs))⟩
  | succ K ih =>
      intro f hf hfc hsub
      obtain ⟨hLc, hLs, hLt⟩ := corrector_small_Lreg_aux (n := K) hU (hX (K + 2)) hf hfc hsub hgrad
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (nspL X f) hLc hLs (hLt.trans hsub)
      obtain ⟨e1, e2⟩ := corrector_small_ibp_aux hU (hX 2)
        (hf.of_le (by exact_mod_cast (by omega : 1 ≤ K + 1))) hfc hsub hgrad hN ϑ
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]
      · rw [Function.iterate_succ_apply]; exact i3.trans hLt
      · rw [e1, abs_neg, abs_mul, abs_inv, Function.iterate_succ_apply, pow_succ']
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left i5 (by positivity)
      · rw [e2, abs_mul, abs_inv, Function.iterate_succ_apply, pow_succ']
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left i4 (by positivity)

/-- One application of `L` raises the derivative bound by a controlled factor: with `qt = 1/|∇X|²`
on the ball of radius `3ℓ'/2` and bounds `Qq` on the derivatives of `∂ᵢX qt`, derivative bounds on
`g` give derivative bounds on `L g` one order lower. -/
private theorem corrector_small_Lstep_aux {X : R2 → ℝ} {qt : R2 → ℝ} {ℓ' : ℝ} {n : ℕ}
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X) (hqts : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqtV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹)
    {Qq : ℝ} (hqb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ n + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦ pd i X y * qt y) y| ≤ Qq)
    {f g : R2 → ℝ} (hf : tsupport f ⊆ Metric.ball (0 : R2) ℓ') (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgs : tsupport g ⊆ tsupport f) {Ak : ℝ}
    (hgb : ∀ v : List (Fin 2), v.length ≤ n + 1 → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v g y| ≤ Ak) :
    ContDiff ℝ (⊤ : ℕ∞) (nspL X g) ∧ tsupport (nspL X g) ⊆ tsupport f ∧
      ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (nspL X g) y| ≤ 2 ^ (n + 2) * Ak * Qq := by
  set V := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hbV : Metric.ball (0 : R2) ℓ' ⊆ V := by
    rcases le_or_gt 0 ℓ' with h | h
    · exact Metric.ball_subset_ball (by linarith)
    · rw [Metric.ball_eq_empty.mpr h.le]; exact empty_subset _
  have hq : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ pd i X y * qt y) := fun i ↦
    (contDiff_top_partialDeriv (i := i) hXs).mul hqts
  have hw : ∀ i, (fun y ↦ g y * (pd i X y / gradSq X y)) = fun y ↦ g y * (pd i X y * qt y) := by
    intro i; funext y
    by_cases hy : y ∈ V
    · rw [hqtV y hy, div_eq_mul_inv]
    · have : g y = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h ↦ hy (hbV (hf (hgs h)))
      simp [this]
  have hprod : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g y * (pd i X y * qt y)) := fun i ↦ hg.mul (hq i)
  set P : Fin 2 → R2 → ℝ := fun i ↦ ∂[i] (fun y ↦ g y * (pd i X y * qt y)) with hP
  have hPs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (P i) :=
    fun i ↦ contDiff_top_iteratedPartialDeriv (hprod i) [i]
  have hL : nspL X g = fun y ↦ P 0 y + P 1 y := by
    funext y; simp only [nspL, Fin.sum_univ_two, hw, hP]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]; exact (hPs 0).add (hPs 1)
  · rw [hL]
    refine (tsupport_add (P 0) (P 1)).trans (union_subset ?_ ?_) <;>
    · refine (PDE.tsupport_partialDeriv_subset _).trans ?_
      exact (closure_mono (Function.support_mul_subset_left _ _)).trans hgs
  · intro v hv y hy
    rw [hL, Analysis.iterPartial_add ((hPs 0).of_le (by exact_mod_cast le_top))
        ((hPs 1).of_le (by exact_mod_cast le_top)) v le_rfl]
    have hterm : ∀ i, |iteratedPartialDeriv v (P i) y| ≤ 2 ^ (n + 1) * Ak * Qq := by
      intro i
      have e1 : iteratedPartialDeriv v (P i) y = iteratedPartialDeriv (v ++ [i]) (fun y ↦
          g y * (pd i X y * qt y)) y := by
        rw [Analysis.iterPartial_append]; rfl
      rw [e1]
      exact abs_iteratedPartialDeriv_mul_le V (n + 1) g _ Ak Qq hg (hq i) hgb (hqb i) (v ++ [i])
        (by simp; omega) y hy
    calc |iteratedPartialDeriv v (P 0) y + iteratedPartialDeriv v (P 1) y|
        ≤ |iteratedPartialDeriv v (P 0) y| + |iteratedPartialDeriv v (P 1) y| := abs_add_le _ _
      _ ≤ 2 ^ (n + 1) * Ak * Qq + 2 ^ (n + 1) * Ak * Qq := add_le_add (hterm 0) (hterm 1)
      _ = 2 ^ (n + 2) * Ak * Qq := by ring

/-- Iterating `corrector_small_Lstep_aux`: `L^k g` has derivatives of order `n` bounded by
`(2 ^ (Kt + 2) Qq) ^ k` times the bound of `g` in order `n + k`, for `n + k ≤ Kt`. -/
private theorem corrector_small_supL_aux {X qt : R2 → ℝ} {ℓ' : ℝ} (Kt : ℕ)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X) (hqts : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqtV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹)
    {Qq : ℝ} (hQq : 0 ≤ Qq) (hqb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kt + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦ pd i X y * qt y) y| ≤ Qq)
    {f : R2 → ℝ} (hf : tsupport f ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ k n : ℕ, n + k ≤ Kt → ∀ (g : R2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → tsupport g ⊆ tsupport f →
      ∀ A : ℝ, 0 ≤ A → (∀ v : List (Fin 2), v.length ≤ n + k →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v g y| ≤ A) →
      ContDiff ℝ (⊤ : ℕ∞) ((nspL X)^[k] g) ∧ tsupport ((nspL X)^[k] g) ⊆ tsupport f ∧
      ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v ((nspL X)^[k] g) y| ≤ (2 ^ (Kt + 2) * Qq) ^ k * A := by
  intro k
  induction k with
  | zero =>
      intro n _ g hg hgs A _ hgb
      simp only [Function.iterate_zero_apply, pow_zero, one_mul, add_zero] at hgb ⊢
      exact ⟨hg, hgs, hgb⟩
  | succ k ih =>
      intro n hn g hg hgs A hA hgb
      obtain ⟨h1, h2, h3⟩ := corrector_small_Lstep_aux (n := n + k) hXs hqts hqtV
        (fun i v hv y hy ↦ hqb i v (by omega) y hy) hf hg hgs
        (fun v hv y hy ↦ hgb v (by omega) y hy)
      have hA' : 0 ≤ 2 ^ (Kt + 2) * Qq * A := by positivity
      have h3' : ∀ v : List (Fin 2), v.length ≤ n + k → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv v (nspL X g) y| ≤ 2 ^ (Kt + 2) * Qq * A := by
        intro v hv y hy
        refine (h3 v hv y hy).trans ?_
        have h2p : (2 : ℝ) ^ (n + k + 2) ≤ 2 ^ (Kt + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc 2 ^ (n + k + 2) * A * Qq = 2 ^ (n + k + 2) * (Qq * A) := by ring
          _ ≤ 2 ^ (Kt + 2) * (Qq * A) := mul_le_mul_of_nonneg_right h2p (by positivity)
          _ = 2 ^ (Kt + 2) * Qq * A := by ring
      obtain ⟨i1, i2, i3⟩ := ih n (by omega) (nspL X g) h1 h2 _ hA' h3'
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact i1
      · rw [Function.iterate_succ_apply]; exact i2
      · intro v hv y hy
        rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
        exact i3 v hv y hy

/-- Oscillatory integral bound: for `g` supported in the ball of radius `ℓ' ≤ 1` with derivatives up
to order `Kt` at most `A`, `|∫ g cos (N X + ϑ)|` and `|∫ g sin (N X + ϑ)|` are at most
`|N| ^ (-Kt) |B₁| (2 ^ (Kt + 2) Qq) ^ Kt A`. -/
theorem corrector_small_osc_aux (Kt : ℕ) {X qt : R2 → ℝ} {ℓ' : ℝ} (hℓ0 : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X) (hgrad : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), gradSq X y ≠ 0)
    (hqts : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqtV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹)
    {Qq : ℝ} (hQq : 0 ≤ Qq) (hqb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kt + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦ pd i X y * qt y) y| ≤ Qq)
    {g : R2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    {A : ℝ} (hA : 0 ≤ A) (hgb : ∀ v : List (Fin 2), v.length ≤ Kt →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v g y| ≤ A) {N : ℝ} (hN : N ≠ 0) (ϑ : ℝ) :
    |∫ x, g x * Real.cos (N * X x + ϑ)| ≤
        |N|⁻¹ ^ Kt * (volume.real (Metric.closedBall (0 : R2) 1) * ((2 ^ (Kt + 2) * Qq) ^ Kt * A)) ∧
    |∫ x, g x * Real.sin (N * X x + ϑ)| ≤
        |N|⁻¹ ^ Kt * (volume.real (Metric.closedBall (0 : R2) 1) *
            ((2 ^ (Kt + 2) * Qq) ^ Kt * A)) := by
  have hgc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hgs.trans Metric.ball_subset_closedBall)
  have hU : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hsubU : tsupport g ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    hgs.trans (Metric.ball_subset_ball (by linarith))
  obtain ⟨-, -, -, h4, h5⟩ := corrector_small_aux_nonstationary Kt hU
    (fun n ↦ hXs.of_le (by exact_mod_cast le_top)) hgrad hN ϑ g
      (hg.of_le (by exact_mod_cast le_top)) hgc hsubU
  obtain ⟨-, s2, s3⟩ := corrector_small_supL_aux Kt hXs hqts hqtV hQq hqb hgs Kt 0 (by omega) g hg
      subset_rfl A hA
    (fun v hv y hy ↦ hgb v (by omega) y hy)
  have hV : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) (3 / 2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  set S : ℝ := (2 ^ (Kt + 2) * Qq) ^ Kt * A
  have hS0 : 0 ≤ S := by positivity
  have hK : IsCompact (Metric.closedBall (0 : R2) 1) := isCompact_closedBall _ _
  have hpt : ∀ x, |((nspL X)^[Kt] g) x| ≤
      (Metric.closedBall (0 : R2) 1).indicator (fun _ ↦ S) x := by
    intro x
    by_cases hx : x ∈ tsupport g
    · have hx1 : x ∈ Metric.closedBall (0 : R2) 1 :=
        Metric.closedBall_subset_closedBall hℓ1 (Metric.ball_subset_closedBall (hgs hx))
      rw [Set.indicator_of_mem hx1]
      have := s3 [] (by simp) x (hV (hgs hx))
      simpa [iteratedPartialDeriv_word] using this
    · have h0 : ((nspL X)^[Kt] g) x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (s2 h))
      rw [h0, abs_zero]; exact Set.indicator_nonneg (fun _ _ ↦ hS0) x
  have hgi : Integrable ((Metric.closedBall (0 : R2) 1).indicator fun _ ↦ S) volume :=
    (continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have hint : ∫ x, |((nspL X)^[Kt] g) x| ≤ volume.real (Metric.closedBall (0 : R2) 1) * S := by
    calc ∫ x, |((nspL X)^[Kt] g) x| ≤ ∫ x, (Metric.closedBall (0 : R2) 1).indicator (fun _ ↦ S) x :=
          integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) hgi (ae_of_all _ hpt)
      _ = volume.real (Metric.closedBall (0 : R2) 1) * S := by
          rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul]
  constructor
  · exact h4.trans (mul_le_mul_of_nonneg_left hint (by positivity))
  · exact h5.trans (mul_le_mul_of_nonneg_left hint (by positivity))

/-- The oscillatory integral bound under `PhaseHyp`, with the constant `Qq` written through the
setup bounds of `qt`. -/
theorem corrector_small_aux_term (Kt : ℕ) {Qt : ℝ} (hQt : 0 ≤ Qt) {et : ℕ}
    (hsetup : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∃ qt : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) qt ∧
        (∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹) ∧
        (∀ w : List (Fin 2), w.length ≤ Kt + 1 → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et))
    {X : R2 → ℝ} {M : ℕ} {γ CX ℓ' : ℝ} (hph : PhaseHyp X M γ CX ℓ')
    {g : R2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    {A : ℝ} (hA : 0 ≤ A) (hgb : ∀ v : List (Fin 2), v.length ≤ Kt →
              ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v g y| ≤ A) {N : ℝ} (hN : N ≠ 0) (ϑ : ℝ) :
    |∫ x, g x * Real.cos (N * X x + ϑ)| ≤ |N|⁻¹ ^ Kt *
        (volume.real (Metric.closedBall (0 : R2) 1) *
          ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt * A)) ∧
    |∫ x, g x * Real.sin (N * X x + ϑ)| ≤ |N|⁻¹ ^ Kt *
        (volume.real (Metric.closedBall (0 : R2) 1) *
          ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt * A)) := by
  obtain ⟨qt, hqts, hqtV, hqtb⟩ := hsetup X M γ CX ℓ' hph
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' hph
  have hℓ0 := hph.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hph.ℓ'_le.trans (min_le_left _ _)
  have hγ0 : 0 ≤ γ := zero_le_one.trans hph.one_le_γ
  have hCX0 : 0 ≤ CX := hph.CX_pos.le
  have hgrad : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), gradSq X y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le (by norm_num) (one_ninth_le_gradSq X M γ CX ℓ' hph y hy)).ne'
  have hV2 : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hqb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kt + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦ pd i X y * qt y) y| ≤
            2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) := by
    intro i
    refine abs_iteratedPartialDeriv_mul_le _ (Kt + 1) (pd i X) qt _ _
        (contDiff_top_partialDeriv (i := i) hXs) hqts ?_ hqtb
    intro v _ y hy
    have e1 : iteratedPartialDeriv v (pd i X) y = iteratedPartialDeriv (v ++ [i]) X y := by
      rw [Analysis.iterPartial_append]; rfl
    rw [e1]
    exact hXb (v ++ [i]) (by simp) y (hV2 hy)
  have hQq : 0 ≤ 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) := by positivity
  exact corrector_small_osc_aux Kt hℓ0 hℓ1 hXs hgrad hqts hqtV hQq hqb hg hgs hA hgb hN ϑ

/-- Monotonicity of a triple product of nonnegative bounds. -/
theorem corrector_small_aux_mul3 {a a' b b' c c' : ℝ} (ha : a ≤ a') (ha' : 0 ≤ a')
    (hb0 : 0 ≤ b) (hb : b ≤ b')
    (hc0 : 0 ≤ c) (hc : c ≤ c') : a * b * c ≤ a' * b' * c' := by
  rcases le_or_gt a 0 with h | _
  · have h1 : a * b * c ≤ 0 := by
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg hb0 hc0)
    exact h1.trans (mul_nonneg (mul_nonneg ha' (hb0.trans hb)) (hc0.trans hc))
  · exact mul_le_mul (mul_le_mul ha hb hb0 ha') hc hc0 (mul_nonneg ha' (hb0.trans hb))

/-- `C L ^ C ≤ max C 1 L ^ (max C 1)` for `L ≥ 1`, and the right side is nonnegative. -/
theorem corrector_small_aux_clog {C L : ℝ} (hL : 1 ≤ L) :
    C * L ^ C ≤ max C 1 * L ^ (max C 1) ∧ 0 ≤ max C 1 * L ^ (max C 1) := by
  have hL0 : 0 ≤ L := by linarith
  have hpos : 0 ≤ max C 1 * L ^ (max C 1) :=
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg hL0 _)
  refine ⟨?_, hpos⟩
  rcases le_or_gt C 0 with h | _
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hL0 _)).trans hpos
  · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))
      (Real.rpow_nonneg hL0 _) (le_trans zero_le_one (le_max_right _ _))

/-- The pointwise bound behind the envelope terms of the small corrector: a `C^Kd` bound
`ν * l * (C₀ * log N ^ C₀ * es * lamPow Kd * d)` with `0 ≤ d ≤ 1` and `es ≤ g0` bounds every
derivative of order at most `Kd` by `ν * l ^ 2 * (C * log N ^ C) * g0 * N ^ (1 + 6 * β * Kd)` with
`C = max C₀ 1`.
-/
theorem corrector_small_aux_env_pt (p : LayerParams) {f : R2 → ℝ} {ν C₀ es g0 d : ℝ}
    {l Kd : ℕ} (hl : 1 ≤ l)
    (hν0 : 0 ≤ ν) (hN1 : 1 ≤ p.N) (hlog1 : 1 ≤ Real.log p.N) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hcn : Analysis.cnorm Kd f ≤ ENNReal.ofReal
      (ν * l * (C₀ * Real.log p.N ^ C₀ * es * lamPow p Kd * d)))
    (hes0 : 0 ≤ es) (hes : es ≤ g0) (v : List (Fin 2)) (hv : v.length ≤ Kd) (y : R2) :
    |iteratedPartialDeriv v f y| ≤
      ν * (l : ℝ) ^ 2 * (max C₀ 1 * Real.log p.N ^ max C₀ 1) * g0 * p.N ^ (1 + 6 * p.β * Kd) := by
  have hNpos : 0 < p.N := by linarith
  have hg0 : 0 ≤ g0 := hes0.trans hes
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  obtain ⟨hCL, hCpos⟩ := corrector_small_aux_clog (C := C₀) hlog1
  have hlam0 : 0 ≤ lamPow p Kd := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hlam : lamPow p Kd * d ≤ p.N ^ (1 + 6 * p.β * Kd) := by
    refine (mul_le_of_le_one_right hlam0 hd1).trans ?_
    unfold lamPow
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hβ0 := p.β_pos
    nlinarith
  refine (abs_iteratedPartialDeriv_le_of_cnorm_le hcn v hv y).trans (max_le ?_ (by positivity))
  calc ν * l * (C₀ * Real.log p.N ^ C₀ * es * lamPow p Kd * d)
      = C₀ * Real.log p.N ^ C₀ * (ν * l) * (es * (lamPow p Kd * d)) := by ring
    _ ≤ max C₀ 1 * Real.log p.N ^ max C₀ 1 * (ν * (l : ℝ) ^ 2) * (g0 * p.N ^ (1 + 6 * p.β * Kd)) :=
        corrector_small_aux_mul3 hCL hCpos (by positivity) (mul_le_mul_of_nonneg_left hll hν0)
          (mul_nonneg hes0 (mul_nonneg hlam0 hd0)) (mul_le_mul hes hlam (mul_nonneg hlam0 hd0) hg0)
    _ = ν * (l : ℝ) ^ 2 * (max C₀ 1 * Real.log p.N ^ max C₀ 1) * g0 * p.N ^
        (1 + 6 * p.β * Kd) := by ring

/-- Above a threshold, the vorticity coefficients of piece `j ≥ 1` on harmonic `l ≥ 1` are smooth,
supported in the ball of radius `γ* ℓ`, with derivatives of order at most `Kd` bounded by
`ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6βKd)`. -/
private theorem corrector_small_aux_envOm (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q t) ∧
        tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((piece Pr p R Nprev j).om.g l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨Ns, hs⟩ := piece_smooth Pr β Cg
  refine ⟨max Ne Ns, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht l q hl
  have hNe : Ne ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := hs p hpβ hNs R K Nprev hG hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  refine ⟨hsm, ((hsp j hj l q).2.1).trans hball, ?_⟩
  intro v hv y _
  obtain ⟨-, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one p R t (hA t ht).1 hN1 j hj
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  exact corrector_small_aux_env_pt p hl hν0 hN1 hlog1 zero_le_one le_rfl
    (by simpa only [mul_one] using (hC₀ p hpβ hNe R K Nprev hG hH hA t ht l q).2) hes0
      (hes.trans_eq hes1) v hv y

/-- Arithmetic for the oscillatory bound: with `2 Kexp + 4` integrations by parts the bound beats
`N ^ (-Kexp)` times the size of the piece, above a threshold. -/
private theorem corrector_small_aux_arith (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) (Kexp et : ℕ)
    (Cg Qt V₁ C T : ℝ) (hQt : 0 ≤ Qt) (hV₁ : 0 ≤ V₁) (hC : 1 ≤ C) (hT : 0 < T) :
    ∃ N₀ : ℝ, ∀ (N γ CX ν G l β' : ℝ), β' = β → N₀ ≤ N → Real.exp 1 ≤ N →
      γ ≤ Real.log N ^ Cg → CX ≤ Real.log N ^ Cg → 0 ≤ γ → 0 ≤ CX → 0 ≤ ν → 0 ≤ G → 1 ≤ l →
      |N * l|⁻¹ ^ (2 * Kexp + 4) * (V₁ * ((2 ^ (2 * Kexp + 4 + 2) *
          (2 ^ (2 * Kexp + 4 + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ (2 * Kexp + 4) *
          (ν * l ^ 2 * (C * Real.log N ^ C) * G * N ^ (1 + 6 * β' * ((2 * Kexp + 4 : ℕ) : ℝ))))) ≤
        ν * G * N ^ (-(Kexp : ℝ)) / T := by
  set Kt : ℕ := 2 * Kexp + 4 with hKt
  set Q₁ : ℝ := 2 ^ (Kt + 1) * 3 * Qt * 2 ^ et with hQ₁
  set a₁ : ℝ := |Cg| * (1 + et)
  set W : ℝ := V₁ * (2 ^ (Kt + 2) * Q₁) ^ Kt * C with hW
  obtain ⟨N₀, hN₀⟩ := polylog_absorb (T * W) (a₁ * Kt + C) 2 (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N γ CX ν G l β' hβ' hN hNe hγ hCX hγ0 hCX0 hν hG hl
  rw [hβ']
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  set L := Real.log N
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hL0 : 0 ≤ L := by linarith
  have hLC : L ^ Cg ≤ L ^ |Cg| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
  have h1 : 2 * γ + CX ≤ 3 * L ^ |Cg| := by linarith
  have h2 : γ + CX ≤ 2 * L ^ |Cg| := by linarith
  have hQq : 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) ≤ Q₁ * L ^ a₁ := by
    have h3 : (γ + CX) ^ et ≤ (2 * L ^ |Cg|) ^ et := pow_le_pow_left₀ (by linarith) h2 et
    have h4 : (2 * L ^ |Cg|) ^ et = 2 ^ et * L ^ (|Cg| * et) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ |Cg|), ← Real.rpow_mul hL0]
    have h6 : L ^ a₁ = L ^ |Cg| * L ^ (|Cg| * et) := by cas
    calc 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et)
        ≤ 2 ^ (Kt + 1) * (3 * L ^ |Cg|) * (Qt * (2 * L ^ |Cg|) ^ et) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h3 hQt) (by positivity) (by positivity)
      _ = Q₁ * L ^ a₁ := by rw [h4, h6, hQ₁]; ring
  have hpowQ : (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt ≤
      (2 ^ (Kt + 2) * Q₁) ^ Kt * L ^ (a₁ * Kt) := by
    calc (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt
        ≤ (2 ^ (Kt + 2) * (Q₁ * L ^ a₁)) ^ Kt :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hQq (by positivity)) Kt
      _ = (2 ^ (Kt + 2) * Q₁) ^ Kt * (L ^ a₁) ^ Kt := by rw [← mul_pow]; ring
      _ = (2 ^ (Kt + 2) * Q₁) ^ Kt * L ^ (a₁ * Kt) := by
          rw [← Real.rpow_natCast (L ^ a₁), ← Real.rpow_mul hL0]
  have hl0 : 0 < l := by linarith
  have hNl : |N * l|⁻¹ ^ Kt ≤ (N ^ Kt)⁻¹ * (l ^ 2)⁻¹ := by
    rw [abs_of_pos (mul_pos hNpos hl0), mul_inv, mul_pow, inv_pow, inv_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl (by omega))
  have hexp : N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) * (N ^ Kt)⁻¹ ≤
      N ^ (-(Kexp : ℝ)) * (N ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast N Kt, ← Real.rpow_neg hNpos.le, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hKtR : ((Kt : ℕ) : ℝ) = 2 * Kexp + 4 := by rw [hKt]; push_cast; ring
    have hbK : β * Kexp ≤ Kexp / 80 := by nlinarith
    rw [hKtR]; nlinarith
  have hWL : W * L ^ (a₁ * Kt + C) ≤ N ^ (2 : ℝ) / T := by
    rw [le_div_iff₀ hT]
    have := hN₀ N hN
    linarith [this]
  have hA0 : 0 ≤ ν * l ^ 2 * (C * L ^ C) * G * N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) := by positivity
  calc |N * l|⁻¹ ^ Kt * (V₁ *
      ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt *
          (ν * l ^ 2 * (C * L ^ C) * G * N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)))))
      ≤ ((N ^ Kt)⁻¹ * (l ^ 2)⁻¹) * (V₁ * (((2 ^ (Kt + 2) * Q₁) ^ Kt * L ^ (a₁ * Kt)) *
          (ν * l ^ 2 * (C * L ^ C) * G * N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ))))) := by
        apply mul_le_mul hNl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowQ hA0) hV₁)
          (by positivity) (by positivity)
    _ = ν * G * (W * (L ^ (a₁ * Kt) * L ^ C)) * (N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) * (N ^ Kt)⁻¹) *
          ((l ^ 2)⁻¹ * l ^ 2) := by rw [hW]; ring
    _ = ν * G * (W * L ^ (a₁ * Kt + C)) * (N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) * (N ^ Kt)⁻¹) := by
        rw [inv_mul_cancel₀ (by positivity), mul_one, ← Real.rpow_add (by linarith)]
    _ ≤ ν * G * (N ^ (2 : ℝ) / T) * (N ^ (-(Kexp : ℝ)) * (N ^ (2 : ℝ))⁻¹) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hWL (by positivity)) hexp (by positivity)
            (by positivity)
    _ = ν * G * N ^ (-(Kexp : ℝ)) / T := by
        field_simp

/-- Generic oscillatory step: any family of coefficients with the derivative bounds of
`corrector_small_aux_envOm` has `|∫ E cos (phase)|` at most `ν growth θ_seed N ^ (-Kexp)/T` above a
threshold depending on `j`. -/
theorem corrector_small_aux_gterm (β Cg : ℝ) (Kexp : ℕ) (T : ℝ) (hT : 0 < T)
    (E : (p : LayerParams) → (κ : ℝ) → (B : Background) → RecipeKin κ p.M B → ℝ → ℕ →
      ℕ → Fin 2 → ℝ → R2 → ℝ)
    (hE : ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (E p κ B R Nprev j l q t) ∧
        tsupport (E p κ B R Nprev j l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (E p κ B R Nprev j l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd)) :
    ∃ Nthr : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ Nj : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, E p κ B R Nprev j l q t x * Real.cos (Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T ∧
        |∫ x, E p κ B R Nprev j l q t x * Real.sin (Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun j _ ↦ ⟨0, fun p hpβ _ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Qt, hQt, et, hsetup⟩ := exists_smooth_inv_gradSq (2 * Kexp + 4 + 1)
  obtain ⟨Ne, he⟩ := hE
  obtain ⟨Nph, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  have hV₁ : 0 ≤ volume.real (Metric.closedBall (0 : R2) 1) := measureReal_nonneg
  refine ⟨max Ne Nph, fun j hj ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := he (2 * Kexp + 4) j hj
  obtain ⟨N₀, hN₀⟩ := corrector_small_aux_arith β hβ0 hβ1 Kexp et Cg Qt _ C T hQt hV₁ hC1 hT
  refine ⟨N₀, ?_⟩
  intro p hpβ hpN hpN0 κ B R K Nprev hG hH hA t ht l q hl
  have hNe : Ne ≤ p.N := (le_max_left _ _).trans hpN
  have hNph : Nph ≤ p.N := (le_max_right _ _).trans hpN
  have hphase := hph p hpβ hNph R K Nprev hG hH t ht
  obtain ⟨hsm, hsupp, hbd⟩ := hC p hpβ hNe R K Nprev hG hH hA t ht l q hl
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hG0 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg hgr hΘ.le
  have hA0 : 0 ≤ B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
      p.N ^ (1 + 6 * p.β * ((2 * Kexp + 4 : ℕ) : ℝ)) := by positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : p.N * (l : ℝ) ≠ 0 := mul_ne_zero hNpos.ne' (by positivity)
  have hterm := corrector_small_aux_term (2 * Kexp + 4) hQt hsetup hphase hsm hsupp hA0 hbd hNl
    (Analysis.slotPhase q)
  have hγ0 : 0 ≤ p.gammaStar := zero_le_one.trans hphase.one_le_γ
  have hCX0 : 0 ≤ K.CX := hphase.CX_pos.le
  have hfin := hN₀ p.N p.gammaStar K.CX (B.nu κ p.N) (R.growth t * p.thetaSeed) l p.β
      hpβ hpN0 hG.N_ge
    hG.gammaStar hG.CX hγ0 hCX0 hν0 hG0 hl1
  unfold Pres2.phase
  exact ⟨hterm.1.trans hfin, hterm.2.trans hfin⟩

/-- For each piece `j ≥ 1` and harmonic `l ≥ 1`, `|∫ g cos (phase)|` of a vorticity coefficient
is at most `ν growth θ_seed N ^ (-Kexp)/T` above a threshold depending on `j`. -/
private theorem corrector_small_aux_cterm (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ)
    (T : ℝ) (hT : 0 < T) :
    ∃ Nthr : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ Nj : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, (piece Pr p R Nprev j).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
  obtain ⟨Nthr, h⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ (piece Pr p R Nprev j).om.g l q t)
      (corrector_small_aux_envOm Pr β Cg)
  refine ⟨Nthr, fun j hj ↦ ?_⟩
  obtain ⟨Nj, hNj⟩ := h j hj
  exact ⟨Nj, fun p hpβ hpN hpN0 κ B R K Nprev hG hH hA t ht l q hl ↦
    (hNj p hpβ hpN hpN0 R K Nprev hG hH hA t ht l q hl).1⟩

/-- Finitely many reals have a common upper bound. -/
theorem corrector_small_aux_unifN (f : ℕ → ℝ) (n : ℕ) : ∃ N₀ : ℝ, ∀ j ≤ n, f j ≤ N₀ :=
  ⟨∑ j ∈ Finset.range (n + 1), |f j|, fun j hj ↦ (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_range.mpr (by omega)))⟩

/-- A sum over `j < n`, `l ≤ L j` and `q : Fin 2` of terms at most `b` in absolute value, with
`L j ≤ 2 ^ m` and `n ≤ m + 1`, is at most `(m + 1) * ((2 ^ m + 1) * (2 * b))` in absolute value. -/
theorem abs_sum_modes_le {n m : ℕ} (L : ℕ → ℕ) (I : ℕ → ℕ → Fin 2 → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hI : ∀ j ∈ Finset.range n, ∀ l ∈ Finset.range (L j + 1), ∀ q, |I j l q| ≤ b)
    (hL : ∀ j ∈ Finset.range n, L j ≤ 2 ^ m) (hn : n ≤ m + 1) :
    |∑ j ∈ Finset.range n, ∑ l ∈ Finset.range (L j + 1), ∑ q : Fin 2, I j l q| ≤
      ((m : ℝ) + 1) * (((2 : ℝ) ^ m + 1) * (2 * b)) := by
  have hLb : ∀ j ∈ Finset.range n, ((L j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m + 1 := fun j hj ↦ by
    have : (L j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hL j hj
    push_cast; linarith
  calc |∑ j ∈ Finset.range n, ∑ l ∈ Finset.range (L j + 1), ∑ q : Fin 2, I j l q|
      ≤ ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range (L j + 1), ∑ q : Fin 2, |I j l q| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
            Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ j ∈ Finset.range n, ∑ _ ∈ Finset.range (L j + 1), ∑ _ : Fin 2, b :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun l hl ↦
          Finset.sum_le_sum fun q _ ↦ hI j hj l hl q
    _ = ∑ j ∈ Finset.range n, (((L j + 1 : ℕ) : ℝ) * (2 * b)) := by norm_num
    _ ≤ ∑ j ∈ Finset.range n, (((2 : ℝ) ^ m + 1) * (2 * b)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hLb j hj) (by positivity)
    _ = (n : ℝ) * (((2 : ℝ) ^ m + 1) * (2 * b)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (((2 : ℝ) ^ m + 1) * (2 * b)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

/-- The correction coefficient is tiny: above a threshold, `|c(t)| ≤ ν growth θ_seed N ^ (-Kexp)` on
the stage, for any `Kexp`. -/
theorem corrector_small_aux_c (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |corrCoeff Pr p R Nprev t| ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^
            (-(Kexp : ℝ)) := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set T : ℝ := ((Mβ : ℝ) + 1) * (((2 : ℝ) ^ Mβ + 1) * 2) with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨N1, hkey⟩ := corrector_small_aux_cterm Pr β Cg Kexp T hT
  obtain ⟨Ns, hs⟩ := piece_smooth Pr β Cg
  have hkey' : ∀ j : ℕ, ∃ Nj : ℝ, 1 ≤ j → ∀ (p : LayerParams), p.β = β → N1 ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, (piece Pr p R Nprev j).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨Nj, h⟩ := hkey j hj
      exact ⟨Nj, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Nj hNj using hkey'
  obtain ⟨N2, hN2⟩ := corrector_small_aux_unifN Nj (Mβ + 1)
  refine ⟨max N1 (max Ns N2), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN2' : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hM : p.M = Mβ := by simp [LayerParams.M, hMβ, hpβ]
  have hsm := hs p hpβ hNs R K Nprev hG hH
  have hintg : ∀ j (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc B.tIn B.τ,
      Integrable (fun x ↦ (piece Pr p R Nprev (j + 1)).om.g l q τ x *
        Real.cos (Pres2.phase R.X p.N l q τ x)) volume := by
    intro j l q τ hτ
    obtain ⟨-, ⟨hs1, hcs⟩, -⟩ := hsm (j + 1) (Nat.succ_pos j) τ hτ l q
    have hXc : Continuous (R.X τ) := (differentiable_X R τ).continuous
    refine Continuous.integrable_of_hasCompactSupport (hs1.continuous.mul ?_) hcs.mul_right
    exact Real.continuous_cos.comp ((continuous_const.mul hXc).add continuous_const)
  have heq : corrCoeff Pr p R Nprev t =
      -(∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        ∫ x, (piece Pr p R Nprev (j + 1)).om.g l q t x *
          Real.cos (Pres2.phase R.X p.N l q t x)) := by
    unfold corrCoeff
    congr 1
    have h1 : (fun x ↦ omegaPieces Pr p R Nprev t x) = fun x ↦ ∑ j ∈ Finset.range p.M,
        ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
          (piece Pr p R Nprev (j + 1)).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x) := by
      funext x
      unfold omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t x = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
      rfl
    rw [show (∫ x, omegaPieces Pr p R Nprev t x) = ∫ x,
        (fun x ↦ omegaPieces Pr p R Nprev t x) x from rfl, h1]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ ?_]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact integral_finsetSum _ fun q _ ↦ hintg j l q t ht
      · exact integrable_finsetSum _ fun q _ ↦ hintg j l q t ht
    · exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hintg j l q t ht
  rw [heq, abs_neg]
  set Xb : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ))
  obtain ⟨hNpos, -, hν0, -⟩ := env_basic_pos p R hG hA 1 t ht
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
  have hterm : ∀ j ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
      ∀ q : Fin 2,
      |∫ x, (piece Pr p R Nprev (j + 1)).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x)| ≤
        Xb / T := by
    intro j hj l _ q
    have hjM : j + 1 ≤ Mβ + 1 := by have := Finset.mem_range.mp hj; omega
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · obtain ⟨-, -, -, -, -, hb, -, -⟩ := piece_bands Pr p R Nprev (j + 1) (by omega)
      have :
          (fun x ↦ (piece Pr p R Nprev (j + 1)).om.g 0 q t x *
            Real.cos (Pres2.phase R.X p.N 0 q t x)) =
          fun _ ↦ 0 := by funext x; rw [hb q t]; simp
      rw [this, integral_zero, abs_zero]; positivity
    · exact hNj (j + 1) (by omega) p hpβ hN1 ((hN2 (j + 1) hjM).trans hN2') R K Nprev hG hH
          hA t ht l q hlpos
  refine (abs_sum_modes_le (n := p.M) (m := Mβ) (fun j ↦ (piece Pr p R Nprev (j + 1)).om.L)
    (fun j l q ↦ ∫ x, (piece Pr p R Nprev (j + 1)).om.g l q t x *
      Real.cos (Pres2.phase R.X p.N l q t x))
    (by positivity) hterm (fun j hj ↦ (piece_bands Pr p R Nprev (j + 1) (by omega)).2.1.trans
      (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hj; omega)))
        (by omega)).trans
    (le_of_eq ?_)
  rw [hTdef]; field_simp

/-- `LmodeOm` written with the transport of the phase by the degree `M` Taylor polynomial of the
background velocity made explicit. -/
private theorem corrector_small_aux_lmode {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (l : ℕ)
    (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) (hX : DifferentiableAt ℝ (R.X t) x) :
    LmodeOm R N l q hθ hω t x =
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Pres2.phase R.X N l q t x)
      - advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x)
      + κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x)
      - hω x * ((N * l) * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x) := by
  have hph : HasFDerivAt (fun y ↦ Real.cos (Pres2.phase R.X N l q t y))
      (-(Real.sin (Pres2.phase R.X N l q t x)) • ((N * l) • fderiv ℝ (R.X t) x)) x := by
    unfold Pres2.phase
    exact ((hX.hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).cos
  have hpd : ∀ i, pd i (fun y ↦ Real.cos (Pres2.phase R.X N l q t y)) x =
      -(Real.sin (Pres2.phase R.X N l q t x)) * ((N * l) * pd i (R.X t) x) := by
    intro i
    unfold pd
    rw [hph.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  unfold LmodeOm advect
  rw [hpd 0, hpd 1]
  simp only [Fin.sum_univ_two]
  ring

/-- `LmodeOm` vanishes on zero coefficients. -/
theorem corrector_small_aux_lm0 {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (l : ℕ)
    (q : Fin 2) (t : ℝ) (x : R2) :
    LmodeOm R N l q (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) t x = 0 := by
  unfold LmodeOm advect pd
  simp

/-- The integral of `LmodeOm` splits into the integrals of its four terms, each multiplied by the
sine or cosine of the phase, when those terms are continuous and compactly supported. -/
theorem corrector_small_aux_lmInt {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (l : ℕ)
    (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (hX : Differentiable ℝ (R.X t))
    (ha : Continuous (fun y ↦ hω y * ((N * l) * ∑ i : Fin 2, B.PMU M t y i * pd i (R.X t) y)) ∧
      HasCompactSupport (fun y ↦ hω y * ((N * l) * ∑ i : Fin 2, B.PMU M t y i * pd i (R.X t) y)))
    (hb : Continuous (advect (B.PMU 1 t) hω) ∧ HasCompactSupport (advect (B.PMU 1 t) hω))
    (hc : Continuous (fun y ↦ κ * ((l : ℝ) * (R.xi N t) 0) * hθ y) ∧
      HasCompactSupport (fun y ↦ κ * ((l : ℝ) * (R.xi N t) 0) * hθ y))
    (hd : Continuous (fun y ↦ hω y * ((N * l) * R.RX t y)) ∧
      HasCompactSupport (fun y ↦ hω y * ((N * l) * R.RX t y))) :
    Integrable (fun x ↦ LmodeOm R N l q hθ hω t x) volume ∧
    |∫ x, LmodeOm R N l q hθ hω t x| ≤
      |∫ x, hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Pres2.phase R.X N l q t x)| +
      |∫ x, advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x)| +
      |∫ x, κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x)| +
      |∫ x, hω x * ((N * l) * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x)| := by
  have hXc : Continuous (R.X t) := hX.continuous
  have hphc : Continuous (fun x ↦ Pres2.phase R.X N l q t x) := by
    unfold Pres2.phase; exact (continuous_const.mul hXc).add continuous_const
  have hsin : Continuous fun x ↦ Real.sin (Pres2.phase R.X N l q t x) :=
    Real.continuous_sin.comp hphc
  have hcos : Continuous fun x ↦ Real.cos (Pres2.phase R.X N l q t x) :=
    Real.continuous_cos.comp hphc
  have iA : Integrable (fun x ↦ hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
      Real.sin (Pres2.phase R.X N l q t x)) volume :=
    (ha.1.mul hsin).integrable_of_hasCompactSupport ha.2.mul_right
  have iB : Integrable (fun x ↦
      advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x)) volume :=
    (hb.1.mul hcos).integrable_of_hasCompactSupport hb.2.mul_right
  have iC : Integrable (fun x ↦
      κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x))
      volume :=
    (hc.1.mul hcos).integrable_of_hasCompactSupport hc.2.mul_right
  have iD : Integrable (fun x ↦
      hω x * ((N * l) * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x)) volume :=
    (hd.1.mul hsin).integrable_of_hasCompactSupport hd.2.mul_right
  have e : (fun x ↦ LmodeOm R N l q hθ hω t x) = fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x) +
      κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x) -
      hω x * ((N * l) * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x) := by
    funext x
    exact corrector_small_aux_lmode R N l q hθ hω t x (hX x)
  rw [e]
  have iAB : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x)) volume := iA.sub iB
  have iABC : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x) +
      κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x))
        volume := iAB.add iC
  have iABCD : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Pres2.phase R.X N l q t x) +
      κ * ((l : ℝ) * (R.xi N t) 0) * hθ x * Real.cos (Pres2.phase R.X N l q t x) -
      hω x * ((N * l) * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x)) volume := iABC.sub iD
  refine ⟨iABCD, ?_⟩
  rw [integral_sub iABC iD, integral_add iAB iC, integral_sub iA iB]
  have h4 : ∀ a b c d : ℝ, |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc |a - b + c - d| ≤ |a - b + c| + |d| := abs_sub _ _
      _ ≤ |a - b| + |c| + |d| := by gcongr; exact abs_add_le _ _
      _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_sub _ _
  exact h4 _ _ _ _

/-- The phase is jointly `C¹` in time and space on the stage. -/
theorem corrector_small_aux_Xjoint {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (hB : B.WellFormed) :
    ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
  have hJ : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hB.tIn_lt
  have hsol := R.phase.solves
  have hdiff : DifferentiableOn ℝ R.Xt (Icc B.tIn B.τ) :=
    fun t ht ↦ (hsol t ht).differentiableWithinAt
  have hder : ∀ t ∈ Icc B.tIn B.τ,
      derivWithin R.Xt (Icc B.tIn B.τ) t = Analysis.truncField M M B.U t (R.Xt t) :=
    fun t ht ↦ (hsol t ht).derivWithin (hJ t ht)
  have hfc := Analysis.D3_2_field_continuous M M B.U (Icc B.tIn B.τ)
    (by simpa using phase_exists_aux3 B hB M)
  have hcont : ContinuousOn (derivWithin R.Xt (Icc B.tIn B.τ)) (Icc B.tIn B.τ) := by
    have h2 := hfc.comp (continuousOn_id.prodMk hdiff.continuousOn)
      (fun t ht ↦ Set.mk_mem_prod ht (mem_univ (R.Xt t)))
    exact h2.congr fun t ht ↦ by simp only [Function.comp_apply, id]; exact hder t ht
  have hXt : ContDiffOn ℝ 1 R.Xt (Icc B.tIn B.τ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_derivWithin hJ]
    exact ⟨hdiff, fun h ↦ absurd h WithTop.zero_ne_top, contDiffOn_zero.2 hcont⟩
  have hcoord : ∀ ij, ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ R.Xt z.1 ij) (Icc B.tIn B.τ ×ˢ univ) :=
    fun ij ↦
    (contDiffOn_pi.1 hXt ij).comp contDiffOn_fst (fun z hz ↦ hz.1)
  have h0 : ContDiff ℝ 1 (fun z : ℝ × R2 ↦ z.2 0) := (Analysis.contDiff_coord 0).comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun z : ℝ × R2 ↦ z.2 1) := (Analysis.contDiff_coord 1).comp contDiff_snd
  unfold RecipeKin.X Analysis.Poly.eval
  refine ContDiffOn.sum fun ij _ ↦ ?_
  exact (((hcoord ij).mul (h0.pow _).contDiffOn).mul (h1.pow _).contDiffOn).div_const _

/-- Above a threshold, the vorticity coefficients of the error `Ftilde j` on harmonic `l ≥ 1` are
smooth, supported in the ball of radius `γ* ℓ`, with the derivative bounds of
`corrector_small_aux_envOm`. -/
theorem corrector_small_aux_envFt (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((Ftilde Pr p R Nprev j).om.g l q t) ∧
        tsupport ((Ftilde Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((Ftilde Pr p R Nprev j).om.g l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := exists_srcBoundAt Pr β Cg
  obtain ⟨Ns, hs⟩ := piece_smooth Pr β Cg
  refine ⟨max Ne Ns, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht l q hl
  have hNe : Ne ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨-, -, -, ⟨hsm, -⟩⟩ := hs p hpβ hNs R K Nprev hG hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  refine ⟨hsm, ((hsp j hj l q).2.2.2).trans hball, ?_⟩
  intro v hv y _
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one p R t (hA t ht).1 hN1 j hj
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  exact corrector_small_aux_env_pt p hl hν0 hN1 hlog1 (Real.rpow_nonneg hNpos.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by have := p.β_pos; linarith))
    (hC₀ p hpβ hNe R K Nprev hG hH hA t ht l q).2 hes0 (hes.trans_eq hes1) v hv y

/-- The Taylor polynomial of degree `M` of each velocity component is smooth with bounded
derivatives on the ball of radius 2, from the Taylor bounds of the velocity. -/
theorem corrector_small_aux_envA_PMU {B : Background} {P : ℝ} (hP1 : 1 ≤ P) (M m0 : ℕ)
    (hU : ∀ t ∈ Icc B.tIn B.τ, ∀ (i : Fin 2), ∀ k ≤ m0 + 2 + (M + 1) * (2 * M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x i) ≤
        ENNReal.ofReal (P ^ (k + 1)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ B.PMU M t y i) ∧
    ∀ (v : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
      |iteratedPartialDeriv v (fun y ↦ B.PMU M t y i) x| ≤
        ((M : ℝ) + 1) ^ 2 * (P ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) := by
  set G := Analysis.jet M (fun z ↦ B.U t z i) with hGdef
  have hPMU : (fun y ↦ B.PMU M t y i) = Analysis.Poly.eval G := by
    rw [hGdef, Analysis.D3_1_eval_jet]
    funext y
    change Analysis.taylorTruncVec M (B.U t) y i = _
    fin_cases i <;> simp [Analysis.taylorTruncVec]
  obtain ⟨hs, -⟩ := poly_eval_high_deriv_eq_zero G
  rw [hPMU]
  refine ⟨hs, fun v x hx ↦ ?_⟩
  refine abs_deriv_poly_le G (P ^ (M + 1)) (by positivity) (fun ij ↦ ?_) v x hx
  change |Analysis.mixedPartial ij.val.1 ij.val.2 (fun z ↦ B.U t z i) 0| ≤ P ^ (M + 1)
  have hab : (ij.val.1 : ℕ) + ij.val.2 ≤ M := ij.property
  unfold Analysis.mixedPartial
  set w := List.replicate (ij.val.1 : ℕ) (0 : Fin 2) ++ List.replicate (ij.val.2 : ℕ) 1 with hw
  have hwl : w.length = (ij.val.1 : ℕ) + ij.val.2 := by simp [hw]
  have h1 := hU t ht i w.length (by rw [hwl]; nlinarith)
  have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) h1 w le_rfl 0
    (Metric.mem_ball_self (by norm_num))
  exact h2.trans (pow_le_pow_right₀ hP1 (by rw [hwl]; omega))

/-- For smooth fields `U i` with derivatives at most `KU` on the ball of radius 2, `c Σᵢ Uᵢ ∂ᵢX` is
smooth with derivative bounds on the ball of radius `3ℓ'/2`. -/
private theorem corrector_small_aux_envA_h (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hP : PhaseHyp X M γ CX ℓ')
    (U : Fin 2 → R2 → ℝ) (KU : ℝ) (hUs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (U i))
    (hUb : ∀ (i : Fin 2) (v : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
      |iteratedPartialDeriv v (U i) x| ≤ KU)
    (c : ℝ) (Kd : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c * ∑ i : Fin 2, U i y * pd i X y) ∧
    ∀ w : List (Fin 2), w.length ≤ Kd → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w (fun y ↦ c * ∑ i : Fin 2, U i y * pd i X y) y| ≤
        |c| * (2 * (2 ^ Kd * KU * (2 * γ + CX))) := by
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' hP
  have hℓ := hP.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hP.ℓ'_le.trans (min_le_left _ _)
  set S := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hS2 : S ⊆ Metric.ball (0 : R2) (2 * ℓ') := Metric.ball_subset_ball (by linarith)
  have hSn : ∀ y ∈ S, ‖y‖ ≤ 2 := fun y hy ↦ by
    have := mem_ball_zero_iff.mp hy; linarith
  have hpds : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pd i X) := fun i ↦ contDiff_top_iteratedPartialDeriv hXs [i]
  have hpdb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kd → ∀ y ∈ S,
      |iteratedPartialDeriv v (pd i X) y| ≤ 2 * γ + CX := by
    intro i v _ y hy
    rw [iteratedPartialDeriv_pd i X v]
    exact hXb (v ++ [i]) (by simp) y (hS2 hy)
  have hprod : ∀ i, ∀ w : List (Fin 2), w.length ≤ Kd → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun y ↦ U i y * pd i X y) y| ≤ 2 ^ Kd * KU * (2 * γ + CX) := fun i ↦
    abs_iteratedPartialDeriv_mul_le S Kd (U i) (pd i X) KU (2 * γ + CX) (hUs i) (hpds i)
      (fun v _ y hy ↦ hUb i v y (hSn y hy)) (hpdb i)
  have hps : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ U i y * pd i X y) := fun i ↦ (hUs i).mul (hpds i)
  have hfun : (fun y ↦ c * ∑ i : Fin 2, U i y * pd i X y) =
      fun y ↦ c * (U 0 y * pd 0 X y + U 1 y * pd 1 X y) := by norm_num
  rw [hfun]
  refine ⟨contDiff_const.mul ((hps 0).add (hps 1)), fun w hw y hy ↦ ?_⟩
  rw [Analysis.iterPartial_const_mul,
      Analysis.iterPartial_add ((hps 0).of_le (by exact_mod_cast le_top))
    ((hps 1).of_le (by exact_mod_cast le_top)) w le_rfl, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |iteratedPartialDeriv w (fun y ↦ U 0 y * pd 0 X y) y +
        iteratedPartialDeriv w (fun y ↦ U 1 y * pd 1 X y) y|
      ≤ |iteratedPartialDeriv w (fun y ↦ U 0 y * pd 0 X y) y| +
        |iteratedPartialDeriv w (fun y ↦ U 1 y * pd 1 X y) y| :=
        abs_add_le _ _
    _ ≤ 2 ^ Kd * KU * (2 * γ + CX) + 2 ^ Kd * KU * (2 * γ + CX) :=
      add_le_add (hprod 0 w hw y hy) (hprod 1 w hw y hy)
    _ = 2 * (2 ^ Kd * KU * (2 * γ + CX)) := by ring

/-- Arithmetic for `corrector_small_aux_envA`: the constants of the transport term collect into
`C (log N) ^ C`. -/
theorem corrector_small_aux_envA_arith (Kd M : ℕ)
    (N L β ν l g P γ CX Cg C₀ C₁ KM KU es GT lam r D C : ℝ)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hβ : 0 < β) (hν : 0 ≤ ν) (hl : 1 ≤ l) (hg1 : 1 ≤ g) (hP1 : 1 ≤ P)
    (hPg : P ≤ g) (hγg : γ ≤ g) (hCXg : CX ≤ g) (hKM : 0 ≤ KM)
    (hes0 : 0 ≤ es) (hes : es ≤ GT) (hlam : lam = N ^ (2 * β * Kd))
    (hgpow : ∀ k : ℕ, g ^ k ≤ L ^ (|Cg| * k)) (hC₁ : C₁ = max C₀ 1)
    (hr : r = ν * l * (C₀ * L ^ C₀ * es * lam)) (hKU : KU = KM * P ^ (M + 1))
    (hD : D = 2 ^ (2 * Kd + 3) * C₁ * KM) (hC : C = D + |Cg| * ((M : ℝ) + 2) + C₁) :
    2 ^ Kd * max r 0 * (|N * l| * (2 * (2 ^ Kd * KU * (2 * γ + CX)))) ≤
      ν * l ^ 2 * (C * L ^ C) * GT * N ^ (1 + 6 * β * Kd) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hC0C1 : C₀ ≤ C₁ := by rw [hC₁]; exact le_max_left _ _
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hGT0 : 0 ≤ GT := hes0.trans hes
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact Real.rpow_nonneg hN0.le _
  have hLC₁ : 0 ≤ L ^ C₁ := Real.rpow_nonneg hL0 _
  have hLe0 : 0 ≤ L ^ (|Cg| * ((M : ℝ) + 2)) := Real.rpow_nonneg hL0 _
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hKU0 : 0 ≤ KU := by rw [hKU]; positivity
  have hCgM : 0 ≤ |Cg| * ((M : ℝ) + 2) := by positivity
  have hDC : D ≤ C := by rw [hC]; linarith
  have hC0 : 0 ≤ C := hD0.trans hDC
  have heC : |Cg| * ((M : ℝ) + 2) + C₁ ≤ C := by rw [hC]; linarith
  have hC01 : C₀ * L ^ C₀ ≤ C₁ * L ^ C₁ := by
    rcases le_or_gt C₀ 0 with hc | _
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hL0 _)).trans
          (mul_nonneg hC₁0 hLC₁)
    · exact mul_le_mul hC0C1 (Real.rpow_le_rpow_of_exponent_le hL1 hC0C1)
          (Real.rpow_nonneg hL0 _) hC₁0
  have hAg : max r 0 ≤ ν * l * (C₁ * L ^ C₁ * GT * lam) := by
    refine max_le ?_ (by positivity)
    rw [hr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc C₀ * L ^ C₀ * es * lam ≤ C₁ * L ^ C₁ * es * lam :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC01 hes0) hlam0
      _ ≤ C₁ * L ^ C₁ * GT * lam :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes (mul_nonneg hC₁0 hLC₁)) hlam0
  -- If `2 γ + CX < 0`, the left side is nonpositive and the right side nonnegative.
  rcases le_or_gt 0 (2 * γ + CX) with hγX | hγX
  swap
  · have hlhs : 2 ^ Kd * max r 0 * (|N * l| * (2 * (2 ^ Kd * KU * (2 * γ + CX)))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (mul_nonpos_of_nonneg_of_nonpos
          zero_le_two (mul_nonpos_of_nonneg_of_nonpos (by positivity) hγX.le)))
    refine hlhs.trans (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν (sq_nonneg l))
      (mul_nonneg hC0 (Real.rpow_nonneg hL0 _))) hGT0) (Real.rpow_nonneg hN0.le _))
  have hNl : |N * l| = N * l := abs_of_nonneg (by positivity)
  have hPg' : P ^ (M + 1) ≤ g ^ (M + 1) := pow_le_pow_left₀ (by linarith) hPg _
  have h3g : 2 * γ + CX ≤ 3 * g := by linarith
  have h1 : KU * (2 * γ + CX) ≤ KM * (3 * g ^ (M + 2)) := by
    rw [hKU, pow_succ _ (M + 1)]
    calc KM * P ^ (M + 1) * (2 * γ + CX) ≤ KM * g ^ (M + 1) * (3 * g) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPg' hKM) h3g hγX (by positivity)
      _ = KM * (3 * (g ^ (M + 1) * g)) := by ring
  have h2 : g ^ (M + 2) ≤ L ^ (|Cg| * ((M : ℝ) + 2)) := by grind
  have hLe : L ^ (|Cg| * ((M : ℝ) + 2)) * L ^ C₁ ≤ L ^ C := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 heC
  have h32 : (3 : ℝ) * 2 ^ (2 * Kd + 1) ≤ 2 ^ (2 * Kd + 3) := by
    rw [show (2 : ℝ) ^ (2 * Kd + 3) = 4 * 2 ^ (2 * Kd + 1) by ring]
    have := pow_pos (two_pos : (0 : ℝ) < 2) (2 * Kd + 1)
    linarith
  have hconst : 2 ^ (2 * Kd + 1) * C₁ * KU * (2 * γ + CX) * L ^ C₁ ≤ C * L ^ C := by
    calc 2 ^ (2 * Kd + 1) * C₁ * KU * (2 * γ + CX) * L ^ C₁
        = 2 ^ (2 * Kd + 1) * C₁ * (KU * (2 * γ + CX)) * L ^ C₁ := by ring
      _ ≤ 2 ^ (2 * Kd + 1) * C₁ * (KM * (3 * g ^ (M + 2))) * L ^ C₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hLC₁
      _ = (3 * 2 ^ (2 * Kd + 1)) * (C₁ * KM) * (g ^ (M + 2) * L ^ C₁) := by ring
      _ ≤ 2 ^ (2 * Kd + 3) * (C₁ * KM) * (L ^ (|Cg| * ((M : ℝ) + 2)) * L ^ C₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h32 (mul_nonneg hC₁0 hKM))
            (mul_le_mul_of_nonneg_right h2 hLC₁) (mul_nonneg (pow_nonneg hg0 _) hLC₁)
              (by positivity)
      _ = D * (L ^ (|Cg| * ((M : ℝ) + 2)) * L ^ C₁) := by rw [hD]; ring
      _ ≤ C * L ^ C := mul_le_mul hDC hLe (mul_nonneg hLe0 hLC₁) hC0
  have hNpow : lam * N ≤ N ^ (1 + 6 * β * Kd) := by
    rw [hlam, ← Real.rpow_add_one hN0.ne']
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : 0 ≤ β * Kd := mul_nonneg hβ.le (Nat.cast_nonneg _)
    linarith
  have hB0 : 0 ≤ |N * l| * (2 * (2 ^ Kd * KU * (2 * γ + CX))) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (mul_nonneg (by positivity) hγX))
  calc 2 ^ Kd * max r 0 * (|N * l| * (2 * (2 ^ Kd * KU * (2 * γ + CX))))
      ≤ 2 ^ Kd * (ν * l * (C₁ * L ^ C₁ * GT * lam)) *
        (|N * l| * (2 * (2 ^ Kd * KU * (2 * γ + CX)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAg (by positivity)) hB0
    _ = ν * l ^ 2 * GT * ((2 ^ (2 * Kd + 1) * C₁ * KU * (2 * γ + CX) * L ^ C₁) * (lam * N)) := by
        cas
    _ ≤ ν * l ^ 2 * GT * ((C * L ^ C) * N ^ (1 + 6 * β * Kd)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hconst hNpow (mul_nonneg hlam0 hN0.le)
          (mul_nonneg hC0 (Real.rpow_nonneg hL0 _))) (by positivity)
    _ = ν * l ^ 2 * (C * L ^ C) * GT * N ^ (1 + 6 * β * Kd) := by ring

/-- Above a threshold, the transport term `g N l Σᵢ (jet_M U)ᵢ ∂ᵢX` of the vorticity coefficients of
piece `j` satisfies the derivative bounds needed by the oscillatory integral bound. -/
theorem corrector_small_aux_envA (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (piece Pr p R Nprev j).om.g l q t y *
            ((p.N * l) * ∑ i : Fin 2, B.PMU p.M t y i * pd i (R.X t) y)) ∧
        tsupport (fun y ↦ (piece Pr p R Nprev j).om.g l q t y *
            ((p.N * l) * ∑ i : Fin 2, B.PMU p.M t y i * pd i (R.X t) y)) ⊆ Metric.ball (0 :
              R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (fun y ↦ (piece Pr p R Nprev j).om.g l q t y *
            ((p.N * l) * ∑ i : Fin 2, B.PMU p.M t y i * pd i (R.X t) y)) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun Kd j _ ↦ ⟨1, le_rfl, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨N3, hN3⟩ := piece_smooth Pr β Cg
  refine ⟨max N1 (max N2 N3), fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hN2 Kd j hj
  set C₁ : ℝ := max C₀ 1 with hC₁
  set KM : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKM
  set D : ℝ := 2 ^ (2 * Kd + 3) * C₁ * KM with hD
  set C : ℝ := D + |Cg| * ((Mβ : ℝ) + 2) + C₁ with hC
  clear_value C₁ KM D C
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  have hC1 : 1 ≤ C := by
    have h1 : 0 ≤ |Cg| * ((Mβ : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * Kd + 3) * C₁ * KM := by positivity
    rw [hC, hD]; linarith
  refine ⟨C, hC1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht l q hl
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := (gauge_basic_bounds p hG).2.2.2
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := by
    intro k
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
        (by nlinarith [le_abs_self Cg, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hP : PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hN1 p hpβ hpN1 R K Nprev hG hH t ht
  have hP1 := K.P_one
  have hgs : ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q t) :=
    ((hN3 p hpβ hpN3 R K Nprev hG hH j hj t ht l q).2.1).1
  have hgsupp : tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    (((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).1 j hj l q).2.1).trans
      (layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).2
  have hEnv := (hC₀ p hpβ hpN2 R K Nprev hG hH hA t ht l q).2
  set r : ℝ := B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p Kd) with hr
  clear_value r
  have hgb : ∀ v : List (Fin 2), v.length ≤ Kd →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v ((piece Pr p R Nprev j).om.g l q t) y| ≤ max r 0 :=
    fun v hv y _ ↦ abs_iteratedPartialDeriv_le_of_cnorm_le hEnv v hv y
  have hTU := fun i ↦ corrector_small_aux_envA_PMU hP1 p.M p.m0 hH.taylorU t ht i
  set KU : ℝ := ((p.M : ℝ) + 1) ^ 2 *
      (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M)
    with hKU
  clear_value KU
  obtain ⟨hhs, hhb⟩ := corrector_small_aux_envA_h (R.X t) p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) hP
    (fun i y ↦ B.PMU p.M t y i) KU (fun i ↦ (hTU i).1) (fun i v x hx ↦
      ((hTU i).2 v x hx).trans_eq hKU.symm)
    (p.N * l) Kd
  refine ⟨hgs.mul hhs, tsupport_mul_subset_left.trans hgsupp, fun v hv y hy ↦ ?_⟩
  have hE :=
    abs_iteratedPartialDeriv_mul_le (Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell))) Kd
    ((piece Pr p R Nprev j).om.g l q t) (fun y ↦ (p.N * l) * ∑ i : Fin 2,
      B.PMU p.M t y i * pd i (R.X t) y)
    (max r 0) (|p.N * l| * (2 * (2 ^ Kd * KU * (2 * p.gammaStar + K.CX)))) hgs hhs hgb hhb v hv y hy
  refine hE.trans ?_
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hgr0 : 0 ≤ R.growth t := (hA t ht).1
  obtain ⟨hes0, hes1⟩ := envScale_le_envScale_one p R t hgr0 hN1' j hj
  have hes1' : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; simp
  rw [hes1'] at hes1
  have hKU' : KU = KM * K.P ^ (Mβ + 1) := by rw [hKU, hKM, hpM]; ring
  exact corrector_small_aux_envA_arith Kd Mβ p.N (Real.log p.N) p.β (B.nu κ p.N) l (p.gauge Cg) K.P
    p.gammaStar K.CX Cg C₀ C₁ KM KU (envScale p R j t) (R.growth t * p.thetaSeed)
      (lamPow p Kd) r D C
    hN1' hlog1 p.β_pos hν0 hl1 hg1 hP1 hG.P hG.gammaStar hG.CX
      hKM0 hes0 hes1 rfl
    hgpow hC₁ hr hKU' hD hC

end Layer
end BoussinesqBlowup
