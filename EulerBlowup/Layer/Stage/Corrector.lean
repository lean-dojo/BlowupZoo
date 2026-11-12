/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.Force.Targets
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Stage.Corrector.Coefficient

/-!
# The corrector coefficient is small

The coefficient `corrCoeffN` and its time derivative are at most `N ^ (-Kexp)` times the size of
the layer at every time of the stage, for any `Kexp` (`corrector_small_N`). The time derivative of
the total vorticity of piece `j` is its source plus the vorticity layer operator summed over modes
(`corrector_small_N_s_for_2_aux_deriv`). Each term of the envelopes (the force, the `RX` term, the
advection, the insertion force, the phase transport, the coupling and the stretching) has
derivatives small enough for non-stationary phase, which bounds the time derivative
(`corrector_small_N_s_for_2_aux_dj`, `corrector_small_N_s_for_2_aux_cprime`). The definitions of
`omegaPiecesR` and `corrCoeffN` and the bound on the coefficient itself are in
`EulerBlowup.Layer.Stage.Corrector.Coefficient`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer (seedMode)
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Piece 0 is zero, piece 1 is the main piece, and piece `j + 1` is the Duhamel integral of minus
the force of piece `j`. -/
private theorem corrector_small_N_s_for_2_aux_succ (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    piece Pr p R Nprev 0 = Layer.Pres2.zero ∧ piece Pr p R Nprev 1 = mainPiece Pr p R Nprev ∧
      ∀ j, 1 ≤ j → piece Pr p R Nprev (j + 1) =
        duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev j)) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [piece, pieceFam]
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    simp [piece, pieceFam, Ftilde, Def46r.nextPiece, hj0]

/-- Time derivative of the realized vorticity of piece `j`: its source plus the vorticity layer
operator summed over modes. -/
private theorem corrector_small_N_s_for_2_aux_deriv (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → FirstOrderHypRing R p.N →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun τ ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) τ x)
          ((if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)
          (Icc B.tIn B.τ) t := by
  intro p hβ κ g B R K Nprev hH hL43 j hj t ht x
  have hJs := piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hH
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  rcases Nat.lt_or_ge 1 j with hj2 | hj1
  · obtain ⟨J₀, rfl⟩ : ∃ J₀, j = J₀ + 1 := ⟨j - 1, by omega⟩
    have hJ₀ : 1 ≤ J₀ := by omega
    obtain ⟨H, hHdef⟩ : ∃ H : Layer.Pres2, H = Layer.Pres2.neg (Ftilde Pr p R Nprev J₀) := ⟨_, rfl⟩
    have hpiece : piece Pr p R Nprev (J₀ + 1) = duhamel R p.N H := by
      rw [hHdef]; exact (corrector_small_N_s_for_2_aux_succ Pr p R Nprev).2.2 J₀ hJ₀
    have hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
      intro l q
      obtain ⟨-, -, hjθ, hjω⟩ := hJs J₀ hJ₀ l q
      rw [hHdef]
      constructor
      · by_cases hl : l ≤ (Ftilde Pr p R Nprev J₀).th.L
        · have e : (fun z : ℝ × R2 ↦
              (Layer.Pres2.neg (Ftilde Pr p R Nprev J₀)).th.coef l q z.1 z.2) =
              fun z ↦ -((Ftilde Pr p R Nprev J₀).th.g l q z.1 z.2) := by
            funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact hjθ.neg
        · have e : (fun z : ℝ × R2 ↦
              (Layer.Pres2.neg (Ftilde Pr p R Nprev J₀)).th.coef l q z.1 z.2) =
              fun _ ↦ 0 := by
            funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact contDiffOn_const
      · by_cases hl : l ≤ (Ftilde Pr p R Nprev J₀).om.L
        · have e : (fun z : ℝ × R2 ↦
              (Layer.Pres2.neg (Ftilde Pr p R Nprev J₀)).om.coef l q z.1 z.2) =
              fun z ↦ -((Ftilde Pr p R Nprev J₀).om.g l q z.1 z.2) := by
            funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact hjω.neg
        · have e : (fun z : ℝ × R2 ↦
              (Layer.Pres2.neg (Ftilde Pr p R Nprev J₀)).om.coef l q z.1 z.2) =
              fun _ ↦ 0 := by
            funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact contDiffOn_const
    have h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0 := by
      intro q s _
      obtain ⟨-, -, -, -, -, -, hb1, hb2⟩ := piece_bands_ring Pr p R Nprev J₀ hJ₀
      rw [hHdef]
      constructor
      · funext y
        rcases Analysis.coef_eq_g_or_eq_zero (Layer.Pres2.neg (Ftilde Pr p R Nprev J₀)).th 0
            q s with hc | hc
        · rw [hc]; simp [Layer.Pres2.neg, Analysis.Pres.neg, hb1 q s]
        · rw [hc]; rfl
      · funext y
        rcases Analysis.coef_eq_g_or_eq_zero (Layer.Pres2.neg (Ftilde Pr p R Nprev J₀)).om 0
            q s with hc | hc
        · rw [hc]; simp [Layer.Pres2.neg, Analysis.Pres.neg, hb2 q s]
        · rw [hc]; rfl
    obtain ⟨-, hDω⟩ := duhamel_hasDerivWithinAt R p.N hL43 H hsm h0 t ht x
    have hHom : Layer.Pres2.realOm R.X p.N H t x =
        -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J₀) t x := by
      rw [hHdef]; exact (Layer.realPres2_linear R.X p.N (Ftilde Pr p R Nprev J₀) Layer.Pres2.zero
          (fun _ ↦ Layer.Pres2.zero) 0
        (fun _ ↦ 0) t x).2.2.2.1
    have hLH : max H.th.L H.om.L + 1 = (duhamel R p.N H).om.L + 1 := rfl
    rw [hLH, hHom] at hDω
    rw [ite_eq_right (by omega : J₀ + 1 ≠ 1), show J₀ + 1 - 1 = J₀ from rfl, hpiece]
    exact hDω
  · have hj1 : j = 1 := le_antisymm hj1 hj
    subst hj1
    obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : Layer.Pres2, Q₀ = solOp R p.N B.tIn (seedMode Pr p) := ⟨_, rfl⟩
    have hpiece1 : piece Pr p R Nprev 1 = Layer.Pres2.smulTime (ramp Pr B Nprev) Q₀ := by
      rw [hQ₀]; exact (corrector_small_N_s_for_2_aux_succ Pr p R Nprev).2.1
    have hsm : ∀ l q, ContDiff ℝ ∞ ((seedMode Pr p).th.coef l q B.tIn) ∧
        ContDiff ℝ ∞ ((seedMode Pr p).om.coef l q B.tIn) := by
      intro l q
      have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
        (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
      constructor
      · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).th l q
            B.tIn with hc | hc <;> rw [hc]
        · by_cases h : l = 1 ∧ q = 0
          · have : (seedMode Pr p).th.g l q B.tIn = fun x ↦
                -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := by
              funext y; simp [BoussinesqBlowup.Layer.seedMode, h]
            rw [this]; exact hf
          · have : (seedMode Pr p).th.g l q B.tIn = fun _ ↦
                0 := by funext y; simp [BoussinesqBlowup.Layer.seedMode, h]
            rw [this]; exact contDiff_const
        · exact contDiff_const
      · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).om l q
            B.tIn with hc | hc <;> rw [hc]
        · exact contDiff_const
        · exact contDiff_const
    have h0 : ∀ q, (seedMode Pr p).th.coef 0 q B.tIn = 0 ∧
        (seedMode Pr p).om.coef 0 q B.tIn = 0 := by
      intro q
      constructor
      · funext y; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode]
      · funext y; simp [Analysis.Pres.coef, BoussinesqBlowup.Layer.seedMode, Analysis.Pres.zero]
    obtain ⟨-, hDω⟩ := solOp_hasDerivWithinAt R p.N hL43 (seedMode Pr p) B.tIn htIn hsm h0 t ht x
    have hLseed : max (seedMode Pr p).th.L (seedMode Pr p).om.L + 1 =
        (piece Pr p R Nprev 1).om.L + 1 := by
      rfl
    rw [hLseed, ← hQ₀] at hDω
    have hramp : HasDerivWithinAt (ramp Pr B Nprev) (rampDeriv Pr B Nprev t) (Icc B.tIn B.τ) t := by
      unfold ramp rampDeriv
      exact (Layer.ramp_hasDerivAt Pr B.toBackground Nprev t).2.hasDerivWithinAt
    have hgθ : ∀ l q, (piece Pr p R Nprev 1).th.g l q t = fun y ↦
        ramp Pr B Nprev t * (Q₀).th.g l q t y := by
      intro l q; rw [hpiece1]; rfl
    have hgω : ∀ l q, (piece Pr p R Nprev 1).om.g l q t = fun y ↦
        ramp Pr B Nprev t * (Q₀).om.g l q t y := by
      intro l q; rw [hpiece1]; rfl
    have hscaleOm : ∑ l ∈ Finset.range ((piece Pr p R Nprev 1).om.L + 1), ∑ q : Fin 2,
        LmodeOm R p.N l q ((piece Pr p R Nprev 1).th.g l q t)
          ((piece Pr p R Nprev 1).om.g l q t) t x =
        ramp Pr B Nprev t * ∑ l ∈ Finset.range ((piece Pr p R Nprev 1).om.L + 1), ∑ q : Fin 2,
          LmodeOm R p.N l q (Q₀.th.g l q t) (Q₀.om.g l q t) t x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hgθ, hgω, (lmode_const_mul_ring R p.N l q _ _ (ramp Pr B Nprev t) t x).2]
    have hF0om : Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x =
        rampDeriv Pr B Nprev t * Layer.Pres2.realOm R.X p.N Q₀ t x := by
      rw [hQ₀]
      simp only [insertionForce]
      exact (Layer.realPres2_linear R.X p.N _ Layer.Pres2.zero (fun _ ↦ Layer.Pres2.zero) 1
          (rampDeriv Pr B Nprev) t x).2.2.2.2.2.2.2
    have hωfun : (fun s ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev 1) s x) =
        fun s ↦ ramp Pr B Nprev s * Layer.Pres2.realOm R.X p.N Q₀ s x := by
      funext s
      rw [hpiece1]
      exact (Layer.realPres2_linear R.X p.N Q₀ Q₀ (fun _ ↦ Layer.Pres2.zero) 1
          (ramp Pr B Nprev) s x).2.2.2.2.2.2.2
    rw [hωfun]
    have hd := hramp.mul hDω
    refine hd.congr_deriv ?_
    rw [ite_eq_left rfl, hF0om, hscaleOm]

/-- Time derivative of the total integral of the vorticity of piece `j`, by differentiation under
the integral. -/
private theorem corrector_small_N_s_for_2_aux_dint (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → FirstOrderHypRing R p.N →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ,
        Integrable (fun x ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t x) volume ∧
        Integrable (fun x ↦
          ((if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)) volume ∧
        HasDerivWithinAt (fun τ ↦ ∫ x, Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) τ x)
          (∫ x, ((if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x))
          (Icc B.tIn B.τ) t := by
  intro p hpβ κ g B R K Nprev hH hL43 j hj t ht
  have hjs := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH j hj
  have hD := corrector_small_N_s_for_2_aux_deriv Pr β Cg p hpβ R K Nprev hH hL43 j hj t ht
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hsuppg : ∀ (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (piece Pr p R Nprev j).om.g l q τ x = 0 := by
    intro l q τ hτ x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH τ hτ
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp j hj l q).2.1 h)))
  exact Layer.hasDerivWithinAt_integral_realOm hab R.X
      (corrector_small_N_s_for_2_aux_Xjoint R hwf) p.N _ _
    (fun l q ↦ ((hjs l q).2.1).of_le (by exact_mod_cast le_top)) hsuppg ht hD

/-- For `i ≥ 1`, `0 ≤ envScale i ≤ growth θ_seed`. -/
private theorem corrector_small_N_s_for_2_aux_envScale_le (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (t : ℝ) (hgr : 0 ≤ R.growth t) (hN1 : 1 ≤ p.N)
    (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ envScale p R i t ∧ envScale p R i t ≤ R.growth t * p.thetaSeed := by
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  unfold envScale
  have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hβ := p.β_pos
    nlinarith
  refine ⟨by positivity, ?_⟩
  calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i : ℝ) - 1)))
      ≤ R.growth t * p.thetaSeed * 1 := by gcongr
    _ = R.growth t * p.thetaSeed := by ring

/-- Derivative bounds for `c ∑ U_i ∂_i X` on the ball of radius `3 ℓ' / 2`. -/
private theorem corrector_small_N_s_for_2_aux_envA_h (X : R2 → ℝ) (γ CX ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v X y| ≤ 2 * γ + CX)
    (U : Fin 2 → R2 → ℝ) (KU : ℝ) (hUs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (U i))
    (hUb : ∀ (i : Fin 2) (v : List (Fin 2)), ∀ x ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v (U i) x| ≤ KU)
    (c : ℝ) (Kd : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c * ∑ i : Fin 2, U i y * pd i X y) ∧
    ∀ w : List (Fin 2), w.length ≤ Kd → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w (fun y ↦ c * ∑ i : Fin 2, U i y * pd i X y) y| ≤
        |c| * (2 * (2 ^ Kd * KU * (2 * γ + CX))) := by
  have hS2 : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hpds : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pd i X) := fun i ↦ contDiff_top_iteratedPartialDeriv hXs [i]
  have hpdb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kd →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v (pd i X) y| ≤ 2 * γ + CX := by
    intro i v _ y hy
    rw [Layer.iteratedPartialDeriv_pd i X v]
    exact hXb (v ++ [i]) (by simp) y (hS2 hy)
  have hprod : ∀ i, ∀ w : List (Fin 2), w.length ≤ Kd → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w (fun y ↦ U i y * pd i X y) y| ≤ 2 ^ Kd * KU * (2 * γ + CX) := fun i ↦
    Layer.abs_iteratedPartialDeriv_mul_le _ Kd (U i) (pd i X) KU (2 * γ + CX) (hUs i) (hpds i)
      (fun v _ y hy ↦ hUb i v y hy) (hpdb i)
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

/-- `0 ≤ λ ^ Kd` and `λ ^ Kd ≤ N ^ (1 + 6β Kd)`, also after multiplying by `N ^ (-a)`. -/
private theorem corrector_small_N_s_for_2_aux_lamPow (p : Layer.LayerParams) (Kd : ℕ)
    (hN1 : 1 ≤ p.N)
    (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ Layer.lamPow p Kd ∧ Layer.lamPow p Kd * p.N ^ (-a) ≤ p.N ^ (1 + 6 * p.β * Kd) ∧
      Layer.lamPow p Kd ≤ p.N ^ (1 + 6 * p.β * Kd) := by
  have hNpos : 0 < p.N := by linarith
  have hlam0 : 0 ≤ Layer.lamPow p Kd := (Layer.lamPow_pos p Kd).le
  have hlam : Layer.lamPow p Kd ≤ p.N ^ (1 + 6 * p.β * Kd) := by
    unfold Layer.lamPow
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hβ0 := p.β_pos
    nlinarith
  have hd1 : p.N ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  refine ⟨hlam0, ?_, hlam⟩
  calc Layer.lamPow p Kd * p.N ^ (-a) ≤ Layer.lamPow p Kd * 1 := mul_le_mul_of_nonneg_left hd1 hlam0
    _ = Layer.lamPow p Kd := mul_one _
    _ ≤ p.N ^ (1 + 6 * p.β * Kd) := hlam

/-- Under the gauge hypotheses `0 ≤ σ ≤ gauge` and `gauge ≥ 1`. -/
private theorem corrector_small_N_s_for_2_aux_sigma {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    {K : Layer.S4Const} {Nprev Cg : ℝ} (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg) :
    0 ≤ B.sigma κ ∧ B.sigma κ ≤ p.gauge Cg ∧ 1 ≤ p.gauge Cg := by
  have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  obtain ⟨_, hκ, -⟩ := hG.kappa
  obtain ⟨hA1, hA⟩ := hG.Aflat
  refine ⟨Real.sqrt_nonneg _, ?_, hg1⟩
  change Real.sqrt (κ * B.Aflat) ≤ p.gauge Cg
  rw [Real.sqrt_le_left (by linarith)]
  calc κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg := mul_le_mul hκ hA (by linarith) (by linarith)
    _ = p.gauge Cg ^ 2 := by ring

/-- The vorticity envelopes of the force of piece `j` has derivatives of order at most `Kd` on the
ball of radius `3 γ* ℓ / 2` at most `ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envFt (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((Ftilde Pr p R Nprev j).om.g l q t) ∧
        tsupport ((Ftilde Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((Ftilde Pr p R Nprev j).om.g l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := srcBound_recipe_ring g Pr β Cg hCg
  refine ⟨Ne, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨max C₀ 1 + max Cg 0,
      by have := le_max_right C₀ 1; have := le_max_right Cg 0; linarith, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA _hL43 hjM t ht l q hl
  obtain ⟨-, -, -, ⟨hsm, -⟩⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  refine ⟨hsm, ((hsp j hj l q).2.2.2).trans hball, ?_⟩
  intro v hv y _
  have hG := hH.gauge
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  obtain ⟨hσ0, hσ, _⟩ := corrector_small_N_s_for_2_aux_sigma p hG
  have hcn := ((hC₀ p hpβ hpN R K Nprev hH hA hjM t ht).2 l q).2
  have hneg : (Ftilde Pr p R Nprev j).om.g l q t = fun x ↦
      (-1 : ℝ) * (recipeH Pr p R Nprev j).om.g l q t x := by
    funext x; simp [recipeH, Layer.Pres2.neg, Analysis.Pres.neg]
  have hpt0 := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hcn v hv y
  have hpt : |iteratedPartialDeriv v ((Ftilde Pr p R Nprev j).om.g l q t) y| ≤
      max (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * B.sigma κ * envScale p R j t *
        Layer.lamPow p Kd *
        p.N ^ (-(3 * p.β / 2)))) 0 := by
    rw [hneg, Analysis.iterPartial_const_mul, abs_mul]
    simpa using hpt0
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hes0, hes⟩ := corrector_small_N_s_for_2_aux_envScale_le p R t hgr hN1 j hj
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  obtain ⟨hCL, hCpos⟩ := Layer.corrector_small_aux_clog (C := C₀) hlog1
  obtain ⟨hlam0, hlam', -⟩ := corrector_small_N_s_for_2_aux_lamPow p Kd hN1 (3 * p.β / 2)
    (by have := p.β_pos; positivity)
  have hd0 : 0 ≤ p.N ^ (-(3 * p.β / 2)) := Real.rpow_nonneg hNpos.le _
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hσL : B.sigma κ ≤ Real.log p.N ^ max Cg 0 := by
    refine hσ.trans ?_
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hCC : max C₀ 1 * Real.log p.N ^ max C₀ 1 * B.sigma κ ≤
      (max C₀ 1 + max Cg 0) * Real.log p.N ^ (max C₀ 1 + max Cg 0) := by
    have h1 : max C₀ 1 * Real.log p.N ^ max C₀ 1 * B.sigma κ ≤
        max C₀ 1 * Real.log p.N ^ max C₀ 1 * Real.log p.N ^ max Cg 0 := by gcongr
    refine h1.trans ?_
    rw [mul_assoc, ← Real.rpow_add (by linarith)]
    have h2 : max C₀ 1 ≤ max C₀ 1 + max Cg 0 := by have := le_max_right Cg 0; linarith
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlog0 _)
  refine hpt.trans (max_le ?_ (by positivity))
  calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * B.sigma κ * envScale p R j t * Layer.lamPow p Kd *
        p.N ^ (-(3 * p.β / 2)))
      = (C₀ * Real.log p.N ^ C₀) * B.sigma κ * (B.nu κ p.N * l) *
          (envScale p R j t * (Layer.lamPow p Kd * p.N ^ (-(3 * p.β / 2)))) := by ring
    _ ≤ (max C₀ 1 * Real.log p.N ^ max C₀ 1) * B.sigma κ * (B.nu κ p.N * (l : ℝ) ^ 2) *
          (R.growth t * p.thetaSeed * p.N ^ (1 + 6 * p.β * Kd)) := by
        have h3 : C₀ * Real.log p.N ^ C₀ ≤ max C₀ 1 * Real.log p.N ^ max C₀ 1 := hCL
        have h4 : envScale p R j t * (Layer.lamPow p Kd * p.N ^ (-(3 * p.β / 2))) ≤
            R.growth t * p.thetaSeed * p.N ^ (1 + 6 * p.β * Kd) :=
          mul_le_mul hes hlam' (mul_nonneg hlam0 hd0) (hes0.trans hes)
        have h5 : B.nu κ p.N * (l : ℝ) ≤ B.nu κ p.N * (l : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hll hν0
        have := Layer.corrector_small_aux_mul3 h3 hCpos (by positivity) h5
          (mul_nonneg hes0 (mul_nonneg hlam0 hd0)) h4
        calc (C₀ * Real.log p.N ^ C₀) * B.sigma κ * (B.nu κ p.N * l) *
              (envScale p R j t * (Layer.lamPow p Kd * p.N ^ (-(3 * p.β / 2))))
            = B.sigma κ * ((C₀ * Real.log p.N ^ C₀) * (B.nu κ p.N * l) *
              (envScale p R j t * (Layer.lamPow p Kd * p.N ^ (-(3 * p.β / 2))))) := by ring
          _ ≤ B.sigma κ * ((max C₀ 1 * Real.log p.N ^ max C₀ 1) * (B.nu κ p.N * (l : ℝ) ^ 2) *
              (R.growth t * p.thetaSeed * p.N ^ (1 + 6 * p.β * Kd))) := mul_le_mul_of_nonneg_left
                this hσ0
          _ = _ := by ring
    _ = B.nu κ p.N * (l : ℝ) ^ 2 * (max C₀ 1 * Real.log p.N ^ max C₀ 1 * B.sigma κ) *
        (R.growth t * p.thetaSeed) *
          p.N ^ (1 + 6 * p.β * Kd) := by ring
    _ ≤ B.nu κ p.N * (l : ℝ) ^ 2 * ((max C₀ 1 + max Cg 0) * Real.log p.N ^ (max C₀ 1 + max Cg 0)) *
          (R.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd) := by gcongr

/-- The `RX` term of the vorticity envelopes of piece `j` has derivatives of order at most `Kd` on
the ball of radius `3 γ* ℓ / 2` at most `ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envD (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y)) ∧
        tsupport (fun y ↦ (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (fun y ↦
              (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y)) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun Kd j _ ↦ ⟨1, le_rfl, fun p hβ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨Ne, he⟩ := envBound_recipe_ring g Pr β Cg hCg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  obtain ⟨CR, hCR1, e, hRXb⟩ := exists_cnormOn_RX_le M₀
  have hCR0 : 0 ≤ CR := zero_le_one.trans hCR1
  refine ⟨Ne, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  set C₀' : ℝ := max C₀ 1
  set E : ℝ := (2 * ((M₀ : ℝ) + 1)) ^ e
  set b : ℝ := Cg * (((M₀ + 3) * e : ℕ) : ℝ)
  set C : ℝ := 2 ^ Kd * C₀' * CR * E + C₀' + |Cg| * (((M₀ + 3) * e : ℕ) : ℝ)
  have hC₀'1 : 1 ≤ C₀' := le_max_right _ _
  have hE0 : 0 ≤ E := by positivity
  have hcoefpos : 0 ≤ 2 ^ Kd * C₀' * CR * E := by positivity
  have habs : 0 ≤ |Cg| * (((M₀ + 3) * e : ℕ) : ℝ) := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hcoef : 2 ^ Kd * C₀' * CR * E ≤ C := by linarith
  have hexp : C₀' + b ≤ C := by
    have : b ≤ |Cg| * (((M₀ + 3) * e : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cg) (Nat.cast_nonneg _)
    linarith
  refine ⟨C, hC1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA _hL43 hjM t ht l q _
  have hG := hH.gauge
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hpβ]
  have hM1 : 1 ≤ p.M := by linarith
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hPH := hH.phase t ht
  have hℓpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPH.ℓ'_le.trans (min_le_left _ _)
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨G, -, hGRX⟩ := RX_poly R t ht
  have hRXs : ContDiff ℝ (⊤ : ℕ∞) (R.RX t) := by
    have : R.RX t = Analysis.Poly.eval G := funext hGRX
    rw [this]; exact (Layer.poly_eval_high_deriv_eq_zero G).1
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (p.N * l) * R.RX t y) := contDiff_const.mul hRXs
  refine ⟨hsm.mul hgs, tsupport_mul_subset_left.trans (((hsp j hj l q).2.1).trans hball), ?_⟩
  have hL43 := targets_ring_s_cyl_8_aux_l43 p R K _ _ hH
  have hγ1 : 1 ≤ p.gammaStar := hL43.one_le_γ
  have hRXp : ∀ (κ' : ℝ) (B' : NodeBackground g) (R' : NodeRecipeKin κ' p.M B') (γ P T : ℝ),
      KinBoundsHypRing R' γ P T →
      ∀ t ∈ Icc B'.tIn B'.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 → ∀ i : ℕ,
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (R'.RX t) ≤
          ENNReal.ofReal (CR * (γ * (1 + T) * P) ^ e * ℓ' ^ ((p.M : ℤ) + 1 - i)) := by
    rw [hMeq]; exact fun κ' B' R' γ P T h ↦ hRXb κ' g B' R' γ P T h
  have hcnRX := hRXp κ B R _ _ _ hL43 t ht (p.gammaStar * p.ell) hℓpos hℓ1 Kd
  have hΓ : (p.gammaStar * (1 + K.Tera) * (((p.M : ℝ) + 1) * K.P ^ (p.M + 1))) ^ e ≤
      E * Real.log p.N ^ b := by
    have h := Layer.corrector_small_aux_envD_gauge (M := p.M)
        (e := e) K.P_one hG.P (zero_le_one.trans hγ1)
      hG.gammaStar K.Tera_pos.le hG.Tera hlog1
    rw [hMeq] at h ⊢
    exact h
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  obtain ⟨hes0, hes⟩ := corrector_small_N_s_for_2_aux_envScale_le p R t hgr hN1 j hj
  exact Layer.corrector_small_aux_envD_core p hsm hRXs hν0 hN1 hlog1
      hγ1 hℓ1 hCR0 hE0
    (by have := K.Tera_pos; have := K.P_one; positivity) hΓ hcnRX
    ((hC₀ p hpβ hpN R K Nprev hH hA (by omega) t ht) l q).2 hes0 hes hcoef hexp

/-- With exact coefficients, `|σ b| ≤ 3 gauge⁷`. -/
private theorem corrector_small_N_s_for_2_aux_bgauge {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (hE : ExactSiteCoeffs p R) :
    ∀ t ∈ Icc B.tIn B.τ, |B.sigma κ * R.b t| ≤ 3 * p.gauge Cg ^ 7 := by
  intro t ht
  have hG := hH.gauge
  obtain ⟨hκ0, hκ, hκinv⟩ := hG.kappa
  have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hg0 : 0 < p.gauge Cg := by linarith
  obtain ⟨hσ0, hσ, -⟩ := corrector_small_N_s_for_2_aux_sigma p hG
  have hκi : κ⁻¹ ≤ p.gauge Cg := by
    have h1 : 1 ≤ κ * p.gauge Cg := by
      have := mul_le_mul_of_nonneg_right hκinv hg0.le
      rwa [inv_mul_cancel₀ hg0.ne'] at this
    calc κ⁻¹ = κ⁻¹ * 1 := by ring
      _ ≤ κ⁻¹ * (κ * p.gauge Cg) := by gcongr
      _ = p.gauge Cg := by field_simp
  have hb0 : |R.b0 t| ≤ p.gauge Cg := by
    have h1 : |R.b0 t| ≤ ‖R.xiN t‖ := by
      change |(Layer.xiN R.Xt t) 0| ≤ ‖Layer.xiN R.Xt t‖
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (Layer.xiN R.Xt t) 0
    have h2 : ‖R.xiN t‖ ≤ 6.5 / p.psi0 := (hH.stretch t ht).2
    have h3 : 6.5 / p.psi0 ≤ p.gammaStar := by
      unfold Layer.LayerParams.gammaStar
      exact div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le
    linarith [hG.gammaStar]
  have hGam : |B.GamC t| ≤ p.gauge Cg := by
    have hk : 0 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := Nat.zero_le _
    have hcn := hH.taylorTh t ht 0 hk
    have hpt := Evolution.abs_iterPartial_le_of_cnormOn (by have := K.P_one; positivity)
        hcn [] (by simp) 0
      (Metric.mem_ball_self (by norm_num))
    have e1 : iteratedPartialDeriv [] (B.Th t) 0 = B.GamC t := rfl
    rw [e1, pow_one] at hpt
    exact hpt.trans hG.P
  have hr0 := g.r₀_pos
  have hrc : 7 * g.r₀ / 8 ≤ B.rc t := by
    have hn : ‖B.xc t‖ ≤ g.R₀ / 2 := hH.wf.node_ok t ht
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t) 1
    have h2 : -((B.xc t) 1) ≤ |(B.xc t) 1| := neg_le_abs _
    have h3 := g.R₀_le
    change 7 * g.r₀ / 8 ≤ g.r₀ + (B.xc t) 1
    linarith
  have hrcpos : 0 < B.rc t := by linarith
  have hinv3 : (B.rc t ^ 3)⁻¹ ≤ (8 / 7) ^ 3 * p.gauge Cg ^ 3 := by
    have h1 : (7 * g.r₀ / 8) ^ 3 ≤ B.rc t ^ 3 := pow_le_pow_left₀ (by positivity) hrc 3
    have h2 : (B.rc t ^ 3)⁻¹ ≤ ((7 * g.r₀ / 8) ^ 3)⁻¹ := by
      apply inv_anti₀ (by positivity) h1
    have h3 : ((7 * g.r₀ / 8) ^ 3)⁻¹ = (8 / 7) ^ 3 * (g.r₀⁻¹) ^ 3 := by ring
    have h4 : (g.r₀⁻¹) ^ 3 ≤ p.gauge Cg ^ 3 := pow_le_pow_left₀ (by positivity) hH.r0_gauge.2 3
    calc (B.rc t ^ 3)⁻¹ ≤ ((7 * g.r₀ / 8) ^ 3)⁻¹ := h2
      _ = (8 / 7) ^ 3 * (g.r₀⁻¹) ^ 3 := h3
      _ ≤ (8 / 7) ^ 3 * p.gauge Cg ^ 3 := by gcongr
  have hκc : |B.kappaC t| ≤ 2 * p.gauge Cg * ((8 / 7) ^ 3 * p.gauge Cg ^ 3) := by
    unfold NodeBackground.kappaC
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos hrcpos 3), div_eq_mul_inv]
    exact mul_le_mul (by linarith) hinv3 (by positivity) (by positivity)
  have hbeq : R.b t = B.kappaC t * R.b0 t * κ⁻¹ := by
    have h := (hE t ht).2
    field_simp
    linarith
  rw [hbeq]
  have e2 : |B.sigma κ * (B.kappaC t * R.b0 t * κ⁻¹)| =
      B.sigma κ * |B.kappaC t| * |R.b0 t| * κ⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hσ0, abs_of_pos (inv_pos.2 hκ0)]; ring
  rw [e2]
  calc B.sigma κ * |B.kappaC t| * |R.b0 t| * κ⁻¹
      ≤ p.gauge Cg * (2 * p.gauge Cg * ((8 / 7) ^ 3 * p.gauge Cg ^ 3)) * p.gauge Cg *
        p.gauge Cg := by
        gcongr
    _ = 2 * (8 / 7) ^ 3 * p.gauge Cg ^ 7 := by ring
    _ ≤ 3 * p.gauge Cg ^ 7 := by nlinarith [pow_pos hg0 7]

/-- The linear Taylor polynomial of the background velocity in components, with first derivatives at
the node at most `P²`. -/
private theorem corrector_small_N_s_for_2_aux_envB_lin {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i : Fin 2) :
    ((fun y ↦ B.PMU 1 t y i) = fun y : R2 ↦
        iteratedPartialDeriv [0] (fun z ↦ B.U t z i) 0 * y 0 +
          iteratedPartialDeriv [1] (fun z ↦ B.U t z i) 0 * y 1) ∧
    ∀ j : Fin 2, |iteratedPartialDeriv [j] (fun z ↦ B.U t z i) 0| ≤ K.P ^ 2 := by
  constructor
  · funext y
    have h := Analysis.E25_linear (B.U t) (hH.wf.restU t ht) y
    have e : B.PMU 1 t y = Analysis.taylorTruncVec 1 (B.U t) y := rfl
    rw [e, h]
    fin_cases i <;> simp [Analysis.jacobianAtZero, iteratedPartialDeriv_word]
  · intro j
    have h1 : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
    have hcn := hH.taylorU t ht i 1 h1
    exact Evolution.abs_iterPartial_le_of_cnormOn (by have := K.P_one; positivity) hcn
        [j] (by simp) 0
      (Metric.mem_ball_self (by norm_num))

/-- The advection of the vorticity envelopes of piece `j` by the linear background velocity has
derivatives of order at most `Kd` on the ball of radius `3 γ* ℓ / 2` at most
`ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envB (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t)) ∧
        tsupport (advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t)) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨Ne, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he (Kd + 1) j hj
  refine ⟨2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 ^ (Kd + 3) := one_le_pow₀ (by norm_num)
    have h2 := le_max_right C₀ 1
    have h3 := le_max_right Cg 0
    nlinarith
  intro p hpβ hpN κ B R K Nprev hH hA _hL43 hjM t ht l q hl
  have hG := hH.gauge
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hlin := fun i ↦ corrector_small_N_s_for_2_aux_envB_lin p R K hH t ht i
  obtain ⟨_, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  obtain ⟨hes0, hes⟩ := corrector_small_N_s_for_2_aux_envScale_le p R t hgr hN1 j hj
  exact Layer.corrector_small_aux_envB_core p (fun i k ↦
      iteratedPartialDeriv [k] (fun z ↦ B.U t z i) 0) hl
    (fun i ↦ (hlin i).1) (fun i k ↦
      ((hlin i).2 k).trans (pow_le_pow_left₀ (by linarith [K.P_one]) hG.P 2))
    hsm (((hsp j hj l q).2.1).trans hball) hν0 hN1 hlog1 (le_trans K.P_one hG.P) hG.gammaStar
    ((hC₀ p hpβ hpN R K Nprev hH hA (by omega) t ht) l q).2 hes0 hes

/-- The vorticity envelopes of the insertion force has derivatives of order at most `Kd` on the ball
of radius `3 γ* ℓ / 2` at most `ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envIns (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd : ℕ), ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((insertionForce Pr p R Nprev).om.g l q t) ∧
        tsupport ((insertionForce Pr p R Nprev).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((insertionForce Pr p R Nprev).om.g l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  refine ⟨0, fun Kd ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := Layer.LayerKin.insertionForce_env Pr Cg Kd
  exact ⟨C, hC1, fun p _ _ κ B R K Nprev hH hA _ ↦
    hC p R.layerKin K Nprev hH.recipeBounds (fun s hs ↦ (hA s hs).1)⟩

/-- The phase-transport term of the vorticity envelopes of piece `j` has derivatives of order at
most `Kd` on the ball of radius `3 γ* ℓ / 2` at most
`ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envA (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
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
  obtain ⟨N2, hN2⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨N2, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hN2 Kd j hj
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = max C₀ 1 := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM =
      ((Mβ : ℝ) + 1) ^ 2 * (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ (2 * Kd + 3) * C₁ * KM := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = D + |Cg| * ((Mβ : ℝ) + 2) + C₁ := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  have hC1 : 1 ≤ C := by
    have h1 : 0 ≤ |Cg| * ((Mβ : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * Kd + 3) * C₁ * KM := by positivity
    rw [hC, hD]; linarith
  refine ⟨C, hC1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA _hL43 hjM t ht l q hl
  have hG := hH.gauge
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := (Layer.gauge_basic_bounds p hG).2.2.2
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := by
    intro k
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
        (by nlinarith [le_abs_self Cg, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hP : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hP1 := K.P_one
  have hℓ := hP.ℓ'_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hP.ℓ'_le.trans (min_le_left _ _)
  have hgs : ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q t) :=
    ((piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q).2.1).1
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hgsupp : tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    ((hsp j hj l q).2.1).trans hball
  have hEnv := ((hC₀ p hpβ hpN R K Nprev hH hA (by omega) t ht) l q).2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r =
      B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t * Layer.lamPow p Kd) := ⟨_, rfl⟩
  have hgb : ∀ v : List (Fin 2), v.length ≤ Kd →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v ((piece Pr p R Nprev j).om.g l q t) y| ≤ max r 0 := by
    intro v hv y _; rw [hr]; exact Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hEnv v hv y
  have hTU := fun i ↦ Layer.corrector_small_aux_envA_PMU (B := B.toBackground) hP1 p.M p.m0
      hH.taylorU t ht i
  obtain ⟨KU, hKU⟩ : ∃ KU : ℝ, KU =
      ((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
      ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) := ⟨_, rfl⟩
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring g (R.X t) p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) hP
  have hSn : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)), ‖y‖ ≤ 2 := fun y hy ↦ by
    have := mem_ball_zero_iff.mp hy; linarith
  obtain ⟨hhs, hhb⟩ := corrector_small_N_s_for_2_aux_envA_h (R.X t) p.gammaStar K.CX
      (p.gammaStar * p.ell) hℓ hXs hXb
    (fun i y ↦ B.PMU p.M t y i) KU (fun i ↦ (hTU i).1) (fun i v x hx ↦ by
      rw [hKU]; exact (hTU i).2 v x (hSn x hx))
    (p.N * l) Kd
  refine ⟨hgs.mul hhs, tsupport_mul_subset_left.trans hgsupp, fun v hv y hy ↦ ?_⟩
  have hE :=
    Layer.abs_iteratedPartialDeriv_mul_le (Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell))) Kd
    ((piece Pr p R Nprev j).om.g l q t) (fun y ↦ (p.N * l) * ∑ i : Fin 2,
      B.PMU p.M t y i * pd i (R.X t) y)
    (max r 0) (|p.N * l| * (2 * (2 ^ Kd * KU * (2 * p.gammaStar + K.CX)))) hgs hhs hgb hhb v hv y hy
  refine hE.trans ?_
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hgr0 : 0 ≤ R.growth t := (hA t ht).1
  obtain ⟨hes0, hes1⟩ := corrector_small_N_s_for_2_aux_envScale_le p R t hgr0 hN1' j hj
  have hKU' : KU = KM * K.P ^ (Mβ + 1) := by rw [hKU, hKM, hpM]; ring
  exact Layer.corrector_small_aux_envA_arith Kd Mβ p.N (Real.log p.N) p.β (B.nu κ p.N) l
      (p.gauge Cg) K.P
    p.gammaStar K.CX Cg C₀ C₁ KM KU (envScale p R j t) (R.growth t * p.thetaSeed)
      (Layer.lamPow p Kd) r D C
    hN1' hlog1 p.β_pos hν0 hl1 hg1 hP1 hG.P hG.gammaStar hG.CX
      hKM0 hes0 hes1 rfl
    hgpow hC₁ hr hKU' hD hC

/-- The coupling term `σ b ν l θ` of piece `j` has derivatives of order at most `Kd` on the ball of
radius `3 γ* ℓ / 2` at most `ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envC (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
          (B.sigma κ * R.b t * (B.nu κ p.N * l)) * (piece Pr p R Nprev j).th.g l q t y) ∧
        tsupport (fun y ↦ (B.sigma κ * R.b t * (B.nu κ p.N * l)) *
          (piece Pr p R Nprev j).th.g l q t y) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (fun y ↦
              (B.sigma κ * R.b t * (B.nu κ p.N * l)) * (piece Pr p R Nprev j).th.g l q t y) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨Ne, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨3 * max C₀ 1 + 7 * max Cg 0,
      by have := le_max_right C₀ 1; have := le_max_right Cg 0; linarith, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA _hL43 hjM t ht l q hl
  have hG := hH.gauge
  obtain ⟨⟨hsm, -⟩, -, -, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  refine ⟨contDiff_const.mul hsm,
      tsupport_mul_subset_right.trans (((hsp j hj l q).1).trans hball), ?_⟩
  intro v hv y _
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hcn := ((hC₀ p hpβ hpN R K Nprev hH hA (by omega) t ht) l q).1
  have hpt := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hcn v hv y
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hes0, hes⟩ := corrector_small_N_s_for_2_aux_envScale_le p R t hgr hN1 j hj
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hCL, hCpos⟩ := Layer.corrector_small_aux_clog (C := C₀) hlog1
  obtain ⟨hlam0, -, hlam⟩ := corrector_small_N_s_for_2_aux_lamPow p Kd hN1 0 le_rfl
  have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hbσ := corrector_small_N_s_for_2_aux_bgauge p R K hH hH.exact t ht
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hGpow : p.gauge Cg ^ 7 * Real.log p.N ^ max C₀ 1 ≤
      Real.log p.N ^ (3 * max C₀ 1 + 7 * max Cg 0) := by
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, ← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hlog1
    have := le_max_left Cg 0
    have : 0 ≤ max C₀ 1 := le_trans zero_le_one (le_max_right C₀ 1)
    push_cast
    nlinarith
  rw [Analysis.iterPartial_const_mul, abs_mul]
  have hr : max (C₀ * Real.log p.N ^ C₀ * envScale p R j t * Layer.lamPow p Kd) 0 ≤
      max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) * p.N ^
        (1 + 6 * p.β * Kd) := by
    refine max_le ?_ (by positivity)
    exact Layer.corrector_small_aux_mul3 hCL hCpos hes0 hes hlam0 hlam
  have hcoef : |B.sigma κ * R.b t * (B.nu κ p.N * l)| ≤ 3 * p.gauge Cg ^ 7 * (B.nu κ p.N * l) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ B.nu κ p.N * l)]
    exact mul_le_mul_of_nonneg_right hbσ (by positivity)
  calc |B.sigma κ * R.b t * (B.nu κ p.N * l)| * |iteratedPartialDeriv v
        ((piece Pr p R Nprev j).th.g l q t) y|
      ≤ (3 * p.gauge Cg ^ 7 * (B.nu κ p.N * l)) *
          (max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) *
            p.N ^ (1 + 6 * p.β * Kd)) :=
        mul_le_mul hcoef (hpt.trans hr) (abs_nonneg _) (by positivity)
    _ = B.nu κ p.N * l * ((3 * max C₀ 1) * (p.gauge Cg ^ 7 * Real.log p.N ^ max C₀ 1)) *
          (R.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd) := by ring
    _ ≤ B.nu κ p.N * (l : ℝ) ^ 2 * ((3 * max C₀ 1 + 7 * max Cg 0) *
          Real.log p.N ^ (3 * max C₀ 1 + 7 * max Cg 0)) * (R.growth t * p.thetaSeed) * p.N ^ (1 +
            6 * p.β * Kd) := by
        have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
        have h3 : 3 * max C₀ 1 ≤ 3 * max C₀ 1 + 7 * max Cg 0 := by
          have := le_max_right Cg 0; linarith
        gcongr

/-- The stretching term `μ ω` of piece `j` has derivatives of order at most `Kd` on the ball of
radius `3 γ* ℓ / 2` at most `ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_for_2_aux_envMu (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ B.mu t * (piece Pr p R Nprev j).om.g l q t y) ∧
        tsupport (fun y ↦ B.mu t * (piece Pr p R Nprev j).om.g l q t y) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (fun y ↦ B.mu t * (piece Pr p R Nprev j).om.g l q t y) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨Ne, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨max C₀ 1 + max Cg 0,
      by have := le_max_right C₀ 1; have := le_max_right Cg 0; linarith, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA _hL43 hjM t ht l q hl
  have hG := hH.gauge
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  refine ⟨contDiff_const.mul hsm,
      tsupport_mul_subset_right.trans (((hsp j hj l q).2.1).trans hball), ?_⟩
  intro v hv y _
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hcn := ((hC₀ p hpβ hpN R K Nprev hH hA (by omega) t ht) l q).2
  have hpt := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hcn v hv y
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hes0, hes⟩ := corrector_small_N_s_for_2_aux_envScale_le p R t hgr hN1 j hj
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  obtain ⟨hCL, hCpos⟩ := Layer.corrector_small_aux_clog (C := C₀) hlog1
  obtain ⟨hlam0, -, hlam⟩ := corrector_small_N_s_for_2_aux_lamPow p Kd hN1 0 le_rfl
  have hμ : |B.mu t| ≤ p.gauge Cg := hH.mu_gauge t ht
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hμL : |B.mu t| ≤ Real.log p.N ^ max Cg 0 := by
    refine hμ.trans ?_
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  rw [Analysis.iterPartial_const_mul, abs_mul]
  have hr :
      max (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t * Layer.lamPow p Kd)) 0 ≤
      B.nu κ p.N * l * (max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) *
        p.N ^ (1 + 6 * p.β * Kd)) := by
    refine max_le ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (Layer.corrector_small_aux_mul3 hCL hCpos hes0 hes hlam0 hlam)
        (by positivity)
  have hCC : Real.log p.N ^ max Cg 0 * (max C₀ 1 * Real.log p.N ^ max C₀ 1) ≤
      (max C₀ 1 + max Cg 0) * Real.log p.N ^ (max C₀ 1 + max Cg 0) := by
    rw [show Real.log p.N ^ max Cg 0 * (max C₀ 1 * Real.log p.N ^ max C₀ 1) =
      max C₀ 1 * (Real.log p.N ^ max C₀ 1 * Real.log p.N ^ max Cg 0) by ring,
        ← Real.rpow_add (by linarith)]
    have h2 : max C₀ 1 ≤ max C₀ 1 + max Cg 0 := by have := le_max_right Cg 0; linarith
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlog0 _)
  calc |B.mu t| * |iteratedPartialDeriv v ((piece Pr p R Nprev j).om.g l q t) y|
      ≤ Real.log p.N ^ max Cg 0 * (B.nu κ p.N * l * (max C₀ 1 * Real.log p.N ^ max C₀ 1 *
          (R.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd))) :=
        mul_le_mul hμL (hpt.trans hr) (abs_nonneg _) (Real.rpow_nonneg hlog0 _)
    _ = B.nu κ p.N * l * (Real.log p.N ^ max Cg 0 * (max C₀ 1 * Real.log p.N ^ max C₀ 1)) *
          (R.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd) := by ring
    _ ≤ B.nu κ p.N * (l : ℝ) ^ 2 * ((max C₀ 1 + max Cg 0) * Real.log p.N ^ (max C₀ 1 + max Cg 0)) *
          (R.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd) := by
        gcongr

/-- The time derivative of the total vorticity of piece `j` is at most
`(2 ^ M + 1) 12 ν growth θ_seed N ^ (-Kexp) / T`. -/
private theorem corrector_small_N_s_for_2_aux_dj (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (Kexp : ℕ)
    (T : ℝ) (hT : 0 < T) :
    ∃ Nthr : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ Nj : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
    Nthr ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N →
      ∀ t ∈ Icc B.tIn B.τ, j ≤ p.M →
        |∫ x, ((if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)| ≤
          ((2 : ℝ) ^ p.M + 1) * 12 *
            (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T) := by
  classical
  obtain ⟨Na, ha⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦ (piece Pr p R Nprev j).om.g l q t y *
      ((p.N * l) * ∑ i : Fin 2, B.PMU p.M t y i * pd i (R.X t) y))
        (corrector_small_N_s_for_2_aux_envA g Pr β Cg hCg)
  obtain ⟨Nb, hb⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t))
    (corrector_small_N_s_for_2_aux_envB g Pr β Cg hCg)
  obtain ⟨Nc, hc⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦
      (B.sigma κ * R.b t * (B.nu κ p.N * l)) * (piece Pr p R Nprev j).th.g l q t y)
    (corrector_small_N_s_for_2_aux_envC g Pr β Cg hCg)
  obtain ⟨Nm, hm⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦ B.mu t * (piece Pr p R Nprev j).om.g l q t y)
    (corrector_small_N_s_for_2_aux_envMu g Pr β Cg hCg)
  obtain ⟨Nd, hd⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦
      (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y))
    (corrector_small_N_s_for_2_aux_envD g Pr β Cg hCg)
  obtain ⟨Nf, hf⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ (Ftilde Pr p R Nprev j).om.g l q t)
      (corrector_small_N_s_for_2_aux_envFt g Pr β Cg hCg)
  obtain ⟨Ni, hi⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev _ l q t ↦ (insertionForce Pr p R Nprev).om.g l q t)
    (by obtain ⟨N, h⟩ := corrector_small_N_s_for_2_aux_envIns g Pr β Cg
        exact ⟨N, fun Kd j _ ↦ by
          obtain ⟨C, hC1, hC⟩ := h Kd
          exact ⟨C, hC1, fun p hpβ hpN κ B R K Nprev hH hA hL _ ↦ hC p hpβ hpN R K Nprev hH hA hL⟩⟩)
  obtain ⟨Ma, ka⟩ := corrector_small_N_s_for_2_aux_envA g Pr β Cg hCg
  obtain ⟨Mb, kb⟩ := corrector_small_N_s_for_2_aux_envB g Pr β Cg hCg
  obtain ⟨Mc, kc⟩ := corrector_small_N_s_for_2_aux_envC g Pr β Cg hCg
  obtain ⟨Mm, km⟩ := corrector_small_N_s_for_2_aux_envMu g Pr β Cg hCg
  obtain ⟨Md, kd⟩ := corrector_small_N_s_for_2_aux_envD g Pr β Cg hCg
  obtain ⟨Mf, kf⟩ := corrector_small_N_s_for_2_aux_envFt g Pr β Cg hCg
  obtain ⟨Mi, ki⟩ := corrector_small_N_s_for_2_aux_envIns g Pr β Cg
  refine ⟨max (max (max Na Nb) (max (max Nc Nm) Nd))
      (max (max Nf Ni) (max (max (max Ma Mb) (max (max Mc Mm) Md)) (max Mf Mi))),
    fun j hj ↦ ?_⟩
  obtain ⟨Nja, ha⟩ := ha j hj
  obtain ⟨Njb, hb⟩ := hb j hj
  obtain ⟨Njc, hc⟩ := hc j hj
  obtain ⟨Njm, hm⟩ := hm j hj
  obtain ⟨Njd, hd⟩ := hd j hj
  obtain ⟨Nji, hi⟩ := hi j hj
  obtain ⟨Ca0, -, ka'⟩ := ka 0 j hj
  obtain ⟨Cb0, -, kb'⟩ := kb 0 j hj
  obtain ⟨Cc0, -, kc'⟩ := kc 0 j hj
  obtain ⟨Cm0, -, km'⟩ := km 0 j hj
  obtain ⟨Cd0, -, kd'⟩ := kd 0 j hj
  obtain ⟨Ci0, -, ki'⟩ := ki 0
  obtain ⟨Njf, hf'⟩ : ∃ Njf : ℝ, 2 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → Nf ≤ p.N → Njf ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j - 1 ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
          Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
    by_cases hj2 : 2 ≤ j
    · obtain ⟨Njf, h⟩ := hf (j - 1) (by omega)
      exact ⟨Njf, fun _ p hpβ hpN hpNj κ B R K Nprev hH hA hL hjM t ht l q hl ↦
        (h p hpβ hpN hpNj R K Nprev hH hA hL hjM t ht l q hl).1⟩
    · exact ⟨0, fun h ↦ absurd h hj2⟩
  obtain ⟨_, kf'⟩ : ∃ _ : ℝ, 2 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → Mf ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j - 1 ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((Ftilde Pr p R Nprev (j - 1)).om.g l q t) ∧
        tsupport ((Ftilde Pr p R Nprev (j - 1)).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    by_cases hj2 : 2 ≤ j
    · obtain ⟨C, -, h⟩ := kf 0 (j - 1) (by omega)
      exact ⟨C, fun _ p hpβ hpN κ B R K Nprev hH hA hL hjM t ht l q hl ↦
        ⟨(h p hpβ hpN R K Nprev hH hA hL hjM t ht l q hl).1,
          (h p hpβ hpN R K Nprev hH hA hL hjM t ht l q hl).2.1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj2⟩
  refine ⟨max (max (max Nja Njb) (max (max Njc Njm) Njd)) (max Nji Njf), ?_⟩
  intro p hpβ hpN hpNj κ B R K Nprev hH hA hL t ht hjM
  have hG := hH.gauge
  have hNa : Na ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hpN
  have hNb : Nb ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNc : Nc ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNm : Nm ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNd : Nd ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNf : Nf ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNi : Ni ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMa : Ma ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMb : Mb ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMc : Mc ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMm : Mm ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMd : Md ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMf : Mf ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hMi : Mi ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hpN
  have hNja : Nja ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hpNj
  have hNjb : Njb ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpNj
  have hNjc : Njc ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpNj
  have hNjm : Njm ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpNj
  have hNjd : Njd ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpNj
  have hNji : Nji ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpNj
  have hNjf : Njf ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hpNj
  obtain ⟨Xb, hXb⟩ : ∃ Xb : ℝ, Xb = B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨hNpos, -, hν0, -⟩ := env_basic_pos p R hG hA 1 t ht
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hXb0 : 0 ≤ Xb := by rw [hXb]; positivity
  have hXT : 0 ≤ Xb / T := div_nonneg hXb0 hT.le
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hXc : Continuous (R.X t) := hX.continuous
  have hphc : ∀ (l : ℕ) (q : Fin 2),
      Continuous (fun x ↦ Real.cos (Layer.Pres2.phase R.X p.N l q t x)) := fun l q ↦ by
    unfold Layer.Pres2.phase; exact Real.continuous_cos.comp
        ((continuous_const.mul hXc).add continuous_const)
  have hcpt : ∀ {f : R2 → ℝ}, tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      HasCompactSupport f :=
    fun hg ↦ IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
      (isClosed_tsupport _) (hg.trans Metric.ball_subset_closedBall)
  have hcc : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      Continuous f ∧ HasCompactSupport f := fun hs hsup ↦ ⟨hs.continuous, hcpt hsup⟩
  have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ p.M + 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ p.M := one_le_pow₀ (by norm_num)
    linarith
  rw [← hXb]
  have hLm : ∀ (l : ℕ) (q : Fin 2),
      Integrable (fun x ↦ LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t x) volume ∧
      |∫ x, LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t x| ≤
        5 * (Xb / T) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · obtain ⟨-, -, -, -, hbθ, hbω, -, -⟩ := piece_bands_ring Pr p R Nprev j hj
      have e : (fun x ↦ LmodeOm R p.N 0 q ((piece Pr p R Nprev j).th.g 0 q t)
          ((piece Pr p R Nprev j).om.g 0 q t) t x) = fun _ ↦ 0 := by
        funext x; rw [hbθ q t, hbω q t]; exact corrector_small_N_s_for_2_aux_lm0 R p.N 0 q t x
      rw [e, integral_zero, abs_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    · have sa := ka' p hpβ hMa R K Nprev hH hA hL hjM t ht l q hl
      have sb := kb' p hpβ hMb R K Nprev hH hA hL hjM t ht l q hl
      have sc := kc' p hpβ hMc R K Nprev hH hA hL hjM t ht l q hl
      have sm := km' p hpβ hMm R K Nprev hH hA hL hjM t ht l q hl
      have sd := kd' p hpβ hMd R K Nprev hH hA hL hjM t ht l q hl
      obtain ⟨iL, bL⟩ := corrector_small_N_s_for_2_aux_lmInt R p.N l q
          ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t hX (hcc sa.1 sa.2.1) (hcc sb.1 sb.2.1)
          (hcc sc.1 sc.2.1)
        (hcc sm.1 sm.2.1) (hcc sd.1 sd.2.1)
      have ba := (ha p hpβ hNa hNja R K Nprev hH hA hL hjM t ht l q hl).2
      have bb := (hb p hpβ hNb hNjb R K Nprev hH hA hL hjM t ht l q hl).1
      have bc := (hc p hpβ hNc hNjc R K Nprev hH hA hL hjM t ht l q hl).1
      have bm := (hm p hpβ hNm hNjm R K Nprev hH hA hL hjM t ht l q hl).1
      have bd := (hd p hpβ hNd hNjd R K Nprev hH hA hL hjM t ht l q hl).2
      refine ⟨iL, bL.trans ?_⟩
      rw [hXb] at *
      linarith
  have hS : Integrable (fun x ↦
      (if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
        else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)) volume ∧
      |∫ x, (if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
        else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)| ≤
          ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) := by
    rcases eq_or_ne j 1 with rfl | hj1
    · simp only [ite_true]
      have hcoef := fun x ↦ time_rates_force_ends_ring_s_cyl_0_aux_vcoef Pr p R Nprev t x
      have hL1 : (insertionForce Pr p R Nprev).om.L = 1 := rfl
      have hmode : ∀ (l : ℕ) (q : Fin 2),
          Integrable (fun x ↦ (insertionForce Pr p R Nprev).om.g l q t x *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x)) volume ∧
          |∫ x, (insertionForce Pr p R Nprev).om.g l q t x *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤ Xb / T := by
        intro l q
        by_cases h10 : (l, q) = (1, (0 : Fin 2))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
          have si := ki' p hpβ hMi R K Nprev hH hA hL t ht 1 0 le_rfl
          refine ⟨((hcc si.1 si.2.1).1.mul (hphc 1 0)).integrable_of_hasCompactSupport
              (hcc si.1 si.2.1).2.mul_right, ?_⟩
          rw [hXb]; exact (hi p hpβ hNi hNji R K Nprev hH hA hL hjM t ht 1 0 le_rfl).1
        · have e :
              (fun x ↦ (insertionForce Pr p R Nprev).om.g l q t x *
                Real.cos (Layer.Pres2.phase R.X p.N l q t x)) =
              fun _ ↦ 0 := by cas
          rw [e, integral_zero, abs_zero]
          exact ⟨integrable_zero _ _ _, hXT⟩
      have e : (fun x ↦ Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x) = fun x ↦
          ∑ l ∈ Finset.range 2, ∑ q : Fin 2,
            (insertionForce Pr p R Nprev).om.g l q t x *
              Real.cos (Layer.Pres2.phase R.X p.N l q t x) := by
        rfl
      rw [e]
      refine ⟨integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hmode l q).1, ?_⟩
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hmode l q).1]
      calc |∑ l ∈ Finset.range 2, ∫ x, ∑ q : Fin 2,
              (insertionForce Pr p R Nprev).om.g l q t x *
                Real.cos (Layer.Pres2.phase R.X p.N l q t x)|
          ≤ ∑ l ∈ Finset.range 2, |∫ x, ∑ q : Fin 2,
              (insertionForce Pr p R Nprev).om.g l q t x *
                Real.cos (Layer.Pres2.phase R.X p.N l q t x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range 2, ∑ _ : Fin 2, (Xb / T) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [integral_finsetSum _ fun q _ ↦ (hmode l q).1]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ (hmode l q).2)
        _ = 2 * 2 * (Xb / T) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                Finset.card_range, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) := by gcongr
    · simp only [ite_eq_right hj1]
      have hj2 : 2 ≤ j := by omega
      obtain ⟨-, -, -, hLF, -, -, -, hbF⟩ := piece_bands_ring Pr p R Nprev (j - 1) (by omega)
      have hmode : ∀ (l : ℕ) (q : Fin 2),
          Integrable (fun x ↦ (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x)) volume ∧
          |∫ x, (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤ Xb / T := by
        intro l q
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · have e :
              (fun x ↦ (Ftilde Pr p R Nprev (j - 1)).om.g 0 q t x *
                Real.cos (Layer.Pres2.phase R.X p.N 0 q t x)) =
              fun _ ↦ 0 := by cas
          rw [e, integral_zero, abs_zero]
          exact ⟨integrable_zero _ _ _, hXT⟩
        · have sf := kf' hj2 p hpβ hMf R K Nprev hH hA hL (by omega) t ht l q hl
          refine ⟨((hcc sf.1 sf.2).1.mul (hphc l q)).integrable_of_hasCompactSupport
              (hcc sf.1 sf.2).2.mul_right, ?_⟩
          rw [hXb]; exact hf' hj2 p hpβ hNf hNjf R K Nprev hH hA hL (by omega) t ht l q hl
      have e : (fun x ↦ -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) = fun x ↦
          -(∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∑ q : Fin 2,
            (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
              Real.cos (Layer.Pres2.phase R.X p.N l q t x)) := by
        rfl
      rw [e]
      have iS : Integrable (fun x ↦
          ∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∑ q : Fin 2,
          (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x)) volume :=
        integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hmode l q).1
      refine ⟨iS.neg, ?_⟩
      rw [integral_neg, abs_neg, integral_finsetSum _ fun l _ ↦
          integrable_finsetSum _ fun q _ ↦ (hmode l q).1]
      have hcard : (((Ftilde Pr p R Nprev (j - 1)).om.L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.M + 1 := by
        have h2 : 2 ^ (j - 1 + 1) ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : ((Ftilde Pr p R Nprev (j - 1)).om.L : ℝ) ≤ (2 : ℝ) ^ p.M := by
          exact_mod_cast hLF.trans h2
        push_cast; linarith
      calc |∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∫ x, ∑ q : Fin 2,
              (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
                Real.cos (Layer.Pres2.phase R.X p.N l q t x)|
          ≤ ∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), |∫ x, ∑ q : Fin 2,
              (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
                Real.cos (Layer.Pres2.phase R.X p.N l q t x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∑ _ : Fin 2, (Xb / T) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [integral_finsetSum _ fun q _ ↦ (hmode l q).1]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ (hmode l q).2)
        _ = (((Ftilde Pr p R Nprev (j - 1)).om.L + 1 : ℕ) : ℝ) * 2 * (Xb / T) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                Finset.card_range, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) := by gcongr
  obtain ⟨-, hLp, -⟩ := piece_bands_ring Pr p R Nprev j hj
  have hcardL : (((piece Pr p R Nprev j).om.L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.M + 1 := by
    have h2 : 2 ^ j ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) hjM
    have : ((piece Pr p R Nprev j).om.L : ℝ) ≤ (2 : ℝ) ^ p.M := by exact_mod_cast hLp.trans h2
    push_cast; linarith
  have iLsum : Integrable (fun x ↦
      ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
      LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t x) volume :=
    integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hLm l q).1
  rw [integral_add hS.1 iLsum, integral_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun q _ ↦ (hLm l q).1]
  calc |(∫ x, (if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
          else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)) +
          ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∫ x, ∑ q : Fin 2,
            LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
              ((piece Pr p R Nprev j).om.g l q t) t x|
      ≤ |∫ x, (if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
          else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)| +
          |∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∫ x, ∑ q : Fin 2,
            LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
              ((piece Pr p R Nprev j).om.g l q t) t x| :=
        abs_add_le _ _
    _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) +
          ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2, 5 * (Xb / T) := by
        refine add_le_add hS.2 ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ ↦ ?_))
        rw [integral_finsetSum _ fun q _ ↦ (hLm l q).1]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ (hLm l q).2)
    _ = ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) + (((piece Pr p R Nprev j).om.L + 1 : ℕ) : ℝ) *
        10 * (Xb / T) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) + ((2 : ℝ) ^ p.M + 1) * 10 * (Xb / T) := by gcongr
    _ = ((2 : ℝ) ^ p.M + 1) * 12 * (Xb / T) := by ring

/-- The time derivative of the correction coefficient is at most `ν growth θ_seed N ^ (-Kexp)`. -/
private theorem corrector_small_N_s_for_2_aux_cprime (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N →
      ∀ t ∈ Icc B.tIn B.τ,
        |derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t) t| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((Mβ : ℝ) + 1) * (((2 : ℝ) ^ Mβ + 1) * 12) := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTdef]; positivity
  obtain ⟨N1, hdj⟩ := corrector_small_N_s_for_2_aux_dj g Pr β Cg hCg Kexp T hT
  have hdj' : ∀ j : ℕ, ∃ Nj : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → N1 ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N →
      ∀ t ∈ Icc B.tIn B.τ, j ≤ p.M →
        |∫ x, ((if j = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)| ≤
          ((2 : ℝ) ^ p.M + 1) * 12 *
            (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨Nj, h⟩ := hdj j hj
      exact ⟨Nj, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Nj hNj using hdj'
  obtain ⟨N3, hN3⟩ := Layer.corrector_small_aux_unifN Nj (Mβ + 1)
  refine ⟨max N1 N3, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hL t ht
  have hG := hH.gauge
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN3' : N3 ≤ p.N := (le_max_right _ _).trans hpN
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hD := fun (j : ℕ) (hj : 1 ≤ j) ↦
      corrector_small_N_s_for_2_aux_dint Pr β Cg p hpβ R K Nprev hH hL j hj
  have heq : ∀ τ ∈ Icc B.tIn B.τ, corrCoeffN Pr p R Nprev τ =
      -(∑ j ∈ Finset.range p.M, ∫ x,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) τ x) := by
    intro τ hτ
    unfold corrCoeffN corrCoeffR
    congr 1
    have h1 : (fun x ↦ omegaPiecesR Pr p R Nprev τ x) =
        fun x ↦ ∑ j ∈ Finset.range p.M,
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) τ x := by
      rfl
    rw [show (∫ x, omegaPiecesR Pr p R Nprev τ x) = ∫ x,
        (fun x ↦ omegaPiecesR Pr p R Nprev τ x) x from rfl, h1]
    exact integral_finsetSum _ fun j _ ↦ (hD (j + 1) (Nat.succ_pos j) τ hτ).1
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range p.M) fun j _ ↦
    (hD (j + 1) (Nat.succ_pos j) t ht).2.2
  have hder := hsum.neg.congr_of_mem (fun τ hτ ↦ heq τ hτ) ht
  obtain ⟨Xb, hXb⟩ : ∃ Xb : ℝ, Xb = B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨hNpos, -, hν0, -⟩ := env_basic_pos p R hG hA 1 t ht
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hXb0 : 0 ≤ Xb := by rw [hXb]; positivity
  rcases eq_or_lt_of_le ht.1 with hEq | hlt
  · have hz : derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t) t = 0 := by
      apply derivWithin_zero_of_not_accPt
      rw [← hEq, Set.Icc_self, accPt_principal_iff_nhdsWithin, Set.sdiff_self, nhdsWithin_empty]
      exact fun h ↦ h.ne rfl
    rw [hz, abs_zero, ← hXb]; exact hXb0
  have hder' : HasDerivWithinAt (corrCoeffN Pr p R Nprev) _ (Icc B.tIn t) t :=
    hder.mono (Set.Icc_subset_Icc_right ht.2)
  rw [hder'.derivWithin (uniqueDiffOn_Icc hlt t ⟨hlt.le, le_rfl⟩), abs_neg]
  rw [← hXb]
  calc |∑ j ∈ Finset.range p.M, ∫ x,
        ((if (j + 1) = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev ((j + 1) - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev (j + 1)).th.g l q t)
                ((piece Pr p R Nprev (j + 1)).om.g l q t) t x)|
      ≤ ∑ j ∈ Finset.range p.M, |∫ x,
        ((if (j + 1) = 1 then Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev ((j + 1) - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev (j + 1)).th.g l q t)
                ((piece Pr p R Nprev (j + 1)).om.g l q t) t x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ p.M + 1) * 12 * (Xb / T) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [hXb]
        exact hNj (j + 1) (by omega) p hpβ hN1
          ((hN3 (j + 1) (by have := Finset.mem_range.mp hj; omega)).trans hN3') R K
            Nprev hH hA hL t ht
          (by have := Finset.mem_range.mp hj; omega)
    _ = (p.M : ℝ) * (((2 : ℝ) ^ p.M + 1) * 12 * (Xb / T)) := by norm_num
    _ ≤ ((Mβ : ℝ) + 1) * (((2 : ℝ) ^ Mβ + 1) * 12 * (Xb / T)) := by
        rw [hM]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Xb := by rw [hTdef]; field_simp

/-- The corrector is small on the ring: for every `Kexp`, past a threshold in `N`, the correction
coefficient and its time derivative are at most `ν growth θ_seed N ^ (-Kexp)` at every time of the
stage. -/
theorem corrector_small_N (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |corrCoeffN Pr p R Nprev t| ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^
            (-(Kexp : ℝ)) ∧
        |derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t) t| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) := by
  classical
  obtain ⟨N1, h1⟩ := corrector_small_N_s_pot_4_aux_c g Pr β Cg hCg Kexp
  obtain ⟨N2, h2⟩ := corrector_small_N_s_for_2_aux_cprime g Pr β Cg hCg Kexp
  refine ⟨max N1 N2, fun p hpβ hpN κ B R K Nprev hH hA t ht ↦ ?_⟩
  have hL := firstOrderHypRing_of_recipeHyp p R _ _ _ hH
  exact ⟨h1 p hpβ ((le_max_left _ _).trans hpN) R K Nprev hH hA hL t ht,
    h2 p hpβ ((le_max_right _ _).trans hpN) R K Nprev hH hA hL t ht⟩

end EulerBlowup.Ring.Layer
