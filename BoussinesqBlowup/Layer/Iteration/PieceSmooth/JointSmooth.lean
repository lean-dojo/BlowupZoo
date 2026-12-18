/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.TangentCone.Prod

public import BoussinesqBlowup.Layer.Iteration.PieceSmooth.SliceJets

/-!
# Smoothness of the pieces in space and the calculus of joint smoothness

Above a threshold, the coefficients of every piece `j ≥ 1` and of the error `Ftilde j` it passes on
are smooth and compactly supported at every time of the stage (`piece_smooth`). It also sets up
joint smoothness in time and space on `A × ℝ²`: closure under the ring operations, quotients,
reparametrisation, space derivatives, composition with a matrix and Taylor polynomials, and the
same for the coefficients of presentations. For a well formed background the phase, the fields and
the propagators are jointly smooth (`piece_jointSmooth_auxBg`, `piece_jointSmooth_auxProps`), and
the solution operator maps jointly smooth data to jointly smooth envelopes
(`LayerKin.contDiffOn_uncurry_solOp`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The error `Def46.Ft` passed on by piece `j` has smooth slices with jointly continuous jets,
under the hypotheses of `piece_smooth_auxFtParts`. -/
theorem piece_smooth_auxFt (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0) (hwf : B.WellFormed)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    {Z : ℕ → Pres2} (hZ : ∀ i,
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z i).th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z i).th).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z i).om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z i).om).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))))
    (hZs : ∀ i, (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Z i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Z i).om).g l sl t x = 0)) (j : ℕ) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Def46.Ft R N Z j).th).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((Def46.Ft R N Z j).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Def46.Ft R N Z j).om).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w ((((Def46.Ft R N Z j).om).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) := by
  obtain ⟨hT1, hT2, hT3, hT4, hO1, hO2, hO3, hO4, hO5⟩ :=
    piece_smooth_auxFtParts R N hN hwf hr hpos hξ hZ hZs j
  have hTh : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_add hT1 hT2) hT3) hT4
  have hOm : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOmTrig R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOmTrig R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_add
      (Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_add hO1 hO2) hO3) hO4) hO5
  exact ⟨hTh, piece_smooth_auxTO hOm⟩

/-- Above a threshold: `γ* ℓ > 0`, the phase gradient does not vanish on the ball of radius `2γ* ℓ`,
the wave vector stays at least `2 ^ (-1/2)`, and every piece of every family `pieceFam j` is
supported in the closed ball of radius `γ* ℓ` with smooth slices and jointly continuous jets. -/
theorem piece_smooth_auxMain (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      0 < p.gammaStar * p.ell ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        0 < gradSq (R.X t) x) ∧
      (∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) ∧
      (∀ (j i : ℕ), (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        ((pieceFam Pr p R Nprev j i).th).g l sl t x = 0) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
          ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
          ((pieceFam Pr p R Nprev j i).om).g l sl t x = 0)) ∧
      (∀ (j i : ℕ) (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((pieceFam Pr p R Nprev j i).th.g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((pieceFam Pr p R Nprev j i).th.g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ)) ∧
          ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
            (((pieceFam Pr p R Nprev j i).om.g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((pieceFam Pr p R Nprev j i).om.g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Nthr, hThr⟩ := piece_smooth_auxThr β Cg hβ
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH ↦ ?_⟩
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN : p.N ≠ 0 := hNpos.ne'
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hell : 0 < p.ell := p.ell_pos
  have hr : 0 < p.gammaStar * p.ell := mul_pos (by linarith) hell
  have hsmall : K.CX * (p.gammaStar * p.ell) ^ 2 ≤ 1 / 8 := by
    have h1 := hThr p.N hpN hNe
    have hlog : 0 ≤ Real.log p.N := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hL : 0 ≤ p.gauge Cg := Real.rpow_nonneg hlog _
    have hCX : K.CX ≤ p.gauge Cg := hG.CX
    have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
    have hellE : p.ell = p.N ^ (-(2 * β)) := by rw [← hpβ]; rfl
    calc K.CX * (p.gammaStar * p.ell) ^ 2 ≤ p.gauge Cg * (p.gauge Cg * p.ell) ^ 2 := by
          have : (p.gammaStar * p.ell) ^ 2 ≤ (p.gauge Cg * p.ell) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hγ hell.le) 2
          exact mul_le_mul hCX this (by positivity) hL
      _ ≤ 1 / 8 := by rw [hellE]; exact h1
  have hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)), 0 <
      gradSq (R.X t) x :=
    fun t ht ↦ piece_smooth_auxGradSq (hH.phaseHX t ht) hsmall
  have hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ :=
    fun t ht ↦ (hH.stretch t ht).1
  obtain ⟨hΦc, hRc⟩ := piece_smooth_auxProps R hwf hG.Aflat.1 hξ
  have hsub : ∀ t ∈ Icc B.tIn B.τ, seedSupp Pr p R t ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    fun t ht ↦ ((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).2).trans
      Metric.ball_subset_closedBall
  have hFs : ∀ (j i : ℕ), (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      ((pieceFam Pr p R Nprev j i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        ((pieceFam Pr p R Nprev j i).om).g l sl t x = 0) := by
    intro j i
    by_cases hij : i ≤ j
    · rw [(pieceFam_stable Pr p R Nprev j i).1 hij]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
      · constructor
        · intro t ht l sl x hx
          have h := ((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).1 i hi l sl).1
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub t ht (h hm))
        · intro t ht l sl x hx
          have h := ((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).1 i hi l sl).2.1
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub t ht (h hm))
    · rw [(pieceFam_stable Pr p R Nprev j i).2 (not_le.mp hij)]
      exact ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  have hseed : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((seedMode Pr p).th).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((seedMode Pr p).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((seedMode Pr p).om).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w ((((seedMode Pr p).om).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
      (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
    constructor
    · intro l sl
      by_cases hc : l = 1 ∧ sl = 0
      · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (Analysis.Reg_auxD_xonly hf)
      · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (Analysis.Reg_auxD_zero2 _)
    · intro _ _
      exact Analysis.Reg_auxD_zero2 _
  have hramp : ContinuousOn (ramp Pr B Nprev) (Icc B.tIn B.τ) :=
    (Pr.hw.smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hmain :
      ∀ l sl,
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((mainPiece Pr p R Nprev).th.g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((mainPiece Pr p R Nprev).th.g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) ∧
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((mainPiece Pr p R Nprev).om.g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((mainPiece Pr p R Nprev).om.g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) := by
    intro l sl
    obtain ⟨h1, h2⟩ := piece_smooth_auxSol R p.N hΦc hRc hseed.1 hseed.2 l sl
    have h1' := Analysis.Reg_auxD_param (g := fun (pp : ℝ × ℝ) x ↦
        (solOp R p.N pp.2 (seedMode Pr p)).th.g l sl pp.1 x)
      ((continuousOn_id.prodMk continuousOn_const : ContinuousOn
        (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
      (fun t ht ↦ mk_mem_prod ht htIn) h1
    have h2' := Analysis.Reg_auxD_param (g := fun (pp : ℝ × ℝ) x ↦
        (solOp R p.N pp.2 (seedMode Pr p)).om.g l sl pp.1 x)
      ((continuousOn_id.prodMk continuousOn_const : ContinuousOn
        (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
      (fun t ht ↦ mk_mem_prod ht htIn) h2
    exact ⟨Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; rfl) (Analysis.Reg_auxD_smul hramp h1'),
      Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; rfl) (Analysis.Reg_auxD_smul hramp h2')⟩
  have hFam : ∀ (j i : ℕ) (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((pieceFam Pr p R Nprev j i).th.g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((pieceFam Pr p R Nprev j i).th.g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) ∧
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((pieceFam Pr p R Nprev j i).om.g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((pieceFam Pr p R Nprev j i).om.g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ)) := by
    intro j
    induction j with
    | zero => intro i l sl; exact ⟨Analysis.Reg_auxD_zero2 _, Analysis.Reg_auxD_zero2 _⟩
    | succ j ih =>
        intro i l sl
        by_cases h1 : i ≤ j
        · have e : pieceFam Pr p R Nprev (j + 1) i =
              pieceFam Pr p R Nprev j i := by simp [pieceFam, h1]
          rw [e]; exact ih i l sl
        · by_cases h2 : i = j + 1
          · by_cases h3 : j = 0
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  mainPiece Pr p R Nprev := by simp [pieceFam, h2, h3]
              rw [e]; exact hmain l sl
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  Def46.nextPiece R p.N (pieceFam Pr p R Nprev j) j := by simp [pieceFam, h2, h3]
              rw [e]
              have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
                  ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
                    ((((pieceFam Pr p R Nprev j i).th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
                  ContinuousOn (fun qz : ℝ × R2 ↦
                    iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j i).th).g l sl) qz.1) qz.2)
                  (Icc B.tIn B.τ ×ˢ univ))) ∧
                  (∀ (l : ℕ) (sl : Fin 2),
                    ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
                      ((((pieceFam Pr p R Nprev j i).om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
                  ContinuousOn (fun qz : ℝ × R2 ↦
                    iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j i).om).g l sl) qz.1) qz.2)
                  (Icc B.tIn B.τ ×ˢ univ))) :=
                fun i ↦ ⟨fun l sl ↦ (ih i l sl).1, fun l sl ↦ (ih i l sl).2⟩
              have hF := piece_smooth_auxFt R p.N hN hwf hr hpos hξ hZ (hFs j) j
              have hFsupp : (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
                  ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
                  ((Def46.Ft R p.N (pieceFam Pr p R Nprev j) j).th).g l sl t x = 0) ∧
                  (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
                    ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
                    ((Def46.Ft R p.N (pieceFam Pr p R Nprev j) j).om).g l sl t x = 0) := by
                constructor
                · intro t ht
                  exact (Ft_eq_zero_off R p.N
                      (K := Metric.closedBall (0 : R2) (p.gammaStar * p.ell))
                    Metric.isClosed_closedBall (fun i ↦ ⟨(hFs j i).1 t ht, (hFs j i).2 t ht⟩) j).1
                · intro t ht
                  exact (Ft_eq_zero_off R p.N
                      (K := Metric.closedBall (0 : R2) (p.gammaStar * p.ell))
                    Metric.isClosed_closedBall (fun i ↦ ⟨(hFs j i).1 t ht, (hFs j i).2 t ht⟩) j).2
              exact piece_smooth_auxDuh R p.N hwf (fun s hs t ht ↦ hH.deform s hs t ht) hΦc hRc
                (Analysis.Reg_auxD_P_neg hF.1) (Analysis.Reg_auxD_P_neg hF.2)
                ⟨fun t ht l sl x hx ↦ by
                  change -(_ : ℝ) = 0; rw [hFsupp.1 t ht l sl x hx, neg_zero],
                 fun t ht l sl x hx ↦ by
                   change -(_ : ℝ) = 0; rw [hFsupp.2 t ht l sl x hx, neg_zero]⟩ l sl
          · have e : pieceFam Pr p R Nprev (j + 1) i = Pres2.zero := by simp [pieceFam, h1, h2]
            rw [e]; exact ⟨Analysis.Reg_auxD_zero2 _, Analysis.Reg_auxD_zero2 _⟩
  exact ⟨hr, hpos, hξ, hFs, hFam⟩

/-- Above a threshold, each term of the error passed on by piece `j` of `pieceFam j` has smooth
slices with jointly continuous jets. -/
theorem piece_smooth_auxRows (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → ∀ j : ℕ,
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          (((Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1)
          qz.2) (Icc B.tIn B.τ ×ˢ univ))) ∧
        (∀ (l : ℕ) (sl : Fin 2),
          ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
            (((Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          (((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
        (∀ (l : ℕ) (sl : Fin 2),
          ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
            (((Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          (((Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1)
          qz.2) (Icc B.tIn B.τ ×ˢ univ))) ∧
        (∀ (l : ℕ) (sl : Fin 2),
          ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
            (((Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          (((Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
        (∀ (l : ℕ) (sl : Fin 2),
          ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
            (((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          (((Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev j) j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w
          (((Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev j) j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  obtain ⟨Nthr, hM⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH j ↦ ?_⟩
  obtain ⟨hr, hpos, hξ, hFs, hFam⟩ := hM p hpβ hpN R K Nprev hG hH
  have hN : p.N ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge).ne'
  have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((pieceFam Pr p R Nprev j i).th).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j i).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          ((((pieceFam Pr p R Nprev j i).om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j i).om).g l sl) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ))) :=
    fun i ↦ ⟨fun l sl ↦ (hFam j i l sl).1, fun l sl ↦ (hFam j i l sl).2⟩
  exact piece_smooth_auxFtParts R p.N hN hH.wf hr hpos hξ hZ (hFs j) j

/-- Above a threshold, for every `j ≥ 1` the coefficients of piece `j` and of the error `Ftilde j`
it passes on are smooth and compactly supported at every time of the stage. -/
theorem piece_smooth (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (ContDiff ℝ ∞ ((piece Pr p R Nprev j).th.g l q t) ∧
          HasCompactSupport ((piece Pr p R Nprev j).th.g l q t)) ∧
        (ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) ∧
          HasCompactSupport ((piece Pr p R Nprev j).om.g l q t)) ∧
        (ContDiff ℝ ∞ ((Ftilde Pr p R Nprev j).th.g l q t) ∧
          HasCompactSupport ((Ftilde Pr p R Nprev j).th.g l q t)) ∧
        (ContDiff ℝ ∞ ((Ftilde Pr p R Nprev j).om.g l q t) ∧
          HasCompactSupport ((Ftilde Pr p R Nprev j).om.g l q t)) := by
  obtain ⟨Nthr, hM⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH ↦ ?_⟩
  obtain ⟨hr, hpos, hξ, hFs, hFam⟩ := hM p hpβ hpN R K Nprev hG hH
  have hwf := hH.wf
  have hN : p.N ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge).ne'
  have hsub : ∀ t ∈ Icc B.tIn B.τ, seedSupp Pr p R t ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    fun t ht ↦ ((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).2).trans
      Metric.ball_subset_closedBall
  intro j hj t ht l q
  have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((pieceFam Pr p R Nprev j i).th).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j i).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
          ((((pieceFam Pr p R Nprev j i).om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j i).om).g l sl) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ))) :=
    fun i ↦ ⟨fun l sl ↦ (hFam j i l sl).1, fun l sl ↦ (hFam j i l sl).2⟩
  have hF := piece_smooth_auxFt R p.N hN hwf hr hpos hξ hZ (hFs j) j
  have hcs : ∀ {g : R2 → ℝ}, tsupport g ⊆ seedSupp Pr p R t → HasCompactSupport g := fun hg ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
      (isClosed_tsupport _)
      (hg.trans (hsub t ht))
  obtain ⟨s1, s2, s3, s4⟩ := (layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).1 j hj l q
  exact ⟨⟨(hFam j j l q).1.1 t ht, hcs s1⟩, ⟨(hFam j j l q).2.1 t ht, hcs s2⟩,
    ⟨(hF.1 l q).1 t ht, hcs s3⟩, ⟨(hF.2 l q).1 t ht, hcs s4⟩⟩

/-- `Function.uncurry g` is `p ↦ g p.1 p.2`. -/
theorem piece_jointSmooth_auxJ_unc {α : Type*} (g : α → R2 → ℝ) : Function.uncurry g = fun p ↦
    g p.1 p.2 := by rfl

/-- A smooth function of the parameter alone is jointly smooth. -/
theorem piece_jointSmooth_auxJ_const {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} {c : α → ℝ}
    (hc : ContDiffOn ℝ ∞ c A) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun (a : α) (_ : R2) ↦ c a)) (A ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact hc.comp contDiffOn_fst (fun q hq ↦ (mem_prod.1 hq).1)

/-- A smooth function of `x` alone is jointly smooth. -/
theorem piece_jointSmooth_auxJ_xonly {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} {φ : R2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : α) (x : R2) ↦ φ x)) (A ×ˢ univ) := by fun_prop

/-- The zero function is jointly smooth. -/
theorem piece_jointSmooth_auxJ_zero2 {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (A : Set α) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : α) (_ : R2) ↦ (0 : ℝ))) (A ×ˢ univ) := by fun_prop

/-- Joint smoothness on `A × ℝ²` is closed under sums. -/
theorem piece_jointSmooth_auxJ_add {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {A : Set α}
    {f g : α → R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry (f)) (A ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ f a x + g a x)) (A ×ˢ univ) := by fun_prop

/-- Joint smoothness on `A × ℝ²` is closed under differences. -/
theorem piece_jointSmooth_auxJ_sub {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {A : Set α}
    {f g : α → R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry (f)) (A ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ f a x - g a x)) (A ×ˢ univ) := by fun_prop

/-- Joint smoothness on `A × ℝ²` is closed under products. -/
theorem piece_jointSmooth_auxJ_mul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {A : Set α}
    {f g : α → R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry (f)) (A ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ f a x * g a x)) (A ×ˢ univ) := by fun_prop

/-- Joint smoothness on `A × ℝ²` is closed under negation. -/
theorem piece_jointSmooth_auxJ_neg {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {A : Set α}
    {g : α → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ -g a x)) (A ×ˢ univ) := by fun_prop

/-- A smooth function of the parameter times a jointly smooth function is jointly smooth. -/
theorem piece_jointSmooth_auxJ_smul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} {c : α → ℝ}
    {g : α → R2 → ℝ} (hc : ContDiffOn ℝ ∞ c A)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ c a * g a x)) (A ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact (hc.comp contDiffOn_fst (fun q hq ↦ (mem_prod.1 hq).1)).mul hg

/-- Joint smoothness on `A × ℝ²` is closed under finite sums. -/
theorem piece_jointSmooth_auxJ_sum {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} (s : Finset ι)
    {F : ι → α → R2 → ℝ}
    (hF : ∀ k ∈ s, ContDiffOn ℝ ∞ (Function.uncurry (F k)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ ∑ k ∈ s, F k a x)) (A ×ˢ univ) := by fun_prop

/-- Joint smoothness is kept by division by a constant. -/
private theorem piece_jointSmooth_auxJ_divc {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    {g : α → R2 → ℝ}
    (d : ℝ) (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ g a x / d)) (A ×ˢ univ) := by fun_prop

/-- A quotient of jointly smooth functions with nonvanishing denominator is jointly smooth. -/
theorem piece_jointSmooth_auxJ_div {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {A : Set α}
    {f D : α → R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry (f)) (A ×ˢ univ))
    (hD : ContDiffOn ℝ ∞ (Function.uncurry (D)) (A ×ˢ univ)) (hD0 : ∀ a ∈ A, ∀ x, D a x ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ f a x / D a x)) (A ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact hf.div hD (fun q hq ↦ hD0 q.1 (mem_prod.1 hq).1 q.2)

/-- Joint smoothness on `A × ℝ²` transfers to a function equal to it on each slice over `A`. -/
theorem piece_jointSmooth_auxJ_congr {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} {F G : α → R2 → ℝ}
    (hFG : ∀ a ∈ A, G a = F a) (hF : ContDiffOn ℝ ∞ (Function.uncurry (F)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (G)) (A ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact hF.congr (fun q hq ↦ by show G q.1 q.2 = F q.1 q.2; rw [hFG q.1 (mem_prod.1 hq).1])

/-- Reparametrising by a smooth map `B → A` keeps joint smoothness. -/
theorem piece_jointSmooth_auxJ_param {α γ : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup γ]
    [NormedSpace ℝ γ] {A : Set α} {B : Set γ} {g : α → R2 → ℝ} {φm : γ → α}
    (hπ : ContDiffOn ℝ ∞ φm B)
    (hπB : MapsTo φm B A) (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun b x ↦ g (φm b) x)) (B ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact hg.comp ((hπ.comp contDiffOn_fst (fun q hq ↦ (mem_prod.1 hq).1)).prodMk contDiffOn_snd)
    (fun q hq ↦ ⟨hπB (mem_prod.1 hq).1, mem_univ _⟩)

/-- The space derivative in a fixed direction of a jointly smooth function is jointly smooth, when
`A` has unique derivatives. -/
theorem piece_jointSmooth_auxJ_fderiv {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    (hA : UniqueDiffOn ℝ A) {g : α → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) (v : R2) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ fderiv ℝ (g a) x v)) (A ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  set G : α × R2 → ℝ := fun z ↦ g z.1 z.2
  set S : Set (α × R2) := A ×ˢ univ
  have hU : UniqueDiffOn ℝ S := hA.prod uniqueDiffOn_univ
  have h1 : ∀ a ∈ A, ∀ x : R2,
      HasFDerivAt (g a) ((fderivWithin ℝ G S (a, x)).comp (ContinuousLinearMap.inr ℝ α R2)) x := by
    intro a ha x
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G S (a, x)) S (a, x) :=
      (hg.differentiableOn (by simp) (a, x) ⟨ha, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : R2 ↦ ((a, y) : α × R2))
        (ContinuousLinearMap.inr ℝ α R2) univ x :=
      (hasFDerivAt_prodMk_right a x).hasFDerivWithinAt
    exact (hd.comp x h2 (fun y _ ↦ ⟨ha, mem_univ _⟩)).hasFDerivAt_of_univ
  have hD : ContDiffOn ℝ ∞ (fun z ↦
      (fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ α R2) v) S :=
    (((contDiffOn_infty_iff_fderivWithin hU).1 hg).2.clm_comp contDiffOn_const).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨a, x⟩ ⟨ha, -⟩
  change fderiv ℝ (g a) x v = _
  rw [(h1 a ha x).fderiv]

/-- Space partial derivatives of a jointly smooth function are jointly smooth. -/
theorem piece_jointSmooth_auxJ_pderiv {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    (hA : UniqueDiffOn ℝ A) {g : α → R2 → ℝ} (i : Fin 2)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ ∂[i] (g a) x)) (A ×ˢ univ) :=
  piece_jointSmooth_auxJ_fderiv hA hg (EuclideanSpace.single i (1 : ℝ))

/-- A coordinate `x_k` is jointly smooth. -/
theorem piece_jointSmooth_auxJ_coord {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (A : Set α) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun qz : α × R2 ↦ qz.2 k) (A ×ˢ univ) := by fun_prop

/-- Composing in space with a matrix depending smoothly on the parameter keeps joint smoothness. -/
private theorem piece_jointSmooth_auxJ_comp {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {A : Set α}
    {F : α → R2 → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry (F)) (A ×ˢ univ)) {Z : α → Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun a ↦ Z a i j) A) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun a x ↦ F a (Analysis.linMap (Z a) x))) (A ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  have hc : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun qz : α × R2 ↦ qz.2 k) (A ×ˢ univ) :=
    fun k ↦ piece_jointSmooth_auxJ_coord A k
  have hZ' : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun qz : α × R2 ↦ Z qz.1 i j) (A ×ˢ univ) := fun i j ↦
    (hZ i j).comp contDiffOn_fst (fun q hq ↦ (mem_prod.1 hq).1)
  have hL : ContDiffOn ℝ ∞ (fun qz : α × R2 ↦ Analysis.linMap (Z qz.1) qz.2) (A ×ˢ univ) := by
    rw [contDiffOn_piLp]
    intro k
    fin_cases k
    · simpa [Analysis.linMap] using ((hZ' 0 0).mul (hc 0)).add ((hZ' 0 1).mul (hc 1))
    · simpa [Analysis.linMap] using ((hZ' 1 0).mul (hc 0)).add ((hZ' 1 1).mul (hc 1))
  exact hF.comp (contDiffOn_fst.prodMk hL) (fun q hq ↦ ⟨(mem_prod.1 hq).1, mem_univ _⟩)

/-- Taylor polynomials at the origin of a jointly smooth function on `[a, b] × ℝ²` are jointly
smooth. -/
theorem piece_jointSmooth_auxJ_taylor {a b : ℝ} {F : ℝ → R2 → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry (F)) (Icc a b ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun (t : ℝ) (x : R2) ↦ Analysis.taylorTrunc k (F t) x))
      (Icc a b ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  have hm : ∀ j i : ℕ, ContDiffOn ℝ ∞ (fun t ↦ Analysis.mixedPartial j i (F t) 0) (Icc a b) :=
    fun j i ↦
    (Kit.iterPartial_slice_contDiffOn F a b hF []).2 j i
  have hc : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦ qz.2 k) (Icc a b ×ˢ univ) :=
    fun k ↦ piece_jointSmooth_auxJ_coord (Icc a b) k
  simp only [Analysis.taylorTrunc]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((((hc 0).pow _).mul ((hc 1).pow _)).div_const _).mul
    ((hm j (i - j)).comp contDiffOn_fst (fun q hq ↦ (mem_prod.1 hq).1))

/-- The truncated coefficients `coef` of a presentation with jointly smooth `g` are jointly
smooth. -/
theorem piece_jointSmooth_auxJ_P_coef {J : Set ℝ} {P : Analysis.Pres}
    (hP : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l s)) (J ×ˢ univ))
    (l : ℕ) (s : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (P.coef l s)) (J ×ˢ univ) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  change ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦ P.coef l s qz.1 qz.2) _
  by_cases h : l ≤ P.L
  · simp only [Analysis.Pres.coef, ite_eq_left h]; exact hP l s
  · simp only [Analysis.Pres.coef, ite_eq_right h]; exact contDiffOn_const

/-- A sum of presentations with jointly smooth coefficients has jointly smooth coefficients. -/
theorem piece_jointSmooth_auxJ_P_add {J : Set ℝ} {P Q : Analysis.Pres}
    (hP : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l s)) (J ×ˢ univ))
    (hQ : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (Q.g l s)) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Analysis.Pres.add P Q).g l s))
      (J ×ˢ univ) := by
  intro l s
  have h1 := piece_jointSmooth_auxJ_P_coef hP l s
  have h2 := piece_jointSmooth_auxJ_P_coef hQ l s
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact h1.add h2

/-- Negation keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxJ_P_neg {J : Set ℝ} {P : Analysis.Pres}
    (hP : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l s)) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Analysis.Pres.neg P).g l s))
      (J ×ˢ univ) := by
  fun_prop [Analysis.Pres.neg]

/-- Multiplication by a jointly smooth function keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxJ_P_smulFun {J : Set ℝ} {P : Analysis.Pres} {a : ℝ → R2 → ℝ}
    (ha : ContDiffOn ℝ ∞ (Function.uncurry (a)) (J ×ˢ univ))
    (hP : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l s)) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Analysis.Pres.smulFun a P).g l s))
      (J ×ˢ univ) := by
  fun_prop [Analysis.Pres.smulFun]

/-- `Ppos` keeps jointly smooth coefficients. -/
theorem piece_jointSmooth_auxJ_P_Ppos {J : Set ℝ} {P : Analysis.Pres}
    (hP : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l s)) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Analysis.Pres.Ppos P).g l s))
      (J ×ˢ univ) := by
  intro l s
  simp only [piece_jointSmooth_auxJ_unc] at *
  change ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦ (Analysis.Pres.Ppos P).g l s qz.1 qz.2) _
  by_cases h : l = 0
  · simp only [Analysis.Pres.Ppos, ite_eq_left h]; exact contDiffOn_const
  · simp only [Analysis.Pres.Ppos, ite_eq_right h]; exact hP l s

/-- The product of presentations with jointly smooth coefficients has jointly smooth
coefficients. -/
theorem piece_jointSmooth_auxJ_P_mul {J : Set ℝ} {P Q : Analysis.Pres}
    (hP : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (P.g l s)) (J ×ˢ univ))
    (hQ : ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (Q.g l s)) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Analysis.Pres.mul P Q).g l s))
      (J ×ˢ univ) := by
  intro l s
  simp only [piece_jointSmooth_auxJ_unc] at *
  change ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦ (Analysis.Pres.mul P Q).g l s qz.1 qz.2) _
  dsimp only [Analysis.Pres.mul]
  apply ContDiffOn.sum; intro l₁ _
  apply ContDiffOn.sum; intro l₂ _
  have hA : ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦
      (P.g l₁ 0 qz.1 qz.2 * Q.g l₂ 1 qz.1 qz.2 + P.g l₁ 1 qz.1 qz.2 * Q.g l₂ 0 qz.1 qz.2) /
        2) (J ×ˢ univ) :=
    (((hP l₁ 0).mul (hQ l₂ 1)).add ((hP l₁ 1).mul (hQ l₂ 0))).div_const _
  have hB : ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦
      ((((l₁ : ℤ) - l₂).sign : ℝ) * (P.g l₁ 0 qz.1 qz.2 * Q.g l₂ 1 qz.1 qz.2 -
        P.g l₁ 1 qz.1 qz.2 * Q.g l₂ 0 qz.1 qz.2)) / 2)
      (J ×ˢ univ) :=
    (contDiffOn_const.mul (((hP l₁ 0).mul (hQ l₂ 1)).sub ((hP l₁ 1).mul (hQ l₂ 0)))).div_const _
  have hC : ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦
      (P.g l₁ 1 qz.1 qz.2 * Q.g l₂ 1 qz.1 qz.2 - P.g l₁ 0 qz.1 qz.2 * Q.g l₂ 0 qz.1 qz.2) /
        2) (J ×ˢ univ) :=
    (((hP l₁ 1).mul (hQ l₂ 1)).sub ((hP l₁ 0).mul (hQ l₂ 0))).div_const _
  have hD : ContDiffOn ℝ ∞ (fun qz : ℝ × R2 ↦
      (P.g l₁ 1 qz.1 qz.2 * Q.g l₂ 1 qz.1 qz.2 + P.g l₁ 0 qz.1 qz.2 * Q.g l₂ 0 qz.1 qz.2) /
        2) (J ×ˢ univ) :=
    (((hP l₁ 1).mul (hQ l₂ 1)).add ((hP l₁ 0).mul (hQ l₂ 0))).div_const _
  have hz : ContDiffOn ℝ ∞ (fun _ : ℝ × R2 ↦ (0 : ℝ)) (J ×ˢ univ) := contDiffOn_const
  by_cases hs : s = 0 <;> by_cases h1 : l₁ + l₂ = l <;> by_cases h2 : ((l₁ : ℤ) - l₂).natAbs = l <;>
    simp only [hs, h1, h2, ite_true, ite_false] <;>
    first
      | exact hA.add hB | exact hA.add hz | exact hz.add hB | exact hz.add hz
      | exact hC.add hD | exact hC.add hz | exact hz.add hD

/-- The dot product of vector presentations with jointly smooth coefficients has jointly smooth
coefficients. -/
theorem piece_jointSmooth_auxJ_P_dot {J : Set ℝ} {U V : Fin 2 → Analysis.Pres}
    (hU : ∀ i l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((U i).g l s)) (J ×ˢ univ))
    (hV : ∀ i l (s : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((V i).g l s)) (J ×ˢ univ)) :
    ∀ l (s : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((Analysis.Pres.dot U V).g l s)) (J ×ˢ univ) :=
  piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_mul (hU 0) (hV 0))
    (piece_jointSmooth_auxJ_P_mul (hU 1) (hV 1))

/-- Each slice of a jointly smooth function is smooth. -/
theorem piece_jointSmooth_auxJ_slice {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} {g : α → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry (g)) (A ×ˢ univ)) :
    ∀ a ∈ A, ContDiff ℝ (⊤ : ℕ∞) (g a) := by
  simp only [piece_jointSmooth_auxJ_unc] at *
  exact fun a ha ↦ hg.comp_contDiff (contDiff_prodMk_right a) fun x ↦ ⟨ha, mem_univ _⟩

/-- For a well formed background the phase polynomials are smooth in time on the stage. -/
private theorem piece_jointSmooth_auxXt (R : RecipeKin κ M B) (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
  Kit.solvesTrunc_contDiffOn M M B.U B.tIn B.τ hwf.smoothU R.Xt R.phase.solves

/-- A phase polynomial whose coefficients are smooth in time is jointly smooth in time and space. -/
theorem contDiffOn_uncurry_poly_eval {S : Set ℝ} {Xt : ℝ → Analysis.Poly M}
    (hXt : ContDiffOn ℝ ∞ Xt S) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Analysis.Poly.eval (Xt t) x)) (S ×ˢ univ) := by
  have hXij : ∀ ij : Analysis.Idx M, ContDiffOn ℝ ∞ (fun t ↦ Xt t ij) S :=
    fun ij ↦ (contDiffOn_pi.1 hXt) ij
  have hXf : ∀ t, (fun x ↦ Analysis.Poly.eval (Xt t) x) = fun x ↦ ∑ ij : Analysis.Idx M,
      (Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    intro t; funext x
    simp only [Analysis.Poly.eval, Analysis.monom]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have h := piece_jointSmooth_auxJ_sum (A := S) (Finset.univ : Finset (Analysis.Idx M))
    (F := fun ij t x ↦
      (Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
      Analysis.monom ij.val.1 ij.val.2 x)
    (fun ij _ ↦ piece_jointSmooth_auxJ_smul ((hXij ij).div_const _)
      (piece_jointSmooth_auxJ_xonly (Analysis.monom_contDiff _ _)))
  exact piece_jointSmooth_auxJ_congr (fun t _ ↦ hXf t) h

/-- For a well formed background the phase `R.X` is jointly smooth on the stage. -/
theorem piece_jointSmooth_auxX (R : RecipeKin κ M B) (hwf : B.WellFormed) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ R.X t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
  contDiffOn_uncurry_poly_eval (piece_jointSmooth_auxXt R hwf)

/-- The coefficients of the phase polynomials and the wave vector are smooth in time on the
stage. -/
theorem piece_jointSmooth_auxxiN (R : RecipeKin κ M B) (hwf : B.WellFormed) :
    (∀ i j : ℕ, ContDiffOn ℝ ∞ (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ R.xiN t) (Icc B.tIn B.τ) := by
  have hXt := piece_jointSmooth_auxXt R hwf
  have hc : ∀ i j : ℕ, ContDiffOn ℝ ∞ (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ) := by
    intro i j
    by_cases h : i + j ≤ M
    · simp only [Analysis.Poly.coeff, dite_eq_left h]; exact (contDiffOn_pi.1 hXt) _
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact contDiffOn_const
  have he : ∀ t, R.xiN t = ((R.Xt t).coeff 1 0) • e 0 + ((R.Xt t).coeff 0 1) • e 1 := by
    intro t
    ext i
    fin_cases i <;> simp [RecipeKin.xiN, Layer.xiN, Analysis.Poly.linVec, e]
  have h : ContDiffOn ℝ ∞ (fun t ↦ ((R.Xt t).coeff 1 0) • e 0 + ((R.Xt t).coeff 0 1) • e 1)
      (Icc B.tIn B.τ) :=
    ((hc 1 0).smul contDiffOn_const).add ((hc 0 1).smul contDiffOn_const)
  exact ⟨hc, h.congr fun t _ ↦ he t⟩

/-- For a well formed background, the temperature, velocity, vorticity and their Taylor polynomials
are jointly smooth on the stage. -/
theorem piece_jointSmooth_auxBg (hwf : B.WellFormed) :
    (ContDiffOn ℝ ∞ (Function.uncurry (B.Th)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.U t x i)) (Icc B.tIn B.τ ×ˢ univ))) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (B.Om)) (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ k : ℕ, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMTh k t x))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (k : ℕ) (i : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMU k t x i))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ k : ℕ, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMOm k t x))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ B.G t i) (Icc B.tIn B.τ)) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  have hTh : (ContDiffOn ℝ ∞ (Function.uncurry (B.Th)) (Icc B.tIn B.τ ×ˢ univ)) := hwf.smoothTh
  have hU :
      ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.U t x i)) (Icc B.tIn B.τ ×ˢ univ)) := by
    intro i
    have h := ((EuclideanSpace.proj i).contDiff (n := ∞)).comp_contDiffOn hwf.smoothU
    simp only [piece_jointSmooth_auxJ_unc]
    simpa [Function.comp_def] using h
  have hOm : (ContDiffOn ℝ ∞ (Function.uncurry (B.Om)) (Icc B.tIn B.τ ×ˢ univ)) := by
    have h := piece_jointSmooth_auxJ_sub (piece_jointSmooth_auxJ_pderiv hAU 0 (hU 1))
        (piece_jointSmooth_auxJ_pderiv hAU 1 (hU 0))
    refine piece_jointSmooth_auxJ_congr (fun t ht ↦ ?_) h
    funext x
    exact hwf.Om_eq t ht x
  have hG : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ B.G t i) (Icc B.tIn B.τ) := by
    have hp : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd j (B.Th t) 0) (Icc B.tIn B.τ) := fun j ↦
      (piece_jointSmooth_auxJ_pderiv hAU j hTh).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun t ht ↦ mk_mem_prod ht (mem_univ (0 : R2)))
    intro i
    have hfun : (fun t ↦ B.G t i) = fun t ↦ pd i (B.Th t) 0 := by
      funext t
      fin_cases i <;> simp [Background.G, e]
    rw [hfun]
    exact hp i
  refine ⟨hTh, hU, hOm, fun k ↦ piece_jointSmooth_auxJ_taylor hTh k, fun k i ↦ ?_,
    fun k ↦ piece_jointSmooth_auxJ_taylor hOm k, hG⟩
  fin_cases i
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by
    funext x; simp [Background.PMU, Analysis.taylorTruncVec])
      (piece_jointSmooth_auxJ_taylor (hU 0) k)
  · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by
    funext x; simp [Background.PMU, Analysis.taylorTruncVec])
      (piece_jointSmooth_auxJ_taylor (hU 1) k)

/-- The flow propagator `Φ` and the amplitude propagator `R̂` are jointly smooth on the square of
the stage. -/
theorem piece_jointSmooth_auxProps (R : RecipeKin κ M B) (hwf : B.WellFormed) (hA : 1 ≤ B.Aflat)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) := by
  obtain ⟨-, -, -, -, -, -, hG⟩ := piece_jointSmooth_auxBg hwf
  obtain ⟨hc, _⟩ := piece_jointSmooth_auxxiN R hwf
  have hD : ContDiffOn ℝ ∞ (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
    (Kit.fderiv_slice_contDiffOn B.U B.tIn B.τ hwf.smoothU).2.comp
      (contDiffOn_id.prodMk contDiffOn_const)
      (fun t ht ↦ mk_mem_prod ht (mem_univ (0 : R2)))
  have hb : ContDiffOn ℝ ∞ (fun t ↦ bCoef R.Xt t) (Icc B.tIn B.τ) :=
    (hc 1 0).congr fun t _ ↦ by simp [bCoef, Layer.xiN, Analysis.Poly.linVec]
  have hGv : ContDiffOn ℝ ∞ (fun t ↦ B.G t) (Icc B.tIn B.τ) := by fun_prop
  have hperp : ContDiffOn ℝ ∞ (fun t ↦ perp (Layer.xiN R.Xt t)) (Icc B.tIn B.τ) := by
    have h : ContDiffOn ℝ ∞ (fun t ↦ (-((R.Xt t).coeff 0 1)) • e 0 + ((R.Xt t).coeff 1 0) • e 1)
        (Icc B.tIn B.τ) :=
      ((hc 0 1).neg.smul contDiffOn_const).add ((hc 1 0).smul contDiffOn_const)
    exact h.congr fun t _ ↦ by simp [perp, Layer.xiN, Analysis.Poly.linVec]
  have hnsq : ContDiffOn ℝ ∞ (fun t ↦ ‖Layer.xiN R.Xt t‖ ^ 2) (Icc B.tIn B.τ) := by
    have h : ContDiffOn ℝ ∞ (fun t ↦ ((R.Xt t).coeff 1 0) ^ 2 + ((R.Xt t).coeff 0 1) ^ 2)
        (Icc B.tIn B.τ) :=
      ((hc 1 0).pow 2).add ((hc 0 1).pow 2)
    refine h.congr fun t _ ↦ ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Layer.xiN, Analysis.Poly.linVec]
  have ha : ContDiffOn ℝ ∞ (fun t ↦ aCoef B R.Xt t) (Icc B.tIn B.τ) := by
    have h := ((hperp.inner ℝ hGv).neg).div (hnsq.mul contDiffOn_const)
      (fun t ht ↦ by
        have h1 : 0 < ‖Layer.xiN R.Xt t‖ := lt_of_lt_of_le (by positivity) (hξ t ht)
        exact mul_ne_zero (pow_ne_zero _ h1.ne') (ne_of_gt (by linarith)))
    exact h
  have hgen : ContDiffOn ℝ ∞ (fun t ↦ B.sigma κ • ampGen (aCoef B R.Xt t) (bCoef R.Xt t))
      (Icc B.tIn B.τ) := by
    obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →ₗ[ℝ] (R2 →L[ℝ] R2), ∀ q, L q = ampGen q.1 q.2 :=
      ⟨{ toFun := fun q ↦ ampGen q.1 q.2,
         map_add' := fun q q' ↦ by ext v i; simp [ampGen]; ring,
         map_smul' := fun c q ↦ by ext v i; simp [ampGen]; ring }, fun q ↦ rfl⟩
    have hamp : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ ampGen q.1 q.2 := by
      have e : (fun q : ℝ × ℝ ↦ ampGen q.1 q.2) = ⇑(LinearMap.toContinuousLinearMap L) :=
        funext fun q ↦ (hL q).symm
      rw [e]
      exact (LinearMap.toContinuousLinearMap L).contDiff
    exact (hamp.comp_contDiffOn (ha.prodMk hb)).const_smul (B.sigma κ)
  exact ⟨Kit.linPropagator_contDiffOn_joint _ _ _ hD R.Phi R.flow,
    Kit.linPropagator_contDiffOn_joint _ _ _ hgen R.Rhat R.prop⟩

/-- The solution operator of a `LayerKin` maps jointly smooth data to jointly smooth envelopes. -/
theorem LayerKin.contDiffOn_uncurry_solOp (K : LayerKin) (N : ℝ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    {P : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.th).g l sl)) (Icc K.B.tIn K.B.τ ×ˢ univ))))
    (hom : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.om).g l sl)) (Icc K.B.tIn K.B.τ ×ˢ univ))))
    (l : ℕ) (q : Fin 2) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) x ↦ (K.solOp N p.2 P).th.g l q p.1 x))
      ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) x ↦ (K.solOp N p.2 P).om.g l q p.1 x))
      ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ)) := by
  have hZ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (K.Phi p.2 p.1) (e j) i)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := by
    intro i j
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K.Phi p.2 p.1)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
      hΦ.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun p hp ↦
        ⟨(mem_prod.1 hp).2, (mem_prod.1 hp).1⟩
    have h := ((EuclideanSpace.proj i).contDiff (n := ∞)).comp_contDiffOn
      (((ContinuousLinearMap.apply ℝ R2 (e j)).contDiff (n := ∞)).comp_contDiffOn h1)
    simpa [Function.comp_def] using h
  have hRe : ∀ i j : Fin 2,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (K.Rhat p.1 p.2) (e j) i)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := by
    fun_prop
  have hcθ := piece_jointSmooth_auxJ_comp (Z := fun p : ℝ × ℝ ↦ fun i j ↦ (K.Phi p.2 p.1) (e j) i)
    (piece_jointSmooth_auxJ_param
      (contDiffOn_snd : ContDiffOn ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
      (fun p hp ↦ (mem_prod.1 hp).2) (piece_jointSmooth_auxJ_P_coef hth l q)) hZ
  have hcω := piece_jointSmooth_auxJ_comp (Z := fun p : ℝ × ℝ ↦ fun i j ↦ (K.Phi p.2 p.1) (e j) i)
    (piece_jointSmooth_auxJ_param
      (contDiffOn_snd : ContDiffOn ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
      (fun p hp ↦ (mem_prod.1 hp).2) (piece_jointSmooth_auxJ_P_coef hom l q)) hZ
  have hexp : ∀ (p : ℝ × ℝ) (x : R2) (k : Fin 2),
      (K.Rhat p.1 p.2 ((P.th.coef l q p.2 (K.backLabel p.1 p.2 x)) • e 0 +
        (P.om.coef l q p.2 (K.backLabel p.1 p.2 x) / (K.B.nu K.κ N * l)) • e 1)) k =
      (K.Rhat p.1 p.2) (e 0) k *
        P.th.coef l q p.2 (Analysis.linMap (fun i j ↦ (K.Phi p.2 p.1) (e j) i) x) +
      (K.Rhat p.1 p.2) (e 1) k *
        (P.om.coef l q p.2 (Analysis.linMap (fun i j ↦ (K.Phi p.2 p.1) (e j) i) x) /
          (K.B.nu K.κ N * l)) := by
    intro p x k
    rw [piece_smooth_auxLinMap, map_add, map_smul, map_smul]
    show ((P.th.coef l q p.2 (K.backLabel p.1 p.2 x)) • (K.Rhat p.1 p.2) (e 0) +
      (P.om.coef l q p.2 (K.backLabel p.1 p.2 x) / (K.B.nu K.κ N * l)) •
        (K.Rhat p.1 p.2) (e 1)) k = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LayerKin.backLabel]
    ring
  constructor
  · have h := piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_smul (hRe 0 0) hcθ)
      (piece_jointSmooth_auxJ_smul (hRe 0 1) (piece_jointSmooth_auxJ_divc (K.B.nu K.κ N * l) hcω))
    refine piece_jointSmooth_auxJ_congr (fun p _ ↦ ?_) h
    funext x
    simp only [LayerKin.solOp, LayerKin.solOpPair]
    exact hexp p x 0
  · have h := piece_jointSmooth_auxJ_smul ((contDiffOn_const (c := K.B.nu K.κ N * l)))
      (piece_jointSmooth_auxJ_add (piece_jointSmooth_auxJ_smul (hRe 1 0) hcθ)
        (piece_jointSmooth_auxJ_smul (hRe 1 1)
          (piece_jointSmooth_auxJ_divc (K.B.nu K.κ N * l) hcω)))
    refine piece_jointSmooth_auxJ_congr (fun p _ ↦ ?_) h
    funext x
    simp only [LayerKin.solOp, LayerKin.solOpPair]
    rw [hexp p x 1]

/-- With jointly smooth propagators, the evolution `solOp R N s P` of a presentation with jointly
smooth coefficients is jointly smooth in `(t, s, x)`. -/
theorem piece_jointSmooth_auxSol (R : RecipeKin κ M B) (N : ℝ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {P : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.th).g l sl)) (Icc B.tIn B.τ ×ˢ univ))))
    (hom : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((P.om).g l sl)) (Icc B.tIn B.τ ×ˢ univ))))
    (l : ℕ) (q : Fin 2) :
    (ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).th.g l q p.1 x))
      ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).om.g l q p.1 x))
      ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ)) :=
  R.layerKin.contDiffOn_uncurry_solOp N hΦ hRh hth hom l q

end Layer
end BoussinesqBlowup
