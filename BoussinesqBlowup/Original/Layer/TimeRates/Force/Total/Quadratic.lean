/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Kit.ParamLinearOp
import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Leak
import CAS.CEGA

/-!
# Time rates of the quadratic term of the good force

Proves the smoothness of the terms of the good force (`time_rates_force_good_smooth`) and bounds
the time derivatives of its quadratic term (`time_rates_force_good_quad`), through the bound on
double phase convolutions (`time_rates_force_good_quad_aux_pc`). Also collects the support and
convolution bounds used for the transport term, such as the derivative bounds of the Taylor
remainder (`time_rates_force_good_transport_aux_remE`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A function that vanishes outside the closed ball of radius `ρ` has its topological support in
that ball. -/
private theorem time_rates_force_good_smooth_aux_tsupp {f : R2 → ℝ} {ρ : ℝ}
    (h : ∀ x ∉ Metric.closedBall (0 : R2) ρ, f x = 0) : tsupport f ⊆ Metric.closedBall 0 ρ :=
  closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx) (h x h'))
    Metric.isClosed_closedBall

/-- The advection `u · ∇g` vanishes outside any set that contains the support of `g`. -/
private theorem time_rates_force_good_smooth_aux_advect_zero_g (u : R2 → R2)
    {g : R2 → ℝ} {K : Set R2}
    (hK : tsupport g ⊆ K) :
    ∀ x ∉ K, advect u g x = 0 := by
  intro x hx
  have hx' : x ∉ tsupport g := fun h ↦ hx (hK h)
  unfold advect
  rw [lerayQ_ker_auxPdZero g x hx' 0, lerayQ_ker_auxPdZero g x hx' 1]; ring

/-- Smoothness of the terms of the good force. Above a threshold, under the gauge, stage, global and
amplitude hypotheses, potential theory and the burn-in conditions, the terms of the good force of
each piece `1 ≤ jp ≤ M` are jointly smooth in `(t, x)` on the stage interval: the mean quadratic
terms, both leaks, the two halves of the brace term (the velocity error of the piece advecting the
background, and the approximate velocity advecting the Taylor remainder of the background),
transport and `RX`, for temperature and vorticity.

The vorticity terms also vanish outside one closed ball at every time of the stage, which the
velocity norm of their time derivatives needs. -/
theorem time_rates_force_good_smooth (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ jp, 1 ≤ jp → jp ≤ p.M →
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
            (B.Th s) x) ∧
        EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
            (B.Om s) x) ∧
        EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s) (fun y ↦
            B.Th s y - B.PMTh p.M s y) x) ∧
        EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s) (fun y ↦
            B.Om s y - B.PMOm p.M s y) x) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        EnvSmooth (Icc B.tIn B.τ) (Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp) ∧
        ∃ ρ : ℝ, ∀ s ∈ Icc B.tIn B.τ,
          tsupport (fun x ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) ⊆
            Metric.closedBall 0 ρ ∧
          tsupport (fun x ↦ Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp s x) ⊆
            Metric.closedBall 0 ρ ∧
          tsupport (fun x ↦ Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp s x) ⊆
            Metric.closedBall 0 ρ ∧
          tsupport (fun x ↦ advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) s y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s y)
              (B.Om s) x) ⊆ Metric.closedBall 0 ρ ∧
          tsupport (fun x ↦ advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) s)
              (fun y ↦ B.Om s y - B.PMOm p.M s y) x) ⊆ Metric.closedBall 0 ρ ∧
          tsupport (fun x ↦ Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev jp) jp s x) ⊆
            Metric.closedBall 0 ρ ∧
          tsupport (fun x ↦ Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) ⊆
            Metric.closedBall 0 ρ := by
  obtain ⟨N₁, hM⟩ := piece_smooth_auxMain Pr β Cg
  obtain ⟨N₂, hJ⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N₃, hquad⟩ := contDiff_quad_terms Pr β Cg
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hGl hA _ _ _ jp hj hjM
  have hpN1 : N₁ ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hpN2 : N₂ ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hpN3 : N₃ ≤ p.N := le_trans (le_max_right _ _) hpN
  obtain ⟨hr, hpos, _, hFs, -⟩ := hM p hpβ hpN1 R K Nprev hG hH
  have hJ' := hJ p hpβ hpN2 R K Nprev hG hH
  have hwf := hH.wf
  have hN : p.N ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge).ne'
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨hTh, hU, hOm, hPMTh, hPMU, hPMOm, -⟩ := piece_jointSmooth_auxBg hwf
  have hRX := Fgood_jointSmooth_auxRX R hwf
  have hFam : ∀ (j i : ℕ), (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry ((((pieceFam Pr p R Nprev j i).th).g l sl)))
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry ((((pieceFam Pr p R Nprev j i).om).g l sl)))
          (Icc B.tIn B.τ ×ˢ univ))) := by
    intro j i
    by_cases hij : i ≤ j
    · rw [(pieceFam_stable Pr p R Nprev j i).1 hij]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact ⟨fun l sl ↦ piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
            (piece_jointSmooth_auxJ_zero2 _),
          fun l sl ↦ piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
            (piece_jointSmooth_auxJ_zero2 _)⟩
      · exact ⟨fun l sl ↦ (hJ' i hi l sl).1, fun l sl ↦ (hJ' i hi l sl).2.1⟩
    · rw [(pieceFam_stable Pr p R Nprev j i).2 (not_le.mp hij)]
      exact ⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _⟩
  have hZ := hFam jp
  have hZs := hFs jp
  have hS :
      ∀ n,
      ((∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry
          ((((Def46.sumTo (pieceFam Pr p R Nprev jp) n).th).g l sl))) (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        (ContDiffOn ℝ ∞ (Function.uncurry
          ((((Def46.sumTo (pieceFam Pr p R Nprev jp) n).om).g l sl))) (Icc B.tIn B.τ ×ˢ univ)))) ∧
      ((∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        ((Def46.sumTo (pieceFam Pr p R Nprev jp) n).th).g l sl t x = 0) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
          ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
          ((Def46.sumTo (pieceFam Pr p R Nprev jp) n).om).g l sl t x = 0)) := by
    intro n
    induction n with
    | zero =>
        exact ⟨⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _⟩,
          fun t _ l sl x _ ↦ rfl, fun t _ l sl x _ ↦ rfl⟩
    | succ n ih =>
        refine ⟨⟨piece_jointSmooth_auxJ_P_add ih.1.1 ((hFam jp) (n + 1)).1,
            piece_jointSmooth_auxJ_P_add ih.1.2 ((hFam jp) (n + 1)).2⟩,
          fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.1 t ht l sl x hx) (fun l sl x hx ↦
              ((hFs jp) (n + 1)).1 t ht l sl x hx)
        · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.2 t ht l sl x hx) (fun l sl x hx ↦
              ((hFs jp) (n + 1)).2 t ht l sl x hx)
  have hUEj := Fgood_jointSmooth_auxUEx R hwf p.N (hZ jp).1 (hZ jp).2 (hZs jp)
  have hUEs := Fgood_jointSmooth_auxUEx R hwf p.N (hS (jp - 1)).1.1 (hS (jp - 1)).1.2
      (hS (jp - 1)).2
  have hUMj := Fgood_jointSmooth_auxUMf R hwf p.N hN hr hpos (hZ jp).2 (hZs jp).2
  have hUMs := Fgood_jointSmooth_auxUMf R hwf p.N hN hr hpos (hS (jp - 1)).1.2 (hS (jp - 1)).2.2
  have hdj :
      ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (Def46.uEx R p.N (pieceFam Pr p R Nprev jp jp) t x -
          Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) t x) i)) (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_sub (hUEj i) (hUMj i))
  have hds :
      ∀ i : Fin 2,
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        (Def46.uEx R p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)) t x -
          Def46.uMf R p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)) t x) i))
      (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_sub (hUEs i) (hUMs i))
  have hUd : ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ (B.U t x - B.PMU p.M t x) i))
      (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_sub (hU i) (hPMU p.M i))
  have hThd :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.Th t x - B.PMTh p.M t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_sub hTh (hPMTh p.M))
  have hOmd :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.Om t x - B.PMOm p.M t x))
        (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (piece_jointSmooth_auxJ_sub hOm (hPMOm p.M))
  have hRj := Fgood_jointSmooth_auxReal R hwf p.N (hZ jp).1 (hZ jp).2
  have hRs := Fgood_jointSmooth_auxReal R hwf p.N (hS jp).1.1 (hS jp).1.2
  have hUMpj : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry
        (((uMpres p.M R.X p.N (pieceFam Pr p R Nprev jp jp).om m).g l sl)))
      (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
    piece_jointSmooth_auxUMp R hwf p.N hN hr hpos p.M (hZ jp).2 (hZs jp).2 m
  have hUMps : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry
        (((uMpres p.M R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om m).g l sl)))
      (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
    piece_jointSmooth_auxUMp R hwf p.N hN hr hpos p.M (hS (jp - 1)).1.2 (hS (jp - 1)).2.2 m
  have hq : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry
        (((Def46.quadTh R p.N (pieceFam Pr p R Nprev jp) jp).g l sl))) (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMpj m) (fun m ↦
      piece_jointSmooth_auxPG R hwf p.N (hS jp).1.1 m))
      (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMps m) (fun m ↦
        piece_jointSmooth_auxPG R hwf p.N (hZ jp).1 m))
  have hqO : (∀ (l : ℕ) (sl : Fin 2),
      (ContDiffOn ℝ ∞ (Function.uncurry
        (((Def46.quadOm R p.N (pieceFam Pr p R Nprev jp) jp).g l sl))) (Icc B.tIn B.τ ×ˢ univ))) :=
    piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMpj m) (fun m ↦
        piece_jointSmooth_auxPG R hwf p.N (piece_jointSmooth_auxOT (hS jp).1.2) m))
      (piece_jointSmooth_auxJ_P_dot (fun m ↦ hUMps m) (fun m ↦
        piece_jointSmooth_auxPG R hwf p.N (piece_jointSmooth_auxOT (hZ jp).2) m))
  have t1 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) (hq 0 1)
  have o1 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) (hqO 0 1)
  have t2 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Fgood_jointSmooth_auxAdvect hAU hdj hRs.1)
  have o2 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Fgood_jointSmooth_auxAdvect hAU hdj hRs.2)
  have t3 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Fgood_jointSmooth_auxAdvect hAU hds hRj.1)
  have o3 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Fgood_jointSmooth_auxAdvect hAU hds hRj.2)
  have b1 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) t y -
          Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) t y) (B.Th t) x))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Fgood_jointSmooth_auxAdvect hAU hdj hTh
  have b2 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev jp) jp) t y -
          Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) t y) (B.Om t) x))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Fgood_jointSmooth_auxAdvect hAU hdj hOm
  have b3 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) t) (fun y ↦
          B.Th t y - B.PMTh p.M t y) x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    Fgood_jointSmooth_auxAdvect hAU hUMj hThd
  have b4 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev jp) jp) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y) x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    Fgood_jointSmooth_auxAdvect hAU hUMj hOmd
  have t5 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Fgood_jointSmooth_auxAdvect hAU hUd hRj.1)
  have o5 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) :=
    piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Fgood_jointSmooth_auxAdvect hAU hUd hRj.2)
  have t6 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) := by
    have h :=
      piece_jointSmooth_auxJ_sum (Finset.range ((pieceFam Pr p R Nprev jp jp).th.L + 1)) (fun l _ ↦
      piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        piece_jointSmooth_auxJ_mul (piece_jointSmooth_auxJ_mul ((hZ jp).1 l q)
          (piece_jointSmooth_auxJ_mul
            (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
              (contDiffOn_const (c := p.N * (l : ℝ)))) hRX))
          (Fgood_jointSmooth_auxTrig R hwf p.N l q).2))
    exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h
  have o6 :
      (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦
        Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp t x)) (Icc B.tIn B.τ ×ˢ univ)) := by
    have h :=
      piece_jointSmooth_auxJ_neg
          (piece_jointSmooth_auxJ_sum
            (Finset.range ((pieceFam Pr p R Nprev jp jp).om.L + 1)) (fun l _ ↦
      piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        piece_jointSmooth_auxJ_mul (piece_jointSmooth_auxJ_mul ((hZ jp).2 l q)
          (piece_jointSmooth_auxJ_mul
            (piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
              (contDiffOn_const (c := p.N * (l : ℝ)))) hRX))
          (Fgood_jointSmooth_auxTrig R hwf p.N l q).1)))
    exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h
  have hρ1 : ∀ x : R2, x ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) →
      x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    fun x hx h ↦ hx (Metric.closedBall_subset_closedBall (le_max_left _ _) h)
  have hρ2 : ∀ x : R2, x ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P) →
      x ∉ Metric.closedBall (0 : R2) K.P :=
    fun x hx h ↦ hx (Metric.closedBall_subset_closedBall (le_max_right _ _) h)
  have hRsS : ∀ s ∈ Icc B.tIn B.τ,
      tsupport (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) jp) s) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := fun s hs ↦
    time_rates_force_good_smooth_aux_tsupp
      (Fgood_jointSmooth_auxRealSupp R.X p.N ⟨(hS jp).2.1 s hs, (hS jp).2.2 s hs⟩).2
  have hRjS : ∀ s ∈ Icc B.tIn B.τ, tsupport (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev jp jp) s) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := fun s hs ↦
    time_rates_force_good_smooth_aux_tsupp
      (Fgood_jointSmooth_auxRealSupp R.X p.N ⟨(hZs jp).1 s hs, (hZs jp).2 s hs⟩).2
  have huMfz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      Def46.uMf R p.N (pieceFam Pr p R Nprev jp jp) s x = 0 := fun s hs x hx ↦
    uMfun_eq_zero_off Metric.isClosed_closedBall p.M R.X p.N (fun l sl y hy ↦
      (hZs jp).2 s hs l sl y hy) x hx
  refine ⟨t1, o1, t2, o2, t3, o3, b1, b2, b3, b4, t5, o5, t6, o6, max (p.gammaStar * p.ell) K.P,
      fun s hs ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hquad p hpβ hpN3 R K Nprev hG hH hA jp hj hjM s hs).2.2.trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  · exact time_rates_force_good_smooth_aux_tsupp fun x hx ↦ by
      unfold Def46.FgOm_leakSelf
      exact time_rates_force_good_smooth_aux_advect_zero_g _ (hRsS s hs) x (hρ1 x hx)
  · exact time_rates_force_good_smooth_aux_tsupp fun x hx ↦ by
      unfold Def46.FgOm_leakOlder
      exact time_rates_force_good_smooth_aux_advect_zero_g _ (hRjS s hs) x (hρ1 x hx)
  · exact time_rates_force_good_smooth_aux_tsupp fun x hx ↦
      time_rates_force_good_smooth_aux_advect_zero_g _ (hGl.omSupp s hs) x (hρ2 x hx)
  · exact time_rates_force_good_smooth_aux_tsupp fun x hx ↦
      advect_eq_zero_of_vel_eq_zero (fun y hy ↦ huMfz s hs y hy) _ x (hρ1 x hx)
  · exact time_rates_force_good_smooth_aux_tsupp fun x hx ↦ by
      unfold Def46.FgOm_transport
      exact time_rates_force_good_smooth_aux_advect_zero_g _ (hRjS s hs) x (hρ1 x hx)
  · exact time_rates_force_good_smooth_aux_tsupp fun x hx ↦ by
      unfold Def46.FgOm_RX
      rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by cas]
      simp

/-- The double phase convolution `phaseConv2 G1 G2 Θ n t` is at most `(n + 1)^2 g1 g2 W^n` when
`0 ≤ Θ ≤ W`, `1 ≤ W`, `0 ≤ G1 i t ≤ g1 W^i` and `0 ≤ G2 i t ≤ g2 W^i`. -/
theorem time_rates_force_good_quad_aux_pc (G1 G2 : ℕ → ℝ → ℝ) (Θ g1 g2 W : ℝ) (n : ℕ) (t : ℝ)
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hW : 1 ≤ W) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ W)
    (h1 : ∀ i ≤ n, 0 ≤ G1 i t ∧ G1 i t ≤ g1 * W ^ i)
    (h2 : ∀ i ≤ n, 0 ≤ G2 i t ∧ G2 i t ≤ g2 * W ^ i) :
    phaseConv2 G1 G2 Θ n t ≤ ((n : ℝ) + 1) ^ 2 * g1 * g2 * W ^ n := by
  unfold phaseConv2
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ i' ∈ Finset.range (n + 1 - i),
      G1 i t * G2 i' t * Θ ^ (n - i - i') ≤ g1 * g2 * W ^ n := by
    intro i hi i' hi'
    have hi1 : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hi2 : i' ≤ n - i := by have := Finset.mem_range.mp hi'; omega
    obtain ⟨_, h11⟩ := h1 i hi1
    obtain ⟨h20, h21⟩ := h2 i' (by omega)
    calc G1 i t * G2 i' t * Θ ^ (n - i - i') ≤ (g1 * W ^ i) * (g2 * W ^ i') * W ^ (n - i - i') := by
          gcongr
      _ = g1 * g2 * W ^ (i + i' + (n - i - i')) := by ring
      _ = g1 * g2 * W ^ n := by rw [show i + i' + (n - i - i') = n by omega]
  calc ∑ i ∈ Finset.range (n + 1), ∑ i' ∈ Finset.range (n + 1 - i),
        G1 i t * G2 i' t * Θ ^ (n - i - i')
      ≤ ∑ i ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1 - i), g1 * g2 * W ^ n :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun i' hi' ↦ hterm i hi i' hi'
    _ ≤ ∑ _ ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1), g1 * g2 * W ^ n := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.sub_le _ _))) fun _ _ _ ↦ by positivity
    _ = ((n : ℝ) + 1) ^ 2 * g1 * g2 * W ^ n := by cas

/-- Exponent arithmetic for the quadratic term: `k ≤ 1/(8β) - 10` gives `4βk ≤ 1/2 - 40β`. -/
private theorem time_rates_force_good_quad_aux_exp {β : ℝ} {k : ℕ} (hβ : 0 < β)
    (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) :
    4 * β * k ≤ 1 / 2 - 40 * β := by
  have h := mul_le_mul_of_nonneg_left hk hβ.le
  have h8 : β * (1 / (8 * β) - 10) = 1 / 8 - 10 * β := by field_simp
  rw [h8] at h
  linarith

/-- Arithmetic for `time_rates_force_good_quad`: the bound on one product of two packets of
amplitude `E1 ≤ 2 N^(-1+β)`, with `λ = N^(2β)` and `j' ≤ k`, is rewritten as a constant times
`4 N^(2(-1+β)) N^(2β(2k+1)) L^j'`. -/
theorem time_rates_force_good_quad_aux_T (N β sq E1 lam L r₁ r₂ Ah bXe Cq PC c₁ c₂ c₃ : ℝ)
    (j' k Lb : ℕ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hj : j' ≤ k) (hsq0 : 0 ≤ sq) (hE0 : 0 ≤ E1)
    (hE : E1 ≤ 2 * N ^ (-1 + β))
    (hlam : lam = N ^ (2 * β)) (hL : 1 ≤ L) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hbXe : 0 ≤ bXe) (hCq : 0 ≤ Cq)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ * c₂ ≤ c₃)
    (hPC : PC ≤ ((j' : ℝ) + 1) ^ 2 * (N * sq * (c₁ * (Ah * E1))) * (c₂ * (Ah * E1)) *
      (L * r₁ * lam * r₂) ^ j') :
    Cq * bXe * (PC * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (k + 1)) ≤
      (Cq * bXe * (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k) * (sq * c₃) *
        (4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1)))) * L ^ j' := by
  have hN0 : 0 < N := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN (by positivity)
  have hr1 : 1 ≤ r₁ * r₂ := one_le_mul_of_one_le_of_one_le hr₁ hr₂
  have hc₃ : 0 ≤ c₃ := le_trans (mul_nonneg hc₁ hc₂) hc
  have hE2 : E1 ^ 2 ≤ 4 * N ^ (2 * (-1 + β)) := by
    have h := pow_le_pow_left₀ hE0 hE 2
    have h2 : (2 * N ^ (-1 + β)) ^ 2 = 4 * N ^ (2 * (-1 + β)) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (-1 + β)) 2, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
    linarith [h2 ▸ h]
  have hlamk : lam ^ (k + 1) * lam ^ j' ≤ N ^ (2 * β * (2 * k + 1)) := by
    rw [← pow_add]
    calc lam ^ (k + 1 + j') ≤ lam ^ (2 * k + 1) := pow_le_pow_right₀ hlam1 (by omega)
      _ = N ^ (2 * β * (2 * k + 1)) := by
          rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
  have hW : (L * r₁ * lam * r₂) ^ j' = L ^ j' * ((r₁ * r₂) ^ j' * lam ^ j') := by
    rw [mul_pow, mul_pow, mul_pow]; ring
  have hrr : (r₁ * r₂) ^ j' ≤ (r₁ * r₂) ^ k := pow_le_pow_right₀ hr1 hj
  have hjk : ((j' : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (j' : ℝ) ≤ k := by exact_mod_cast hj
    gcongr
  calc Cq * bXe * (PC * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (k + 1))
      ≤ Cq * bXe * ((((j' : ℝ) + 1) ^ 2 * (N * sq * (c₁ * (Ah * E1))) * (c₂ * (Ah * E1)) *
          (L * r₁ * lam * r₂) ^ j') * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (k + 1)) := by
        gcongr
    _ = (Cq * bXe * (((j' : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ j') *
        (sq * (c₁ * c₂)) *
          (E1 ^ 2 * (lam ^ (k + 1) * lam ^ j')) * L ^ j' := by grind
    _ ≤ (Cq * bXe * (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k) * (sq * c₃) *
          (4 * N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))) * L ^ j' := by
        gcongr
    _ = _ := by ring

/-- Final arithmetic for `time_rates_force_good_quad`. When `k ≤ 1/(8β) - 10` and the constants
satisfy `1024 Core ≤ N^(1/4)`, the two temperature contributions `T1 + T2` and `4ρ` times the two
vorticity contributions `T3 + T4`, where `ρ ≤ 2G N^(-2β)` is the radius of their support, are each
at most `L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_quad_aux_fin (N β sq G Core ρ B₀ X L M : ℝ) (j' k Lb : ℕ)
    (T1 T2 T3 T4 : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) (hsq0 : 0 ≤ sq)
    (hsqG : sq ≤ G) (hG1 : 1 ≤ G)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (hCore : B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3)) ≤ Core)
    (hΨ : 1024 * Core ≤ N ^ (1 / 4 : ℝ))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2 * G * N ^ (-(2 * β))) (hL : 0 ≤ L)
    (hX : X = 4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))))
    (h1 : T1 ≤ B₀ * (sq * M) * X * L ^ j') (h2 : T2 ≤ B₀ * (sq * M) * X * L ^ j')
    (h3 : T3 ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j')
    (h4 : T4 ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') :
    T1 + T2 ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 ∧ 4 * ρ * (T3 + T4) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hN0 : 0 < N := by linarith
  have hexp := time_rates_force_good_quad_aux_exp hβ hk
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hLb1 : (1 : ℝ) ≤ (Lb : ℝ) + 1 := by linarith
  have hXθ : X ≤ 4 * N ^ (-(3 / 2 : ℝ)) := by
    rw [hX, ← Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)) (by norm_num)
  have hsq1 : sq * M ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := by
    have h : sq ≤ ((Lb : ℝ) + 1) * G ^ 3 :=
      calc sq ≤ G := hsqG
        _ = 1 * G ^ 1 := by ring
        _ ≤ ((Lb : ℝ) + 1) * G ^ 3 :=
          mul_le_mul hLb1 (pow_le_pow_right₀ hG1 (by norm_num)) (by positivity) (by positivity)
    calc sq * M = M * sq := by ring
      _ ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := mul_le_mul_of_nonneg_left h hM
  have hθ1 : ∀ {T : ℝ}, T ≤ B₀ * (sq * M) * X * L ^ j' →
      T ≤ Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' := by
    intro T hT
    refine hT.trans ?_
    calc B₀ * (sq * M) * X * L ^ j' ≤
          B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3)) * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' := by
          gcongr
      _ ≤ Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' := by gcongr
  have h54 : N ^ (1 / 4 : ℝ) * N ^ (-(3 / 2 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hXω : N ^ (-(2 * β)) * (N * X) ≤ 4 * N ^ (-(1 / 2 : ℝ)) := by
    rw [hX]
    have h : N ^ (-(2 * β)) * (N * (4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))))) =
        4 * (N ^ (-(2 * β)) * N ^ (1 : ℝ) * N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))) := by
      cas
    rw [h, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)) (by norm_num)
  have hsq2 : G * (sq * (M * (sq * Lb))) ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := by
    have hLb : (Lb : ℝ) ≤ (Lb : ℝ) + 1 := by linarith
    calc G * (sq * (M * (sq * Lb))) = M * ((sq * sq) * Lb * G) := by ring
      _ ≤ M * ((G * G) * ((Lb : ℝ) + 1) * G) := by gcongr
      _ = M * (((Lb : ℝ) + 1) * G ^ 3) := by ring
  have hω1 : ∀ {T : ℝ}, T ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j' →
      ρ * T ≤ Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by
    intro T hT
    calc ρ * T ≤
          ρ * (B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') := mul_le_mul_of_nonneg_left hT hρ0
      _ ≤ (2 * G * N ^ (-(2 * β))) * (B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') :=
          mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = 2 * (B₀ * (G * (sq * (M * (sq * Lb))))) * (N ^ (-(2 * β)) * (N * X)) * L ^ j' := by ring
      _ ≤ 2 * (B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3))) * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by gcongr
      _ ≤ 2 * Core * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by gcongr
      _ = Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by ring
  have h14 : N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; norm_num
  constructor
  · calc T1 + T2 ≤ Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' +
          Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' :=
          add_le_add (hθ1 h1) (hθ1 h2)
      _ = (1024 * Core) * N ^ (-(3 / 2 : ℝ)) * L ^ j' / 128 := by ring
      _ ≤ N ^ (1 / 4 : ℝ) * N ^ (-(3 / 2 : ℝ)) * L ^ j' / 128 := by gcongr
      _ ≤ N ^ (-(1 / 4 : ℝ)) * L ^ j' / 128 := by gcongr
      _ ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
          rw [mul_comm]
          have : 0 ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) := by positivity
          linarith
  · calc 4 * ρ * (T3 + T4) = 4 * (ρ * T3 + ρ * T4) := by ring
      _ ≤ 4 * (Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j' +
          Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j') := by
          grind
      _ = (1024 * Core) * N ^ (-(1 / 2 : ℝ)) * L ^ j' / 16 := by ring
      _ ≤ N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) * L ^ j' / 16 := by gcongr
      _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by rw [h14]; ring

/-- Time rows of the quadratic term. Above a threshold, under the hypotheses of Lemma 4.8 and
background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each piece
`1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the mean quadratic term has
`C^(m₀ - j')` norm plus velocity norm of its vorticity part at most `L^j' N^(-1/4) / 8`. -/
theorem time_rates_force_good_quad (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set Lb : ℕ := 2 ^ Mβ with hLbdef
  have hq := fun jm ↦ timeRows_quad_pres jm k Mβ Lb
  choose Cq hCq0 eq hquad using hq
  obtain ⟨Cω, hCω0, N₂, hkit⟩ := realPacket_pieces Pr β Cg (k + 2 * Mβ + 2)
  obtain ⟨Cb, hCb1, hCbm, N₃, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨c, hc1, N₄, hpf⟩ := timeRows_phaseFactors β Cg
  obtain ⟨N₁, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₅, hN₅f⟩ := polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨N₆, A₆, a₆, _, hcoreOm⟩ := quad_vorticity_smooth_bound Pr β Cg
  set CqS : ℝ := ∑ a ∈ Finset.range (k + 2), Cq a with hCqS
  set eS : ℕ := ∑ a ∈ Finset.range (k + 2), eq a with heS
  set CωS : ℝ := ∑ a ∈ Finset.range (k + 2), Cω a with hCωS
  have hCωS0 : 0 ≤ CωS := Finset.sum_nonneg fun a _ ↦ hCω0 a
  obtain ⟨N₇, hN₇f⟩ :=
    polylog_absorb (1024 * ((k : ℝ) + 1) ^ 2 * (Mβ : ℝ) * (((2 : ℝ) ^ Mβ : ℝ) + 1) ^ 4 * CqS) 0
    (1 / 20) (by norm_num)
  obtain ⟨N₈, hN₈f⟩ := polylog_absorb ((2 + 2 * c) ^ eS) (|Cg| * (2 * eS)) (1 / 20) (by norm_num)
  obtain ⟨N₉, hN₉f⟩ := polylog_absorb (CωS ^ 2) (2 * CωS) (1 / 20) (by norm_num)
  obtain ⟨N₁₀, hN₁₀f⟩ := polylog_absorb ((2 * (1 + Cb k) * rowG c (k + 1)) ^ k)
      (k * (Cb k + 4 * |Cg|)) (1 / 20)
    (by norm_num)
  obtain ⟨N₁₁, hN₁₁f⟩ := polylog_absorb 1 (3 * |Cg|) (1 / 20) (by norm_num)
  refine ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆))
      (max (max (max N₇ N₈) (max N₉ N₁₀)) N₁₁), ?_⟩
  intro p hp hN κ B R K Nprev hG hS _ hA hP _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hNa := le_trans (le_max_left _ _) hN
  have hNb := le_trans (le_max_right _ _) hN
  have hN₁ : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hNa
  have hN₂ : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hNa
  have hN₃ : N₃ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hNa
  have hN₄ : N₄ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hNa
  have hN₅ : N₅ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hN₆ : N₆ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hN₇ : N₇ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hNb
  have hN₈ : N₈ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hNb
  have hN₉ : N₉ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hNb
  have hN₁₀ : N₁₀ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hNb
  have hN₁₁ : N₁₁ ≤ p.N := le_trans (le_max_right _ _) hNb
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeData κ p B K j' L := bgTimeData_mono hBT hj'
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hpow : 2 ^ jp ≤ Lb := Nat.pow_le_pow_right (by norm_num) hjMβ
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCb0 : 0 ≤ Cb j' := zero_le_one.trans (hCb1 j')
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h := (hamp p hp hN₃ R K Nprev hG hS hA j' L hBT').2 a ha s hs
    have h1 := hCbm a j' ha
    have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) := h
      _ ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0)
            (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hMX := Xt_le_gauge p R K hS hG
  have hPT := hpf p hp hN₄ R K Nprev hG hS hA j' L hBT' (p.gauge Cg ^ 2) hMX hL1
  have hPH : ∀ s ∈ Icc B.tIn B.τ, PhaseHyp (R.X s) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun s hs ↦ phaseHyp_cast hM (R.X s) (hph p hp hN₁ R K Nprev hG hS s hs)
  have hμ : K.P ≤ p.N ^ (2 * p.β) := by
    have h := hN₅f p.N hN₅
    rw [one_mul, ← hp] at h
    exact hG.P.trans h
  obtain ⟨hΛ1, _, hPcs⟩ := hkit p hp hN₂ R K Nprev hG hS hA j' L hBT' hNL bbar hbbar0 hB
  set A : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 * lamPow p i
  obtain ⟨hzP, hLP, hEP, -, -, hθP, -, -⟩ :=
    hPcs jp hjp hjpM 1 (pieceFam Pr p R Nprev jp jp) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hzS1, hLS1, hES1, -, -, hθS1, -, -⟩ :=
    hPcs jp hjp hjpM jp (Def46.sumTo (pieceFam Pr p R Nprev jp) jp) (Or.inr ⟨le_rfl, rfl⟩)
  obtain ⟨hzS2, hLS2, hES2, -, -, hθS2, -, -⟩ :=
    hPcs jp hjp hjpM (jp - 1) (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1))
      (Or.inr ⟨Nat.sub_le _ _, rfl⟩)
  have hA0 : ∀ i t, 0 ≤ A i t := fun i t ↦ by
    have h := hθP i t; rw [Nat.cast_one, one_mul] at h; exact h
  have hb1 := hquad (j' + 1) hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) _ _ _ hPH hPT p.N hN1
    (pieceFam Pr p R Nprev jp jp).om (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).th
    (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t)) (fun i t ↦ ((jp : ℕ) : ℝ) * A i t)
      (p.N ^ (2 * p.β))
    (fun i t ↦ mul_nonneg hν0 (hθP i t)) (fun i t ↦ hθS1 i t) hμ (hLP.2.trans hpow)
      (hLS1.1.trans hpow)
    (fun s t ↦ (hzP s t).2) (fun s t ↦ (hzS1 s t).1) (fun l hl _ s ↦ (hEP l hl s).2)
      (fun l hl _ s ↦ (hES1 l hl s).1) 0 1
  have hb2 := hquad (j' + 1) hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) _ _ _ hPH hPT p.N hN1
    (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om (pieceFam Pr p R Nprev jp jp).th
    (fun i t ↦ B.nu κ p.N * (((jp - 1 : ℕ) : ℝ) * A i t)) (fun i t ↦ ((1 : ℕ) : ℝ) * A i t)
      (p.N ^ (2 * p.β))
    (fun i t ↦ mul_nonneg hν0 (hθS2 i t)) (fun i t ↦ hθP i t) hμ (hLS2.2.trans hpow)
      (hLP.1.trans hpow)
    (fun s t ↦ (hzS2 s t).2) (fun s t ↦ (hzP s t).1) (fun l hl _ s ↦ (hES2 l hl s).2)
      (fun l hl _ s ↦ (hEP l hl s).1) 0 1
  have hc1 := hquad (j' + 1) hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) _ _ _ hPH hPT p.N hN1
    (pieceFam Pr p R Nprev jp jp).om (omToTrig (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).om)
    (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t)) (fun i t ↦
      B.nu κ p.N * (((jp : ℕ) : ℝ) * A i t) * Lb)
    (p.N ^ (2 * p.β)) (fun i t ↦ mul_nonneg hν0 (hθP i t)) (fun i t ↦ by
      have := hθS1 i t; positivity) hμ
    (hLP.2.trans hpow) (show (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).om.L ≤
      Lb from hLS1.2.trans hpow)
    (fun s t ↦ (hzP s t).2) (fun s t ↦ (omToTrig_harmonic_zero _ t fun q ↦ (hzS1 q t).2).2 s)
    (fun l hl _ s ↦ (hEP l hl s).2)
    (fun l hl hlL s ↦ timeRows_rowOm_quad_auxTomTrig _ _ (fun q ↦
      timeRows_rowTh_quad_aux_etrMono ((hES1 l hl q).2)
      fun n _ t _ ↦ by
        have hlR : (l : ℝ) ≤ Lb := by exact_mod_cast hlL.trans (hLS1.2.trans hpow)
        have := hθS1 n t
        exact mul_le_mul_of_nonneg_left hlR (by positivity)) s) 0 1
  have hc2 := hquad (j' + 1) hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) _ _ _ hPH hPT p.N hN1
    (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om (omToTrig (pieceFam Pr p R Nprev jp jp).om)
    (fun i t ↦ B.nu κ p.N * (((jp - 1 : ℕ) : ℝ) * A i t)) (fun i t ↦
      B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb)
    (p.N ^ (2 * p.β)) (fun i t ↦ mul_nonneg hν0 (hθS2 i t)) (fun i t ↦ by
      have := hθP i t; positivity) hμ
    (hLS2.2.trans hpow) (show (pieceFam Pr p R Nprev jp jp).om.L ≤ Lb from hLP.2.trans hpow)
    (fun s t ↦ (hzS2 s t).2) (fun s t ↦ (omToTrig_harmonic_zero _ t fun q ↦ (hzP q t).2).2 s)
    (fun l hl _ s ↦ (hES2 l hl s).2)
    (fun l hl hlL s ↦ timeRows_rowOm_quad_auxTomTrig _ _ (fun q ↦
      timeRows_rowTh_quad_aux_etrMono ((hEP l hl q).2)
      fun n _ t _ ↦ by
        have hlR : (l : ℝ) ≤ Lb := by exact_mod_cast hlL.trans (hLP.2.trans hpow)
        have := hθP n t
        exact mul_le_mul_of_nonneg_left hlR (by positivity)) s) 0 1
  set D₁ := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (pieceFam Pr p R Nprev jp jp).om q)
    (fun q ↦ presGrad R.X p.N q (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).th) with hD₁
  set D₂ := Analysis.Pres.dot (fun q ↦
      uMpres Mβ R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (pieceFam Pr p R Nprev jp jp).th) with hD₂
  set D₃ := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (pieceFam Pr p R Nprev jp jp).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).om)) with hD₃
  set D₄ := Analysis.Pres.dot (fun q ↦
      uMpres Mβ R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (pieceFam Pr p R Nprev jp jp).om)) with hD₄
  obtain ⟨hs1, hr1⟩ := hb1
  obtain ⟨hs2, hr2⟩ := hb2
  obtain ⟨hs3, hr3⟩ := hc1
  obtain ⟨hs4, hr4⟩ := hc2
  have e1 := hr1 j' (Nat.le_succ _) t ht
  have e2 := hr2 j' (Nat.le_succ _) t ht
  have e3 := hr3 j' (Nat.le_succ _) t ht
  have e4 := hr4 j' (Nat.le_succ _) t ht
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), uMpres p.M R.X p.N P q = uMpres Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ uMpres M' R.X p.N P q) hM
  have hFθ : ∀ (s : ℝ) (x : R2), Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp s x =
      D₁.g 0 1 s x + D₂.g 0 1 s x := by
    intro s x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        uMpres p.M R.X p.N (pieceFam Pr p R Nprev jp jp).om q)
        (fun q ↦ presGrad R.X p.N q (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).th)) 0 1 s x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        uMpres p.M R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om q)
        (fun q ↦ presGrad R.X p.N q (pieceFam Pr p R Nprev jp jp).th)) 0 1 s x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₁, hD₂]
  have hFω : ∀ (s : ℝ) (x : R2), Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x =
      D₃.g 0 1 s x + D₄.g 0 1 s x := by
    intro s x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        uMpres p.M R.X p.N (pieceFam Pr p R Nprev jp jp).om q)
        (fun q ↦ presGrad R.X p.N q (omToTrig (Def46.sumTo (pieceFam Pr p R Nprev jp) jp).om)))
          0 1 s x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        uMpres p.M R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev jp) (jp - 1)).om q)
        (fun q ↦ presGrad R.X p.N q (omToTrig (pieceFam Pr p R Nprev jp jp).om))) 0 1 s x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₃, hD₄]
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ((j' : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsl : ∀ {g : ℝ → R2 → ℝ}, EnvSmooth (Icc B.tIn B.τ) g → ∀ x : R2,
      ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ g s x) (Icc B.tIn B.τ) t :=
    fun hg x ↦ ((timeRows_mul_fun_aux_tslice hab _ hg x) t ht).of_le hle
  have hxs : ∀ {g : ℝ → R2 → ℝ}, EnvSmooth (Icc B.tIn B.τ) g →
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦ g s x) (Icc B.tIn B.τ) t) :=
    fun hg ↦ timeRows_mul_fun_aux_xsmooth hab _ hg j' t ht
  have hθfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
      (Icc B.tIn B.τ) t) = fun x ↦ iteratedDerivWithin j' (fun s ↦ D₁.g 0 1 s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ D₂.g 0 1 s x) (Icc B.tIn B.τ) t := by
    funext x
    have h12 : (fun s ↦ Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) =
        fun s ↦ D₁.g 0 1 s x + D₂.g 0 1 s x := funext fun s ↦ hFθ s x
    rw [h12]
    exact iteratedDerivWithin_fun_add ht hU (hsl hs1 x) (hsl hs2 x)
  have hωfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
      (Icc B.tIn B.τ) t) = fun x ↦ iteratedDerivWithin j' (fun s ↦ D₃.g 0 1 s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ D₄.g 0 1 s x) (Icc B.tIn B.τ) t := by
    funext x
    have h34 : (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) =
        fun s ↦ D₃.g 0 1 s x + D₄.g 0 1 s x := funext fun s ↦ hFω s x
    rw [h34]
    exact iteratedDerivWithin_fun_add ht hU (hsl hs3 x) (hsl hs4 x)
  have hωsm : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
      (Icc B.tIn B.τ) t) := by rw [hωfun]; exact (hxs hs3).add (hxs hs4)
  have hρ : 0 < 2 * (p.gammaStar * p.ell) := by have := (hPH t ht).ℓ'_pos; linarith only [this]
  have hωsupp : tsupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
      (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) := by
    have hsup0 : ∀ s ∈ Icc B.tIn B.τ,
        tsupport (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      fun s hs ↦ (hcoreOm p hp hN₆ R K Nprev hG hS hA jp hjp hjpM s hs).2.1
    have hz : ∀ x, x ∉ closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
        iteratedDerivWithin j' (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x)
          (Icc B.tIn B.τ) t = 0 := by
      intro x hx
      have h := timeRows_smulFun_aux_vanish (fun s y ↦
          Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s y) hsup0
        (fun _ ↦ (1 : ℝ)) j' ht [] hx
      simpa [iteratedPartialDeriv_word] using h
    intro x hx
    by_contra hxb
    have hxc : x ∉ closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
      rw [closure_ball (0 : R2) (ne_of_gt (hPH t ht).ℓ'_pos)]
      intro hx'
      exact hxb (Metric.closedBall_subset_ball
          (by have := (hPH t ht).ℓ'_pos; linarith only [this]) hx')
    have hV : IsOpen (closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)))ᶜ :=
      isClosed_closure.isOpen_compl
    have : x ∉ tsupport (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact Filter.eventuallyEq_of_mem (hV.mem_nhds hxc) fun y hy ↦ hz y hy
    exact this hx
  clear hr1 hr2 hr3 hr4 hEP hES1 hES2 hPcs hkit hquad hamp hpf hph hcoreOm hB hMX hPT hμ hsl
  set sq : ℝ := Real.sqrt (κ / B.Aflat)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  obtain ⟨-, hnuG⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hsqG : sq ≤ p.gauge Cg := by
    have : p.N * sq ≤ p.N * p.gauge Cg := hnuG
    exact le_of_mul_le_mul_left this hNpos
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 2 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(2 * p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]; exact hgr
  have hmaxE : max (envScale p R 1 t) 0 = E1 := max_eq_left hE10
  have hσ0 : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
  set r₁ : ℝ := 1 + Cb j' * Real.log p.N ^ Cb j' * B.sigma κ with hr₁
  set r₂ : ℝ := K.P * rowG c (j' + 1) * (1 + K.P ^ 2) with hr₂
  have hlc0 : 0 ≤ Real.log p.N ^ Cb j' := Real.rpow_nonneg hlog0 _
  have hr₁1 : 1 ≤ r₁ := by
    have : 0 ≤ Cb j' * Real.log p.N ^ Cb j' * B.sigma κ := by positivity
    linarith only [this]
  have hLr₁ : L + bbar * B.sigma κ = L * r₁ := by rw [hbbar, hr₁]; ring
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hrG1 : ∀ n, 1 ≤ rowG c n := fun n ↦ one_le_pow₀ hc1
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hr₂1 : 1 ≤ r₂ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP1 (hrG1 _))
      (le_add_of_nonneg_right (sq_nonneg _))
  have hΛ0 : 0 ≤ p.N ^ (2 * p.β) := zero_le_one.trans hΛ1
  have hW1 : 1 ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hr₁1) hΛ1) hr₂1
  have hΘ0 : 0 ≤ K.P * (rowG c (j' + 1) * (L + K.P ^ 2)) := by have := hrG1 (j' + 1); positivity
  have hΘW : K.P * (rowG c (j' + 1) * (L + K.P ^ 2)) ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ := by
    have h1 : L + K.P ^ 2 ≤ L * (1 + K.P ^ 2) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hL1) (sq_nonneg K.P)]
    have h2 : K.P * (rowG c (j' + 1) * (L + K.P ^ 2)) ≤ L * r₂ := by
      rw [hr₂]
      have := hrG1 (j' + 1)
      calc K.P * (rowG c (j' + 1) * (L + K.P ^ 2)) ≤
            K.P * (rowG c (j' + 1) * (L * (1 + K.P ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (hrG1 _))) hP0
        _ = L * (K.P * rowG c (j' + 1) * (1 + K.P ^ 2)) := by ring
    refine h2.trans ?_
    calc L * r₂ = L * 1 * 1 * r₂ := by ring
      _ ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hr₁1 hL0) hΛ1 zero_le_one
            (mul_nonneg hL0 (zero_le_one.trans hr₁1))) (zero_le_one.trans hr₂1)
  have hAh0 : 0 ≤ CωS * Real.log p.N ^ CωS := mul_nonneg hCωS0 (Real.rpow_nonneg hlog0 _)
  have hAi : ∀ i ≤ j', A i t ≤
      (CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i := by
    intro i hi
    have hCi : Cω i ≤ CωS := by
      rw [hCωS]
      exact Finset.single_le_sum (fun a _ ↦ hCω0 a) (Finset.mem_range.mpr (by omega))
    have hlogi : Real.log p.N ^ Cω i ≤ Real.log p.N ^ CωS :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hCi
    have hlp : lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
      unfold lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    change Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t)
        0 * lamPow p i ≤ _
    rw [hmaxE, hLr₁, hlp]
    calc Cω i * Real.log p.N ^ Cω i * (L * r₁) ^ i * E1 * (p.N ^ (2 * p.β)) ^ i
        = (Cω i * Real.log p.N ^ Cω i * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i := by
          rw [mul_pow (L * r₁)]; ring
      _ ≤ (CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i := by
          have hX0 : 0 ≤ L * r₁ * p.N ^ (2 * p.β) :=
            mul_nonneg (mul_nonneg hL0 (zero_le_one.trans hr₁1)) hΛ0
          have hXY : L * r₁ * p.N ^ (2 * p.β) ≤ L * r₁ * p.N ^ (2 * p.β) * r₂ :=
            le_mul_of_one_le_right hX0 hr₂1
          exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul hCi hlogi (Real.rpow_nonneg hlog0 _) hCωS0) hE10)
            (pow_le_pow_left₀ hX0 hXY i) (pow_nonneg hX0 _) (mul_nonneg hAh0 hE10)
  have hLb0 : (0 : ℝ) ≤ Lb := Nat.cast_nonneg Lb
  have hG_nn : ∀ (cnt : ℕ) (i : ℕ) (t' : ℝ), 0 ≤ B.nu κ p.N * ((cnt : ℝ) * A i t') := fun cnt i t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _) (hA0 i t'))
  have hG_le : ∀ (cnt : ℕ), ∀ i ≤ j', B.nu κ p.N * ((cnt : ℝ) * A i t) ≤
      (p.N * sq * ((cnt : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1))) *
        (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i := by
    intro cnt i hi
    rw [hν]
    calc p.N * sq * ((cnt : ℝ) * A i t) ≤ p.N * sq * ((cnt : ℝ) * ((CωS * Real.log p.N ^ CωS * E1) *
        (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAi i hi) (Nat.cast_nonneg _))
            (mul_nonneg hNpos.le hsq0)
      _ = _ := by ring
  have hG_le' : ∀ (cnt : ℕ), ∀ i ≤ j', (cnt : ℝ) * A i t ≤
      ((cnt : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)) * (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i := by
    intro cnt i hi
    calc (cnt : ℝ) * A i t ≤ (cnt : ℝ) *
          ((CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i) :=
          mul_le_mul_of_nonneg_left (hAi i hi) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hG_leL : ∀ (cnt : ℕ), ∀ i ≤ j', B.nu κ p.N * ((cnt : ℝ) * A i t) * Lb ≤
      ((p.N * sq * (cnt : ℝ) * Lb) * ((CωS * Real.log p.N ^ CωS) * E1)) *
        (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i := by
    intro cnt i hi
    calc B.nu κ p.N * ((cnt : ℝ) * A i t) * Lb ≤
          (p.N * sq * ((cnt : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1))) *
        (L * r₁ * p.N ^ (2 * p.β) * r₂) ^ i * Lb := mul_le_mul_of_nonneg_right (hG_le cnt i hi) hLb0
      _ = _ := by ring
  have hg0 : ∀ cnt : ℕ, 0 ≤ p.N * sq * (((cnt : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)) :=
    fun cnt ↦
    mul_nonneg (mul_nonneg hNpos.le hsq0) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hAh0 hE10))
  have hg0' : ∀ cnt : ℕ, 0 ≤ ((cnt : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1) := fun cnt ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hAh0 hE10)
  have hg0L : ∀ cnt : ℕ, 0 ≤
      (p.N * sq * ((cnt : ℕ) : ℝ) * Lb) * ((CωS * Real.log p.N ^ CωS) * E1) := fun cnt ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hNpos.le hsq0) (Nat.cast_nonneg _)) hLb0)
      (mul_nonneg hAh0 hE10)
  have hPC0 : ∀ (G1 G2 : ℕ → ℝ → ℝ), (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) →
      0 ≤ phaseConv2 G1 G2 (K.P * (rowG c (j' + 1) * (L + K.P ^ 2))) j' t := by
    intro G1 G2 h1 h2
    unfold phaseConv2
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (h1 i t) (h2 i' t)) (pow_nonneg hΘ0 _)
  have hpc1 := time_rates_force_good_quad_aux_pc (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t))
    (fun i t ↦ ((jp : ℕ) : ℝ) * A i t) _
      (p.N * sq * (((1 : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)))
    (((jp : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)) _ j' t (hg0 1) (hg0' jp) hW1 hΘ0 hΘW
    (fun i hi ↦ ⟨hG_nn 1 i t, hG_le 1 i hi⟩) (fun i hi ↦
      ⟨mul_nonneg (Nat.cast_nonneg _) (hA0 i t), hG_le' jp i hi⟩)
  have hpc2 := time_rates_force_good_quad_aux_pc (fun i t ↦
      B.nu κ p.N * (((jp - 1 : ℕ) : ℝ) * A i t))
    (fun i t ↦ ((1 : ℕ) : ℝ) * A i t) _
      (p.N * sq * (((jp - 1 : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)))
    (((1 : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)) _ j' t (hg0 (jp - 1)) (hg0' 1) hW1 hΘ0 hΘW
    (fun i hi ↦ ⟨hG_nn (jp - 1) i t, hG_le (jp - 1) i hi⟩)
    (fun i hi ↦ ⟨mul_nonneg (Nat.cast_nonneg _) (hA0 i t), hG_le' 1 i hi⟩)
  have hpc3 := time_rates_force_good_quad_aux_pc (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t))
    (fun i t ↦ B.nu κ p.N * (((jp : ℕ) : ℝ) * A i t) * Lb) _
      (p.N * sq * (((1 : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)))
    ((p.N * sq * ((jp : ℕ) : ℝ) * Lb) * ((CωS * Real.log p.N ^ CωS) * E1)) _ j' t (hg0 1)
      (hg0L jp) hW1 hΘ0 hΘW
    (fun i hi ↦ ⟨hG_nn 1 i t, hG_le 1 i hi⟩) (fun i hi ↦
      ⟨mul_nonneg (hG_nn jp i t) hLb0, hG_leL jp i hi⟩)
  have hpc4 := time_rates_force_good_quad_aux_pc (fun i t ↦
      B.nu κ p.N * (((jp - 1 : ℕ) : ℝ) * A i t))
    (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb) _
      (p.N * sq * (((jp - 1 : ℕ) : ℝ) * ((CωS * Real.log p.N ^ CωS) * E1)))
    ((p.N * sq * ((1 : ℕ) : ℝ) * Lb) * ((CωS * Real.log p.N ^ CωS) * E1)) _ j' t (hg0 (jp - 1))
      (hg0L 1) hW1 hΘ0 hΘW
    (fun i hi ↦ ⟨hG_nn (jp - 1) i t, hG_le (jp - 1) i hi⟩) (fun i hi ↦
      ⟨mul_nonneg (hG_nn 1 i t) hLb0, hG_leL 1 i hi⟩)
  have hk' : ((k : ℕ) : ℝ) ≤ 1 / (8 * p.β) - 10 := by
    rw [hp]; exact m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  have hβp : 0 < p.β := p.β_pos
  set Ah : ℝ := CωS * Real.log p.N ^ CωS with hAhdef
  set bX : ℝ := p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|) with hbXdef
  have hγ1 : 1 ≤ p.gammaStar := (hPH t ht).one_le_γ
  have hCX0 : 0 < K.CX := K.CX_pos
  have hbX1 : 1 ≤ bX := by
    have : 0 ≤ c * (1 + |p.gauge Cg ^ 2|) := by positivity
    linarith only [this, hγ1, hCX0, hbXdef]
  have hbX0 : 0 ≤ bX := zero_le_one.trans hbX1
  have hbXe0 : 0 ≤ bX ^ eq (j' + 1) := pow_nonneg hbX0 _
  have hCqj : 0 ≤ Cq (j' + 1) := hCq0 _
  have hA0'' : ∀ (cnt i : ℕ) (t' : ℝ), 0 ≤ ((cnt : ℕ) : ℝ) * A i t' :=
    fun cnt i t' ↦ mul_nonneg (Nat.cast_nonneg _) (hA0 i t')
  have hGL0 : ∀ (cnt i : ℕ) (t' : ℝ), 0 ≤ B.nu κ p.N * (((cnt : ℕ) : ℝ) * A i t') * Lb :=
    fun cnt i t' ↦
    mul_nonneg (hG_nn cnt i t') hLb0
  have hc11 : (((1 : ℕ) : ℝ)) * ((jp : ℕ) : ℝ) ≤ (Mβ : ℝ) := by
    rw [Nat.cast_one, one_mul]; exact_mod_cast hjMβ
  have hc12 : (((jp - 1 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ)) ≤ (Mβ : ℝ) := by
    rw [Nat.cast_one, mul_one]; exact_mod_cast (Nat.sub_le jp 1).trans hjMβ
  have hc13 : (((1 : ℕ) : ℝ)) * (p.N * sq * ((jp : ℕ) : ℝ) * Lb) ≤ (Mβ : ℝ) * (p.N * sq * Lb) := by
    rw [Nat.cast_one, one_mul]
    have : ((jp : ℕ) : ℝ) ≤ Mβ := by exact_mod_cast hjMβ
    calc p.N * sq * ((jp : ℕ) : ℝ) * Lb = ((jp : ℕ) : ℝ) * (p.N * sq * Lb) := by ring
      _ ≤ (Mβ : ℝ) * (p.N * sq * Lb) :=
        mul_le_mul_of_nonneg_right this (mul_nonneg (mul_nonneg hNpos.le hsq0) hLb0)
  have hc14 : (((jp - 1 : ℕ) : ℝ)) * (p.N * sq * (((1 : ℕ) : ℝ)) * Lb) ≤
      (Mβ : ℝ) * (p.N * sq * Lb) := by
    rw [Nat.cast_one, mul_one]
    have : ((jp - 1 : ℕ) : ℝ) ≤ Mβ := by exact_mod_cast (Nat.sub_le jp 1).trans hjMβ
    exact mul_le_mul_of_nonneg_right this (mul_nonneg (mul_nonneg hNpos.le hsq0) hLb0)
  have hT1 := time_rates_force_good_quad_aux_T p.N p.β sq E1 (p.N ^ (2 * p.β)) L r₁ r₂ Ah
      (bX ^ eq (j' + 1))
    (Cq (j' + 1)) _ _ _ _ j' k Lb hN1 hβp hj'k hsq0 hE10 hE1 rfl hL1 hr₁1 hr₂1 hbXe0 hCqj
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc11 hpc1
  have hT2 := time_rates_force_good_quad_aux_T p.N p.β sq E1 (p.N ^ (2 * p.β)) L r₁ r₂ Ah
      (bX ^ eq (j' + 1))
    (Cq (j' + 1)) _ _ _ _ j' k Lb hN1 hβp hj'k hsq0 hE10 hE1 rfl hL1 hr₁1 hr₂1 hbXe0 hCqj
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc12 hpc2
  have hT3 := time_rates_force_good_quad_aux_T p.N p.β sq E1 (p.N ^ (2 * p.β)) L r₁ r₂ Ah
      (bX ^ eq (j' + 1))
    (Cq (j' + 1)) _ _ _ _ j' k Lb hN1 hβp hj'k hsq0 hE10 hE1 rfl hL1 hr₁1 hr₂1 hbXe0 hCqj
    (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg (mul_nonneg hNpos.le hsq0) (Nat.cast_nonneg _)) hLb0) hc13 hpc3
  have hT4 := time_rates_force_good_quad_aux_T p.N p.β sq E1 (p.N ^ (2 * p.β)) L r₁ r₂ Ah
      (bX ^ eq (j' + 1))
    (Cq (j' + 1)) _ _ _ _ j' k Lb hN1 hβp hj'k hsq0 hE10 hE1 rfl hL1 hr₁1 hr₂1 hbXe0 hCqj
    (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg (mul_nonneg hNpos.le hsq0) (Nat.cast_nonneg _)) hLb0) hc14 hpc4
  set G' : ℝ := Real.log p.N ^ |Cg| with hG'
  have hGG' : p.gauge Cg ≤ G' := by
    change Real.log p.N ^ Cg ≤ Real.log p.N ^ |Cg|
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)
  have hG'1 : 1 ≤ G' := hG1.trans hGG'
  have hG'0 : 0 ≤ G' := zero_le_one.trans hG'1
  have hpowG' : ∀ (a : ℝ) (n : ℕ), (Real.log p.N ^ a) ^ n = Real.log p.N ^ (a * n) := fun a n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
  have hLbR : (Lb : ℝ) = (2 : ℝ) ^ Mβ := by rw [hLbdef]; push_cast; rfl
  have hf1 : 1024 * ((k : ℝ) + 1) ^ 2 * (Mβ : ℝ) * ((Lb : ℝ) + 1) ^ 4 * Cq (j' + 1) ≤
      p.N ^ (1 / 20 : ℝ) := by
    have hCq1 : Cq (j' + 1) ≤ CqS := by
      rw [hCqS]; exact Finset.single_le_sum (fun a _ ↦ hCq0 a) (Finset.mem_range.mpr (by omega))
    have h := hN₇f p.N hN₇
    rw [Real.rpow_zero, mul_one] at h
    rw [hLbR]
    exact le_trans (mul_le_mul_of_nonneg_left hCq1 (by positivity)) h
  have hf2 : bX ^ eq (j' + 1) ≤ p.N ^ (1 / 20 : ℝ) := by
    have hbXle : bX ≤ (2 + 2 * c) * G' ^ 2 := by
      have hγG : p.gammaStar ≤ G' := hG.gammaStar.trans hGG'
      have hCXG : K.CX ≤ G' := hG.CX.trans hGG'
      have habs : |p.gauge Cg ^ 2| = p.gauge Cg ^ 2 := abs_of_nonneg (by positivity)
      have hG2 : p.gauge Cg ^ 2 ≤ G' ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hG1) hGG' 2
      have h1G : G' ≤ G' ^ 2 := by nlinarith only [hG'1]
      rw [hbXdef, habs]
      nlinarith only [hγG, hCXG, hG2, h1G, hc0, hG'1]
    have he : eq (j' + 1) ≤ eS := by
      rw [heS]; exact Finset.single_le_sum (fun a _ ↦ Nat.zero_le (eq a))
          (Finset.mem_range.mpr (by omega))
    have h := hN₈f p.N hN₈
    calc bX ^ eq (j' + 1) ≤ bX ^ eS := pow_le_pow_right₀ hbX1 he
      _ ≤ ((2 + 2 * c) * G' ^ 2) ^ eS := pow_le_pow_left₀ (zero_le_one.trans hbX1) hbXle eS
      _ = (2 + 2 * c) ^ eS * Real.log p.N ^ (|Cg| * (2 * eS)) := by
          rw [mul_pow, ← pow_mul, hG', hpowG']; push_cast; ring_nf
      _ ≤ p.N ^ (1 / 20 : ℝ) := h
  have hf3 : Ah ^ 2 ≤ p.N ^ (1 / 20 : ℝ) := by
    have h := hN₉f p.N hN₉
    calc Ah ^ 2 = CωS ^ 2 * Real.log p.N ^ (2 * CωS) := by
          rw [hAhdef, mul_pow, hpowG']; push_cast; ring_nf
      _ ≤ p.N ^ (1 / 20 : ℝ) := h
  have hf4 : (r₁ * r₂) ^ k ≤ p.N ^ (1 / 20 : ℝ) := by
    have hCbk : Cb j' ≤ Cb k := hCbm _ _ hj'k
    have hCbk1 : 1 ≤ Cb k := hCb1 k
    have hσG : B.sigma κ ≤ G' := by
      have h1 : κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg :=
        mul_le_mul hG.kappa.2.1 hG.Aflat.2 (zero_le_one.trans hG.Aflat.1) (zero_le_one.trans hG1)
      have h2 : B.sigma κ ≤ p.gauge Cg := by
        unfold Background.sigma
        calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := Real.sqrt_le_sqrt h1
          _ = p.gauge Cg := Real.sqrt_mul_self (zero_le_one.trans hG1)
      exact h2.trans hGG'
    have hlk1 : 1 ≤ Real.log p.N ^ Cb k := Real.one_le_rpow hlog1 (zero_le_one.trans hCbk1)
    have hlk0 : 0 ≤ Real.log p.N ^ Cb k := zero_le_one.trans hlk1
    have hr₁le : r₁ ≤ (1 + Cb k) * (Real.log p.N ^ Cb k * G') := by
      have h1 : Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * (Real.log p.N ^ Cb k * G') := by
        calc Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * Real.log p.N ^ Cb k * G' :=
              mul_le_mul (mul_le_mul hCbk (Real.rpow_le_rpow_of_exponent_le hlog1 hCbk) hlc0
                (zero_le_one.trans hCbk1))
                hσG hσ0 (mul_nonneg (zero_le_one.trans hCbk1) hlk0)
          _ = _ := by ring
      have h2 : (1 : ℝ) ≤ Real.log p.N ^ Cb k * G' := one_le_mul_of_one_le_of_one_le hlk1 hG'1
      rw [hr₁]
      nlinarith only [h1, h2, hCbk1]
    have hr₂le : r₂ ≤ 2 * rowG c (k + 1) * G' ^ 3 := by
      have hPG : K.P ≤ G' := hG.P.trans hGG'
      have hrg : rowG c (j' + 1) ≤ rowG c (k + 1) := by
        unfold rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
      have h1 : 1 + K.P ^ 2 ≤ 2 * G' ^ 2 := by nlinarith only [pow_le_pow_left₀ hP0 hPG 2, hG'1]
      have := hrG1 (k + 1)
      rw [hr₂]
      calc K.P * rowG c (j' + 1) * (1 + K.P ^ 2) ≤ G' * rowG c (k + 1) * (2 * G' ^ 2) :=
            mul_le_mul (mul_le_mul hPG hrg (zero_le_one.trans (hrG1 _)) hG'0) h1 (by positivity)
              (mul_nonneg hG'0 (zero_le_one.trans (hrG1 _)))
        _ = 2 * rowG c (k + 1) * G' ^ 3 := by ring
    have hrr : r₁ * r₂ ≤ (2 * (1 + Cb k) * rowG c (k + 1)) * Real.log p.N ^ (Cb k + 4 * |Cg|) := by
      calc r₁ * r₂ ≤ ((1 + Cb k) * (Real.log p.N ^ Cb k * G')) * (2 * rowG c (k + 1) * G' ^ 3) :=
            mul_le_mul hr₁le hr₂le (zero_le_one.trans hr₂1) (by positivity)
        _ = (2 * (1 + Cb k) * rowG c (k + 1)) * (Real.log p.N ^ Cb k * G' ^ 4) := by ring
        _ = (2 * (1 + Cb k) * rowG c (k + 1)) * Real.log p.N ^ (Cb k + 4 * |Cg|) := by
            rw [hG', hpowG', ← Real.rpow_add (by linarith)]; push_cast; ring_nf
    have h := hN₁₀f p.N hN₁₀
    calc (r₁ * r₂) ^ k ≤
          ((2 * (1 + Cb k) * rowG c (k + 1)) * Real.log p.N ^ (Cb k + 4 * |Cg|)) ^ k :=
          pow_le_pow_left₀ (by positivity) hrr k
      _ = (2 * (1 + Cb k) * rowG c (k + 1)) ^ k * Real.log p.N ^ (k * (Cb k + 4 * |Cg|)) := by
          rw [mul_pow, hpowG']; ring_nf
      _ ≤ p.N ^ (1 / 20 : ℝ) := h
  have hf5 : p.gauge Cg ^ 3 ≤ p.N ^ (1 / 20 : ℝ) := by
    have h := hN₁₁f p.N hN₁₁
    rw [one_mul] at h
    calc p.gauge Cg ^ 3 ≤ G' ^ 3 := pow_le_pow_left₀ (zero_le_one.trans hG1) hGG' 3
      _ = Real.log p.N ^ (3 * |Cg|) := by rw [hG', hpowG']; ring_nf
      _ ≤ p.N ^ (1 / 20 : ℝ) := h
  have hr120 : 0 ≤ r₁ * r₂ := mul_nonneg (zero_le_one.trans hr₁1) (zero_le_one.trans hr₂1)
  have hB₀0 : 0 ≤ Cq (j' + 1) * bX ^ eq (j' + 1) *
      (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k := by
    have := hr120; positivity
  have hΨ :
      1024 * (Cq (j' + 1) * bX ^ eq (j' + 1) * (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) *
        (r₁ * r₂) ^ k *
      ((Mβ : ℝ) * (((Lb : ℝ) + 1) * p.gauge Cg ^ 3))) ≤ p.N ^ (1 / 4 : ℝ) := by
    have hN20 : 0 ≤ p.N ^ (1 / 20 : ℝ) := by positivity
    calc 1024 * (Cq (j' + 1) * bX ^ eq (j' + 1) *
        (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k *
        ((Mβ : ℝ) * (((Lb : ℝ) + 1) * p.gauge Cg ^ 3)))
        = (1024 * ((k : ℝ) + 1) ^ 2 * (Mβ : ℝ) * ((Lb : ℝ) + 1) ^ 4 * Cq (j' + 1)) * bX ^
          eq (j' + 1) * Ah ^ 2 *
            (r₁ * r₂) ^ k * p.gauge Cg ^ 3 := by ring
      _ ≤ p.N ^ (1 / 20 : ℝ) * p.N ^ (1 / 20 : ℝ) * p.N ^ (1 / 20 : ℝ) * p.N ^ (1 / 20 : ℝ) * p.N ^
          (1 / 20 : ℝ) := by
          have hAh2 : 0 ≤ Ah ^ 2 := sq_nonneg _
          have hrk : 0 ≤ (r₁ * r₂) ^ k := pow_nonneg hr120 _
          exact mul_le_mul (mul_le_mul
              (mul_le_mul (mul_le_mul hf1 hf2 hbXe0 hN20) hf3 hAh2 (mul_nonneg hN20 hN20)) hf4 hrk
            (by positivity)) hf5 (pow_nonneg (zero_le_one.trans hG1) _) (by positivity)
      _ = p.N ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
              ← Real.rpow_add hNpos]; norm_num
  have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hρ0 : 0 ≤ 2 * (p.gammaStar * p.ell) := hρ.le
  have hρle : 2 * (p.gammaStar * p.ell) ≤ 2 * p.gauge Cg * p.N ^ (-(2 * p.β)) := by
    rw [hell, mul_assoc]
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hG.gammaStar (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  obtain ⟨hθfin, hωfin⟩ := time_rates_force_good_quad_aux_fin p.N p.β sq (p.gauge Cg) _
      (2 * (p.gammaStar * p.ell)) _ _ L
    (Mβ : ℝ) j' k Lb _ _ _ _ hN1 hβp hk' hsq0 hsqG hG1 hB₀0 (Nat.cast_nonneg _) le_rfl hΨ hρ0 hρle
      hL0 rfl hT1 hT2 hT3 hT4
  have hsmk : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ k F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  have hmj : p.m0 - j' ≤ k := hm0 ▸ Nat.sub_le _ _
  have hposT : ∀ {PC : ℝ}, 0 ≤ PC →
      0 ≤ Cq (j' + 1) * bX ^ eq (j' + 1) *
      (PC * ((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) :=
    fun hPC ↦ mul_nonneg (mul_nonneg hCqj hbXe0)
      (mul_nonneg (div_nonneg (mul_nonneg hPC (pow_nonneg (by linarith only [hLb0]) 3)) hNpos.le)
        (pow_nonneg hΛ0 _))
  have hθ : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
    rw [hθfun]
    refine (Kit.integral_iteratedDerivWithin_comm_aux_mono hmj _).trans ?_
    refine (Analysis.cnorm_add_le (hsmk (hxs hs1)) (hsmk (hxs hs2))).trans ?_
    refine (add_le_add e1 e2).trans ?_
    rw [← ENNReal.ofReal_add (hposT (hPC0 _ _ (hG_nn 1) (hA0'' jp)))
        (hposT (hPC0 _ _ (hG_nn (jp - 1)) (hA0'' 1)))]
    exact ENNReal.ofReal_le_ofReal hθfin
  have hω : velCnorm (p.m0 - j') (biotSavart (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
    have hcn : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cq (j' + 1) * bX ^ eq (j' + 1) *
          (phaseConv2 (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t))
          (fun i t ↦ B.nu κ p.N * (((jp : ℕ) : ℝ) * A i t) * Lb)
            (K.P * (rowG c (j' + 1) * (L + K.P ^ 2))) j' t *
          ((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) +
        Cq (j' + 1) * bX ^ eq (j' + 1) *
          (phaseConv2 (fun i t ↦ B.nu κ p.N * (((jp - 1 : ℕ) : ℝ) * A i t))
          (fun i t ↦ B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb)
            (K.P * (rowG c (j' + 1) * (L + K.P ^ 2))) j' t *
          ((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1))) := by
      rw [hωfun]
      refine (Kit.integral_iteratedDerivWithin_comm_aux_mono hmj _).trans ?_
      refine (Analysis.cnorm_add_le (hsmk (hxs hs3)) (hsmk (hxs hs4))).trans ?_
      refine (add_le_add e3 e4).trans ?_
      rw [← ENNReal.ofReal_add (hposT (hPC0 _ _ (hG_nn 1) (hGL0 jp)))
          (hposT (hPC0 _ _ (hG_nn (jp - 1)) (hGL0 1)))]
    have hcn' := cn_le_of_cnorm_le
      (add_nonneg (hposT (hPC0 _ _ (hG_nn 1) (hGL0 jp)))
        (hposT (hPC0 _ _ (hG_nn (jp - 1)) (hGL0 1)))) hcn
    refine (velCnorm_biotSavart_le_cn _ hρ _ hωsm hωsupp (p.m0 - j')).trans
        (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_left hcn' (by linarith only [hρ])).trans hωfin
  have hfin0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 :=
    div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) +
        ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) :=
        add_le_add hθ hω
    _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add hfin0 hfin0]; congr 1; ring

/-- Derivative bounds for the Taylor remainder `g - jet_Mβ g` of a smooth `g` whose `C^k` norms on
the ball of radius 2 are at most `Pb^(k+1) E` for `k ≤ Mβ + 1`, given the Taylor bound with constant
`CT`: the remainder is smooth, and on the ball of radius `2ℓ'` its derivatives of order `|v| ≤ m`
are at most `CT Pb^(Mβ+2) E (2ℓ')^(Mβ+1) (2ℓ')^(-|v|)`. -/
theorem time_rates_force_good_transport_aux_remE (Mβ : ℕ) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (Pb E : ℝ) (hP1 : 1 ≤ Pb) (hE : 0 ≤ E)
    (hb : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤
            ENNReal.ofReal (Pb ^ (k + 1) * E))
    (ℓ' : ℝ) (hℓ0 : 0 < ℓ') (hℓ : 2 * ℓ' ≤ 1) (m : ℕ) (hm : m ≤ Mβ + 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g x - Analysis.taylorTrunc Mβ g x) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ g x - Analysis.taylorTrunc Mβ g x) y| ≤
        (CT * (Pb ^ (Mβ + 2) * E) * (2 * ℓ') ^ (Mβ + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hTs : ContDiff ℝ ∞ (Analysis.taylorTrunc Mβ g) := brace_split_aux_taylor Mβ _
  set A : ℝ := Pb ^ (Mβ + 2) * E with hA
  have hA0 : 0 ≤ A := by positivity
  have hbd : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤ ENNReal.ofReal A := by
    intro k hk
    refine (hb k hk).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) hE
  have hrem := hCT _ A hA0 hg hbd
  refine ⟨hg.sub hTs, fun v hv y hy ↦ ?_⟩
  have hy2 : ‖y‖ < 2 * ℓ' := by simpa using hy
  have hy1 : ‖y‖ ≤ 1 := by linarith
  have hvM : v.length ≤ Mβ + 1 := hv.trans hm
  have h1 := hrem v hvM y hy1
  have hpow : ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
    calc ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1 - v.length) :=
          pow_le_pow_left₀ (norm_nonneg _) hy2.le _
      _ = (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
              Nat.sub_add_cancel hvM]
  calc |iteratedPartialDeriv v (fun x ↦ g x - Analysis.taylorTrunc Mβ g x) y|
      ≤ CT * A * ‖y‖ ^ (Mβ + 1 - v.length) := h1
    _ ≤ CT * A * ((2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [hA]; ring

/-- Every time derivative of a family whose slices are supported in the ball of radius `r` on
`[a, b]` is supported in the closed ball of radius `r`. -/
theorem time_rates_force_good_transport_aux_suppT {a b : ℝ} (F : ℝ → R2 → ℝ) (r : ℝ)
    (hF : ∀ s ∈ Icc a b, Function.support (F s) ⊆ Metric.ball (0 : R2) r) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    tsupport (fun y ↦ iteratedDerivWithin n (fun s ↦ F s y) (Icc a b) t) ⊆
      Metric.closedBall (0 : R2) r :=
  time_rates_force_corr_aux_dsupp Metric.isClosed_closedBall (fun s hs _ hx ↦
    Function.notMem_support.mp
    fun h ↦ hx (Metric.ball_subset_closedBall (hF s hs h))) n ht

/-- Monotonicity of the transport bound: `Cn Lr (N Lr (MX + 1))^n Σ_a Φr^a A(i2 - a)` grows when
`Cn`, `Lr`, `Φr` and the sequence `A` are replaced by larger nonnegative values. -/
theorem time_rates_force_good_transport_aux_cnmaj (i2 n : ℕ)
    (Cn C0 Lr Lb N MX Φr Φ : ℝ) (A A' : ℕ → ℝ)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ C0) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ Lb) (hN : 0 ≤ N) (hMX : 0 ≤ MX)
    (hΦr0 : 0 ≤ Φr)
    (hΦ : Φr ≤ Φ) (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i, A i ≤ A' i) :
    Cn * Lr * (N * Lr * (MX + 1)) ^ n * ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a) ≤
      (C0 * Lb * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A' (i2 - a)) * (N * Lb * (MX + 1)) ^ n := by
  have hC00 : 0 ≤ C0 := hCn0.trans hCn
  have hLb0 : 0 ≤ Lb := hLr0.trans hLr
  have hΦ0 : 0 ≤ Φ := hΦr0.trans hΦ
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦr0 a) (hA0 _)
  have hS : ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a) ≤ ∑ a ∈ Finset.range (i2 + 1),
      Φ ^ a * A' (i2 - a) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul (pow_le_pow_left₀ hΦr0 hΦ a) (hA _) (hA0 _) (pow_nonneg hΦ0 a)
  have hpow : (N * Lr * (MX + 1)) ^ n ≤ (N * Lb * (MX + 1)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hN hLr0) (by linarith))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLr hN) (by linarith)) n
  have hpow0 : 0 ≤ (N * Lr * (MX + 1)) ^ n :=
    pow_nonneg (mul_nonneg (mul_nonneg hN hLr0) (by linarith)) n
  calc Cn * Lr * (N * Lr * (MX + 1)) ^ n * ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a)
      ≤ C0 * Lb * (N * Lb * (MX + 1)) ^ n * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A' (i2 - a) :=
        mul_le_mul (mul_le_mul (mul_le_mul hCn hLr hLr0 hC00) hpow hpow0
          (mul_nonneg hC00 hLb0)) hS hS0
          (mul_nonneg (mul_nonneg hC00 hLb0) (hpow0.trans hpow))
    _ = _ := by ring

/-- If all temperature and vorticity coefficients of a presentation are supported in the ball of
radius `r` on `[a, b]`, so are its realized temperature and vorticity. -/
theorem time_rates_force_good_transport_aux_realSupp {a b : ℝ} (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Pres2) (r : ℝ)
    (hsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) r ∧ tsupport (P.om.g l q t) ⊆
        Metric.ball (0 : R2) r) :
    ∀ s ∈ Icc a b, tsupport (Pres2.realTh X N P s) ⊆ Metric.ball (0 : R2) r ∧
      tsupport (Pres2.realOm X N P s) ⊆ Metric.ball (0 : R2) r := by
  intro s hs
  constructor
  · set S : Set R2 := ⋃ l ∈ Finset.range (P.th.L + 1), ⋃ q : Fin 2, tsupport (P.th.g l q s)
    have hSc : IsClosed S := isClosed_biUnion_finset fun l _ ↦ isClosed_iUnion_of_finite fun q ↦
        isClosed_tsupport _
    have hSb : S ⊆ Metric.ball 0 r := Set.iUnion₂_subset fun l _ ↦ Set.iUnion_subset fun q ↦
        (hsupp l q s hs).1
    refine (closure_minimal ?_ hSc).trans hSb
    intro x hx
    by_contra hxS
    apply hx
    unfold Pres2.realTh
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hxl : x ∉ tsupport (P.th.g l q s) :=
      fun h ↦ hxS (Set.mem_iUnion₂.2 ⟨l, hl, Set.mem_iUnion.2 ⟨q, h⟩⟩)
    rw [image_eq_zero_of_notMem_tsupport hxl, zero_mul]
  · set S : Set R2 := ⋃ l ∈ Finset.range (P.om.L + 1), ⋃ q : Fin 2, tsupport (P.om.g l q s)
    have hSc : IsClosed S := isClosed_biUnion_finset fun l _ ↦ isClosed_iUnion_of_finite fun q ↦
        isClosed_tsupport _
    have hSb : S ⊆ Metric.ball 0 r := Set.iUnion₂_subset fun l _ ↦ Set.iUnion_subset fun q ↦
        (hsupp l q s hs).2
    refine (closure_minimal ?_ hSc).trans hSb
    intro x hx
    by_contra hxS
    apply hx
    unfold Pres2.realOm
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hxl : x ∉ tsupport (P.om.g l q s) :=
      fun h ↦ hxS (Set.mem_iUnion₂.2 ⟨l, hl, Set.mem_iUnion.2 ⟨q, h⟩⟩)
    rw [image_eq_zero_of_notMem_tsupport hxl, zero_mul]

/-- The vorticity scale of a piece is at least one: `1 ≤ N √(κ/A) 2^jp` when `1 ≤ A ≤ G ≤ N` and
`κ ≥ 1/G`. -/
theorem time_rates_force_good_transport_aux_nu (N G κ A : ℝ) (jp : ℕ) (hN : 0 < N)
    (hG : 1 ≤ G) (hGN : G ≤ N)
    (hk0 : 0 < κ) (hGk : G⁻¹ ≤ κ) (hA1 : 1 ≤ A) (hAG : A ≤ G) :
    1 ≤ N * Real.sqrt (κ / A) * 2 ^ jp := by
  have hgpos : 0 < G := by linarith
  have h1 : G⁻¹ * G⁻¹ ≤ κ / A := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hGk ((inv_le_inv₀ hgpos (by linarith)).2 hAG) (by positivity) hk0.le
  have h2 : G⁻¹ ≤ Real.sqrt (κ / A) := by
    rw [show G⁻¹ = Real.sqrt (G⁻¹ * G⁻¹) by rw [Real.sqrt_mul_self (by positivity)]]
    exact Real.sqrt_le_sqrt h1
  have h4 : 1 ≤ N * Real.sqrt (κ / A) := by
    calc (1 : ℝ) = G * G⁻¹ := by field_simp
      _ ≤ N * Real.sqrt (κ / A) := mul_le_mul hGN h2 (by positivity) hN.le
  exact one_le_mul_of_one_le_of_one_le h4 (one_le_pow₀ (by norm_num))

/-- A convolution bound: if `0 ≤ Φ ≤ X` and `0 ≤ A i ≤ W Y^i` for `i ≤ i2`, then
`Σ_a Φ^a A(i2 - a) ≤ (i2 + 1) W (X + Y)^i2`. -/
theorem time_rates_force_good_transport_aux_gz (i2 : ℕ) (Φ W X Y : ℝ) (A : ℕ → ℝ)
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ X)
    (hY0 : 0 ≤ Y) (hW0 : 0 ≤ W) (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i ≤ i2, A i ≤ W * Y ^ i) :
    ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤ ((i2 : ℝ) + 1) * W * (X + Y) ^ i2 := by
  have hX0 : 0 ≤ X := hΦ0.trans hΦ
  have heach : ∀ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤ W * (X + Y) ^ i2 := by
    intro a ha
    have ha' : a ≤ i2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    calc Φ ^ a * A (i2 - a) ≤ X ^ a * (W * Y ^ (i2 - a)) :=
          mul_le_mul (pow_le_pow_left₀ hΦ0 hΦ a) (hA _ (Nat.sub_le _ _)) (hA0 _) (pow_nonneg hX0 a)
      _ = W * (X ^ a * Y ^ (i2 - a)) := by ring
      _ ≤ W * ((X + Y) ^ a * (X + Y) ^ (i2 - a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hX0 (by linarith) a)
            (pow_le_pow_left₀ hY0 (by linarith) _) (pow_nonneg hY0 _)
              (pow_nonneg (by linarith) a)) hW0
      _ = W * (X + Y) ^ i2 := by rw [← pow_add]; congr 2; omega
  calc ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤ ∑ _ ∈ Finset.range (i2 + 1),
        W * (X + Y) ^ i2 :=
        Finset.sum_le_sum heach
    _ = ((i2 : ℝ) + 1) * W * (X + Y) ^ i2 := by cas

end Layer
end BoussinesqBlowup
