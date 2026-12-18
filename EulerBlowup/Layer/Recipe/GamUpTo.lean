/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Layer.Iteration.ExactEquation

public import EulerBlowup.Layer.Recipe.GamUpTo.FirstLevel

/-!
# Lemma 4.7 (i) for the ring

Lemma 4.7 (i): the background plus the pieces up to a level solves the ring equations up to the
forces `forceGamThrough` and `forceOmThrough`. The inductive step (`gamUpTo_solves_step`) passes
from level `J` to `J + 1`, and with the first level gives `gamUpTo_solves_ring`. The sums of the
pieces, the forces and the first level are in `EulerBlowup.Layer.Recipe.GamUpTo.FirstLevel`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The inductive step of Lemma 4.7 (i): the equations solved by the pieces up to `J + 1` follow
from those up to `J` and the equation of piece `J + 1`. -/
private theorem gamUpTo_solves_step (Pr : Layer.Profiles) (Cg : ℝ) :
    ∀ (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts g.r₀ Kop →
      RecipeHyp p R K Nprev Cg →
      ∀ J, 1 ≤ J → ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
        HasDerivWithinAt (fun s ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (J + 1)) s x)
          (forceGamThrough Kop Pr p R Nprev (J + 1) t x - forceGamThrough Kop Pr p R Nprev J t x
            - (advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev (J + 1) t y)
              (gamUpTo Pr p R Nprev (J + 1) t) x
                - advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev J t y)
                  (gamUpTo Pr p R Nprev J t) x)
            - (advect (velUpTo Kop Pr p R Nprev (J + 1) t) (B.Th t) x
                - advect (velUpTo Kop Pr p R Nprev J t) (B.Th t) x)) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) s x)
          (forceOmThrough Kop Pr p R Nprev (J + 1) t x - forceOmThrough Kop Pr p R Nprev J t x
            + (stretchFrame g B (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev (J + 1) t y) t x *
                  (B.Om t x + omUpTo Pr p R Nprev (J + 1) t x)
                - stretchFrame g B (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev J t y) t x *
                  (B.Om t x + omUpTo Pr p R Nprev J t x))
            + (torqueFrame g (B.xc t) (fun y ↦ B.Th t y + gamUpTo Pr p R Nprev (J + 1) t y) x
                - torqueFrame g (B.xc t) (fun y ↦ B.Th t y + gamUpTo Pr p R Nprev J t y) x)
            - (advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev (J + 1) t y)
              (omUpTo Pr p R Nprev (J + 1) t) x
                - advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev J t y)
                  (omUpTo Pr p R Nprev J t) x)
            - (advect (velUpTo Kop Pr p R Nprev (J + 1) t) (B.Om t) x
                - advect (velUpTo Kop Pr p R Nprev J t) (B.Om t) x)) (Icc B.tIn B.τ) t := by
  intro p κ g B R K Nprev Kop hK hH J hJ t ht x hx
  classical
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  have hL43 : FirstOrderHypRing R p.N :=
    { wf := hH.wf, kappa_pos := hH.gauge.kappa.1
      Aflat_pos := lt_of_lt_of_le one_pos hH.gauge.Aflat.1
      N_pos := lt_of_lt_of_le (Real.exp_pos 1) hH.gauge.N_ge, one_le_M := hM1
      cont := ⟨hH.coefSmooth.1.continuousOn, hH.coefSmooth.2.1.continuousOn,
          hH.coefSmooth.2.2.continuousOn⟩ }
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hXs : ContDiff ℝ ∞ (R.X t) := by
    have hXf : R.X t = fun x ↦ ∑ ij : Analysis.Idx p.M,
        (R.Xt t ij / (((ij.val.1 : ℕ).factorial : ℝ) * ((ij.val.2 : ℕ).factorial : ℝ))) *
          Analysis.monom ij.val.1 ij.val.2 x := by
      funext x
      simp only [NodeRecipeKin.X, Analysis.Poly.eval, Analysis.monom]
      exact Finset.sum_congr rfl fun ij _ ↦ by ring
    rw [hXf]
    exact ContDiff.sum fun ij _ ↦ contDiff_const.mul (Analysis.monom_contDiff _ _)
  have hSm := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH
  have hJs := piece_jointSmooth_ring Pr p.β Cg p rfl R K Nprev hH
  set j := J + 1 with hjdef
  set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev j
  obtain ⟨H, hHdef⟩ : ∃ H : Layer.Pres2, H = Layer.Pres2.neg (Ftilde Pr p R Nprev J) := ⟨_, rfl⟩
  have hZj : Z j = piece Pr p R Nprev j := rfl
  have hpiece : piece Pr p R Nprev j = Layer.duhamel R p.N H := by
    rw [hHdef]
    change pieceFam Pr p R Nprev (J + 1) (J + 1) = _
    rw [pieceFam]
    simp only [ite_eq_right (show ¬ (J + 1 ≤ J) by omega), ite_true,
        ite_eq_right (show J ≠ 0 by omega)]
    rfl
  have hstab : ∀ n i, i ≤ n → pieceFam Pr p R Nprev n i = pieceFam Pr p R Nprev i i := by
    intro n
    induction n with
    | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · have hle : i ≤ n := Nat.lt_succ_iff.mp h
        rw [pieceFam]
        simp only [ite_eq_left hle]
        exact ih i hle
      · subst h; rfl
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i := fun i hi ↦ hstab j i hi
  have hZsm : ∀ i, 1 ≤ i → i ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Z i).th.g l q s) ∧ tsupport ((Z i).th.g l q s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((Z i).om.g l q s) ∧
        tsupport ((Z i).om.g l q s) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
    intro i hi hij s hs l q
    rw [hZi i hij]
    obtain ⟨h1, h2, -, -⟩ := hSm i hi s hs l q
    obtain ⟨hsu, hsd⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
    exact ⟨⟨h1.1, (hsu i hi l q).1.trans hsd⟩, ⟨h2.1, (hsu i hi l q).2.1.trans hsd⟩⟩
  have hLeq : (Z j).om.L = (Z j).th.L := by rw [hZj, hpiece]; rfl
  have hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    intro l q
    obtain ⟨-, -, hjθ, hjω⟩ := hJs J hJ l q
    rw [hHdef]
    constructor
    · by_cases hl : l ≤ (Ftilde Pr p R Nprev J).th.L
      · have e : (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).th.coef l q z.1 z.2) =
            fun z ↦ -((Ftilde Pr p R Nprev J).th.g l q z.1 z.2) := by
          funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact hjθ.neg
      · have e : (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).th.coef l q z.1 z.2) =
            fun _ ↦ 0 := by
          funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact contDiffOn_const
    · by_cases hl : l ≤ (Ftilde Pr p R Nprev J).om.L
      · have e : (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).om.coef l q z.1 z.2) =
            fun z ↦ -((Ftilde Pr p R Nprev J).om.g l q z.1 z.2) := by
          funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact hjω.neg
      · have e : (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).om.coef l q z.1 z.2) =
            fun _ ↦ 0 := by
          funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact contDiffOn_const
  have h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0 := by
    intro q s _
    obtain ⟨-, -, -, -, -, -, hb1, hb2⟩ := piece_bands_ring Pr p R Nprev J hJ
    rw [hHdef]
    constructor
    · funext y
      rcases Analysis.coef_eq_g_or_eq_zero (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).th 0
          q s with hc | hc
      · rw [hc]; simp [Layer.Pres2.neg, Analysis.Pres.neg, hb1 q s]
      · rw [hc]; rfl
    · funext y
      rcases Analysis.coef_eq_g_or_eq_zero (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).om 0
          q s with hc | hc
      · rw [hc]; simp [Layer.Pres2.neg, Analysis.Pres.neg, hb2 q s]
      · rw [hc]; rfl
  obtain ⟨hDθ, hDω⟩ := duhamel_hasDerivWithinAt R p.N hL43 H hsm h0 t ht x
  have hLH : max H.th.L H.om.L + 1 = (Z j).th.L + 1 := by rw [hZj, hpiece]; rfl
  rw [hLH] at hDθ hDω
  have hHth : Layer.Pres2.realTh R.X p.N H t x =
      -Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J) t x := by
    rw [hHdef]; exact (Layer.realPres2_linear R.X p.N (Ftilde Pr p R Nprev J) Layer.Pres2.zero
        (fun i ↦ Z i) 0
      (fun _ ↦ 0) t x).2.2.1
  have hHom : Layer.Pres2.realOm R.X p.N H t x =
      -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J) t x := by
    rw [hHdef]; exact (Layer.realPres2_linear R.X p.N (Ftilde Pr p R Nprev J) Layer.Pres2.zero
        (fun i ↦ Z i) 0
      (fun _ ↦ 0) t x).2.2.2.1
  obtain ⟨idG, idO⟩ := sum_LmodeTh_eq_and_sum_LmodeOm_eq Cg p R K Nprev Kop hH Z j (by omega) hLeq
    hZsm t ht x hx
  have hsumTh : ∀ n, n ≤ j → Layer.Pres2.realTh R.X p.N (sumTo Z n) t =
      gamUpTo Pr p R Nprev n t := by
    intro n hn; funext y
    rw [show sumTo Z n = Layer.Pres2.sum (fun i ↦ Z (i + 1)) n from rfl,
        Layer.realPres2_linear_aux_thsum]
    unfold gamUpTo
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hZi (i + 1) (by have := Finset.mem_range.mp hi; omega)]
  have hsumOm : ∀ n, n ≤ j → Layer.Pres2.realOm R.X p.N (sumTo Z n) t =
      omUpTo Pr p R Nprev n t := by
    intro n hn; funext y
    rw [show sumTo Z n = Layer.Pres2.sum (fun i ↦ Z (i + 1)) n from rfl,
        Layer.realPres2_linear_aux_omsum]
    unfold omUpTo
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hZi (i + 1) (by have := Finset.mem_range.mp hi; omega)]
  have hgamS : gamUpTo Pr p R Nprev j t = fun y ↦
      gamUpTo Pr p R Nprev J t y + Layer.Pres2.realTh R.X p.N (Z j) t y := by
    funext y; rw [hZj]; simp [gamUpTo, hjdef, Finset.sum_range_succ]
  have homS : omUpTo Pr p R Nprev j t = fun y ↦
      omUpTo Pr p R Nprev J t y + Layer.Pres2.realOm R.X p.N (Z j) t y := by
    funext y; rw [hZj]; simp [omUpTo, hjdef, Finset.sum_range_succ]
  have hvelS : velUpTo Kop Pr p R Nprev j t = fun y ↦
      velUpTo Kop Pr p R Nprev J t y + Def46r.vEx B Kop R p.N (Z j) t y := by
    funext y; rw [hZj]; simp [velUpTo, hjdef, Finset.sum_range_succ, Def46r.vEx]
  have hvelJ : Def46r.vEx B Kop R p.N (sumTo Z J) t = velUpTo Kop Pr p R Nprev J t := by
    obtain ⟨hsupp, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
    have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
      (hH.phase t ht).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hxc : ‖B.xc t‖ ≤ g.R₀ / 2 := hH.wf.node_ok t ht
    have hR0 : g.R₀ ≤ g.r₀ / 4 := g.R₀_le
    have hr0 : 0 < g.r₀ := g.r₀_pos
    have hadm : ∀ i < J, Ring3D.AdmSrc g.r₀
        (fun y ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t (y - B.xc t)) := by
      intro i _
      obtain ⟨hsmo, hcso⟩ := Layer.contDiff_realOm R.X p.N (piece Pr p R Nprev (i + 1)) t hXs
        (fun l q ↦ (hSm (i + 1) (by omega) t ht l q).2.1)
      refine ⟨hsmo.comp (contDiff_id.sub contDiff_const),
        hcso.comp_homeomorph (Homeomorph.subRight (B.xc t)), ?_⟩
      have hzero : ∀ y : R2, p.gammaStar * p.ell ≤ ‖y‖ →
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t y = 0 := by
        intro y hy
        have hy' : y ∉ seedSupp Pr p R t := fun h ↦ by
          have := hseed h; rw [Metric.mem_ball, dist_zero_right] at this; linarith
        have hg0 : ∀ l (q : Fin 2), (piece Pr p R Nprev (i + 1)).om.g l q t y = 0 := fun l q ↦
          image_eq_zero_of_notMem_tsupport (fun h ↦ hy' ((hsupp (i + 1) (by omega) l q).2.1 h))
        unfold Layer.Pres2.realOm
        simp [hg0]
      refine (closure_minimal (t := Metric.closedBall (B.xc t) (p.gammaStar * p.ell)) ?_
        Metric.isClosed_closedBall).trans ?_
      · intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hlt
        exact hy (hzero (y - B.xc t) (le_of_lt (not_le.mp hlt)))
      · intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        change -g.r₀ < y 1
        have h1 : |(y - B.xc t) 1| ≤ ‖y - B.xc t‖ := by
          have := PiLp.norm_apply_le (y - B.xc t) 1; rwa [Real.norm_eq_abs] at this
        have h2 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
          have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
        have h3 : (y - B.xc t) 1 = y 1 - (B.xc t) 1 := by simp
        rw [h3] at h1
        have h1' := (abs_le.mp h1).1
        have h2' := (abs_le.mp h2).1
        linarith
    have hKsum := (KN_sum_range Kop hK (B.xc t) J
      (fun i ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t) hadm).2
    unfold Def46r.vEx
    rw [hsumOm J (by omega)]
    have e : omUpTo Pr p R Nprev J t = fun y ↦ ∑ i ∈ Finset.range J,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t y := rfl
    rw [e, hKsum]
    rfl
  have hFg : FgoodG Kop Pr p R Nprev j t x = Def46r.FgG B Kop R p.N Z j t x := by rfl
  have hFo : FgoodO Kop Pr p R Nprev j t x = Def46r.FgO B Kop R p.N Z j t x := by rfl
  have hFtG : Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t x =
      Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z j) t x := rfl
  have hFtO : Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t x =
      Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z j) t x :=
    (Layer.realTrig_omToTrig R.X p.N (Ftilde Pr p R Nprev j) (Def46r.FtOTrig B R p.N Z j) t x).2
  have hforceG : forceGamThrough Kop Pr p R Nprev j t x
      = forceGamThrough Kop Pr p R Nprev J t x -
        Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J) t x
        + Def46r.FgG B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z j) t x := by
    change (∑ i ∈ Finset.range (j + 1), FgoodG Kop Pr p R Nprev i t x) +
        Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t x
      = (∑ i ∈ Finset.range j, FgoodG Kop Pr p R Nprev i t x) +
        Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J) t x
        - Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J) t x
        + Def46r.FgG B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtG B R p.N Z j) t x
    rw [Finset.sum_range_succ, hFg, hFtG]
    ring
  have hforceO : forceOmThrough Kop Pr p R Nprev j t x
      = forceOmThrough Kop Pr p R Nprev J t x -
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J) t x
        + Def46r.FgO B Kop R p.N Z j t x +
          Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z j) t x := by
    change (∑ i ∈ Finset.range (j + 1), FgoodO Kop Pr p R Nprev i t x) +
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t x
      = (∑ i ∈ Finset.range j, FgoodO Kop Pr p R Nprev i t x) +
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J) t x
        - Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J) t x
        + Def46r.FgO B Kop R p.N Z j t x + Layer.realTrig R.X p.N (Def46r.FtOTrig B R p.N Z j) t x
    rw [Finset.sum_range_succ, hFo, hFtO]
    ring
  have hDpc : ∀ i, 1 ≤ i → Differentiable ℝ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ∧
      Differentiable ℝ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) := fun i hi ↦
    ⟨Layer.differentiable_realTh R.X p.N _ t hX fun l q ↦
      ((hSm i hi t ht l q).1.1.differentiable (by simp)),
      Layer.differentiable_realOm R.X p.N _ t hX fun l q ↦
        ((hSm i hi t ht l q).2.1.1.differentiable (by simp))⟩
  have hθD : Differentiable ℝ (Layer.Pres2.realTh R.X p.N (Z j) t) := by
    rw [hZj]; exact (hDpc j (by omega)).1
  have hωD : Differentiable ℝ (Layer.Pres2.realOm R.X p.N (Z j) t) := by
    rw [hZj]; exact (hDpc j (by omega)).2
  have hgamD : ∀ n, Differentiable ℝ (gamUpTo Pr p R Nprev n t) := by
    intro n
    have : gamUpTo Pr p R Nprev n t = fun y ↦ ∑ i ∈ Finset.range n,
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) t y := rfl
    rw [this]; exact Differentiable.fun_sum fun i _ ↦ (hDpc (i + 1) (by omega)).1
  have homD : ∀ n, Differentiable ℝ (omUpTo Pr p R Nprev n t) := by
    intro n
    have : omUpTo Pr p R Nprev n t = fun y ↦ ∑ i ∈ Finset.range n,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t y := rfl
    rw [this]; exact Differentiable.fun_sum fun i _ ↦ (hDpc (i + 1) (by omega)).2
  have hThD : DifferentiableAt ℝ (B.Th t) x := by
    have hop : IsOpen (halfPlaneN g (B.xc t)) := by
      have hc : Continuous fun y : R2 ↦ g.radN (B.xc t) y := by
        have : (fun y : R2 ↦ g.radN (B.xc t) y) = fun y ↦ g.r₀ + ((B.xc t) 1 + y 1) := by rfl
        rw [this]; fun_prop
      exact isOpen_lt continuous_const hc
    have hsl : ContDiffOn ℝ ∞ (B.Th t) (halfPlaneN g (B.xc t)) := by
      exact hH.wf.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
    exact (hsl.differentiableOn (by simp)).differentiableAt (hop.mem_nhds hx)
  have hOmD : DifferentiableAt ℝ (B.Om t) x := by
    have hop : IsOpen (halfPlaneN g (B.xc t)) := by
      have hc : Continuous fun y : R2 ↦ g.radN (B.xc t) y := by
        have : (fun y : R2 ↦ g.radN (B.xc t) y) = fun y ↦ g.r₀ + ((B.xc t) 1 + y 1) := by rfl
        rw [this]; fun_prop
      exact isOpen_lt continuous_const hc
    have hUo : ContDiffOn ℝ ∞ (B.U t) (halfPlaneN g (B.xc t)) := by
      exact hH.wf.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
    have hUi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y i) (halfPlaneN g (B.xc t)) := fun i ↦
      contDiffOn_euclidean.1 hUo i
    have hpd : ∀ (i k : Fin 2), ContDiffOn ℝ ∞ (pd i (fun y ↦ B.U t y k)) (halfPlaneN g (B.xc t)) :=
      fun i k ↦
      ((hUi k).fderiv_of_isOpen hop (by simp)).clm_apply contDiffOn_const
    have hcurl : DifferentiableAt ℝ (fun y ↦ curl2 (B.U t) y) x := by
      have h := ((hpd 0 1).sub (hpd 1 0)).differentiableOn (by simp)
      exact (h.differentiableAt (hop.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [curl2])
    refine hcurl.congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (hop.mem_nhds hx) fun y hy ↦ hH.wf.Om_eq t ht y hy
  have hj1 : j - 1 = J := by omega
  rw [hj1] at idG idO
  constructor
  · rw [hpiece]
    refine hDθ.congr_deriv ?_
    rw [hHth, ← hpiece, ← hZj, idG, hforceG, hsumTh j le_rfl, hvelJ]
    rw [(Layer.advect_add_sub_mul (Def46r.vEx B Kop R p.N (Z j) t) hThD ((hgamD j) x)).1]
    rw [hgamS]
    rw [(Layer.advect_add_sub_mul (Def46r.vEx B Kop R p.N (Z j) t) ((hgamD J) x) (hθD x)).1,
      (Layer.advect_add_sub_mul (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev j t y)
        ((hgamD J) x) (hθD x)).1]
    simp only [advect, hvelS, PiLp.add_apply]
    ring
  · rw [hpiece]
    refine hDω.congr_deriv ?_
    rw [hHom, ← hpiece, ← hZj, idO, hforceO, hsumTh j le_rfl, hsumTh J (by omega), hsumOm j le_rfl,
      hsumOm J (by omega), hvelJ]
    rw [(Layer.advect_add_sub_mul (Def46r.vEx B Kop R p.N (Z j) t) hOmD ((homD j) x)).1]
    rw [homS, hgamS]
    rw [(Layer.advect_add_sub_mul (Def46r.vEx B Kop R p.N (Z j) t) ((homD J) x) (hωD x)).1,
      (Layer.advect_add_sub_mul (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev j t y)
        ((homD J) x) (hωD x)).1]
    simp only [advect, stretchFrame, hvelS, PiLp.add_apply]
    ring

/-- Lemma 4.7 (i) on the ring. For every level `j₀ ≥ 1`, at every time of the stage and offset with
`r > 0`, the swirl of the pieces up to `j₀` has time derivative `forceGamThrough` minus its
advection by the total velocity and the advection of the background swirl by the pieces' velocity,
and the vorticity of the pieces satisfies the analogous equation with the ring stretching and torque
terms. -/
theorem gamUpTo_solves_ring (Pr : Layer.Profiles) (Cg : ℝ) :
    ∀ (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts g.r₀ Kop →
      RecipeHyp p R K Nprev Cg →
      ∀ j₀, 1 ≤ j₀ → ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t),
        HasDerivWithinAt (fun s ↦ gamUpTo Pr p R Nprev j₀ s x)
          (forceGamThrough Kop Pr p R Nprev j₀ t x
            - advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev j₀ t y)
              (gamUpTo Pr p R Nprev j₀ t) x
            - advect (velUpTo Kop Pr p R Nprev j₀ t) (B.Th t) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ omUpTo Pr p R Nprev j₀ s x)
          (forceOmThrough Kop Pr p R Nprev j₀ t x
            + (stretchFrame g B (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev j₀ t y) t x *
                  (B.Om t x + omUpTo Pr p R Nprev j₀ t x)
                - stretchFrame g B (B.U t) t x * B.Om t x)
            + (torqueFrame g (B.xc t) (fun y ↦ B.Th t y + gamUpTo Pr p R Nprev j₀ t y) x
                - torqueFrame g (B.xc t) (B.Th t) x)
            - advect (fun y ↦ B.U t y + velUpTo Kop Pr p R Nprev j₀ t y)
              (omUpTo Pr p R Nprev j₀ t) x
            - advect (velUpTo Kop Pr p R Nprev j₀ t) (B.Om t) x) (Icc B.tIn B.τ) t := by
  intro p κ g B R K Nprev Kop hK hR j₀ hj₀
  induction j₀, hj₀ using Nat.le_induction with
  | base => exact gamUpTo_solves_one Pr Cg p R K Nprev Kop hK hR
  | succ J hJ ih =>
    intro t ht x hx
    obtain ⟨ihG, ihO⟩ := ih t ht x hx
    obtain ⟨sG, sO⟩ := gamUpTo_solves_step Pr Cg p R K Nprev Kop hK hR J hJ t ht x hx
    have eG : (fun s ↦ gamUpTo Pr p R Nprev (J + 1) s x)
        = fun s ↦ gamUpTo Pr p R Nprev J s x +
          Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (J + 1)) s x := by
      funext s
      simp only [gamUpTo, Finset.sum_range_succ]
    have eO : (fun s ↦ omUpTo Pr p R Nprev (J + 1) s x)
        = fun s ↦ omUpTo Pr p R Nprev J s x +
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) s x := by
      funext s
      simp only [omUpTo, Finset.sum_range_succ]
    constructor
    · rw [eG]
      refine (ihG.add sG).congr_deriv ?_
      ring
    · rw [eO]
      refine (ihO.add sO).congr_deriv ?_
      ring

end Layer
end Ring
end EulerBlowup
