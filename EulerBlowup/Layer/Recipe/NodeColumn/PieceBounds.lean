/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Recipe.NodeColumn.Skeleton

/-!
# Node bounds of the rows O9, O13, O14 and of each piece

Rows O13 and O14 of piece `j` are at most `ν l C (log N) ^ C θ_seed growth N ^ (-1 + β)` at the
node (`node_column_ring_s_for_2_aux_rowsSup`), and so is row O9, which vanishes for the flat first
piece (`node_column_ring_s_for_2_aux_rowO9`). With envelope bounds for all pieces up to `M + 1`
(`node_column_ring_s_for_2_aux_envUpTo`), the vorticity source table at order 0 and the first order
bounds of the recipe pieces (`node_column_ring_s_for_2_aux_r470one`),
`node_column_ring_s_for_2_aux_pkPiece` bounds each piece and its first derivatives at the node.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- A vorticity row holding with exponent `a ≤ -1 + β` is at most
`ν l' (max C 0 + Cg)(log N) ^ (...) θ_seed growth N ^ (-1 + β)` at the node. -/
private theorem node_column_ring_s_for_2_aux_supRowOm (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R)
    (hCg : 0 ≤ Cg) (srcΩ : RowOmega → Analysis.Pres) (C : ℝ) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ)
    (r : RowOmega) (a : ℝ) (ha : a ≤ -1 + p.β) (hrow : RowHoldsOmega srcΩ p κ B R C j 0 t r a)
    (l' : ℕ) (q : Fin 2) :
    |(srcΩ r).g l' q t 0| ≤
      (B.nu κ p.N * l') * ((max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) := by
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hνl : 0 ≤ B.nu κ p.N * l' := mul_nonneg hν (Nat.cast_nonneg l')
  obtain ⟨hσ0, hσ, _⟩ : 0 ≤ B.sigma κ ∧ B.sigma κ ≤ p.gauge Cg ∧ 1 ≤ p.gauge Cg := by
    have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
    obtain ⟨_, hκ, -⟩ := hG.kappa
    obtain ⟨hA1, hAf⟩ := hG.Aflat
    refine ⟨Real.sqrt_nonneg _, ?_, hg1⟩
    change Real.sqrt (κ * B.Aflat) ≤ p.gauge Cg
    rw [Real.sqrt_le_left (by linarith)]
    calc κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg := mul_le_mul hκ hAf (by linarith) (by linarith)
      _ = p.gauge Cg ^ 2 := by ring
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one_ring p R t hgr hN1 j hj
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; norm_num
  have hcn := hrow l' q
  unfold rowRhsOm at hcn
  have hpt := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hcn [] (by simp) 0
  have e0 : iteratedPartialDeriv [] ((srcΩ r).g l' q t) 0 = (srcΩ r).g l' q t 0 := rfl
  rw [e0] at hpt
  refine hpt.trans (max_le ?_ (by positivity))
  have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; norm_num
  have hNa : p.N ^ a ≤ p.N ^ (-1 + p.β) := Real.rpow_le_rpow_of_exponent_le hN1 ha
  have hNa0 : 0 ≤ p.N ^ a := Real.rpow_nonneg hNpos.le _
  have hCL : C * Real.log p.N ^ C ≤ max C 0 * Real.log p.N ^ (max C 0) := by
    rcases le_or_gt C 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hlog0 _)).trans (by positivity)
    · rw [max_eq_left h.le]
  have hσL : B.sigma κ ≤ Real.log p.N ^ Cg := hσ
  have hLL : Real.log p.N ^ (max C 0) * Real.log p.N ^ Cg = Real.log p.N ^ (max C 0 + Cg) :=
    (Real.rpow_add (by linarith) _ _).symm
  rw [hlam0, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hνl
  calc C * Real.log p.N ^ C * B.sigma κ * envScale p R j t * p.N ^ a
      = (C * Real.log p.N ^ C) * B.sigma κ * envScale p R j t * p.N ^ a := by ring
    _ ≤ (max C 0 * Real.log p.N ^ (max C 0)) * Real.log p.N ^ Cg * (R.growth t * p.thetaSeed) *
        p.N ^ (-1 + p.β) := by
        have h1 := Layer.corrector_small_aux_mul3 hCL (by positivity) hσ0 hσL hes0 (hes1 ▸ hes)
        exact mul_le_mul h1 hNa hNa0 (by positivity)
    _ = max C 0 * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed * p.N ^ (-1 + p.β) * R.growth t := by
        grind
    _ ≤ (max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed * p.N ^ (-1 + p.β) *
        R.growth t := by
        have : 0 ≤ Real.log p.N ^ (max C 0 + Cg) := Real.rpow_nonneg hlog0 _
        have : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
        gcongr; linarith
    _ = (max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed * R.growth t * p.N ^
        (-1 + p.β) := by ring

/-- The same node bound for rows O13 and O14. -/
private theorem node_column_ring_s_for_2_aux_supRows (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R) (hCg : 0 ≤ Cg) (C : ℝ) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (hT : SourceTableOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j 0 t)
    (l' : ℕ) (q : Fin 2) :
    |(Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l' q t 0| ≤
      (B.nu κ p.N * l') * ((max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) ∧
    |(Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l' q t 0| ≤
      (B.nu κ p.N * l') * ((max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) ∧
    |(Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l' q t 0| ≤
      (B.nu κ p.N * l') * ((max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) ∧
    |(Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l' q t 0| ≤
      (B.nu κ p.N * l') * ((max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) ∧
    |(Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l' q t 0| ≤
      (B.nu κ p.N * l') * ((max C 0 + Cg) * Real.log p.N ^ (max C 0 + Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) := by
  have hβ := p.β_pos
  have S := fun r a ha hrow ↦ node_column_ring_s_for_2_aux_supRowOm p R K hH hA hCg
    (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) C j hj t ht r a ha hrow l' q
  exact ⟨S .O3 (-1) (by linarith) hT.rowO3, S .O4 (-1) (by linarith) hT.rowO4,
      S .O10 (-1) (by linarith) hT.rowO10,
    S .O13 (-1 + p.β) le_rfl hT.rowO13, S .O14 (-1 + p.β) le_rfl hT.rowO14⟩

/-- Row O9 at the node is at most `|κ_C|` times the axial derivatives of the swirl envelopes of
piece `j` at the node. -/
private theorem node_column_ring_s_for_2_aux_O9node {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2) (t : ℝ) :
    |(Def46r.FtO_torqueEnv B R N Z j).g l s t 0| ≤
      |B.kappaC t| * (|pd 0 ((Z j).th.g l 0 t) 0| + |pd 0 ((Z j).th.g l 1 t) 0|) := by
  have hT0 : B.PMkappa M t 0 = B.kappaC t := by
    have h := Analysis.D3_1_jet M (B.kappaEffN t) 0 0
    have h1 : Analysis.taylorTrunc M (B.kappaEffN t) 0 = B.kappaEffN t 0 := by cas
    change Analysis.taylorTrunc M (B.kappaEffN t) 0 = B.kappaC t
    rw [h1]
    change 2 * B.Th t 0 / (g.radN (B.xc t) 0) ^ 3 = 2 * B.GamC t / B.rc t ^ 3
    have hr : g.radN (B.xc t) 0 = B.rc t := by
      change g.rad (B.xc t + 0) = g.rad (B.xc t); rw [add_zero]
    rw [hr]; rfl
  have hreq : ∀ (q : Fin 2) (a : ℝ), |Layer.requad q a 0 s| ≤ |a| := by
    intro q a; unfold Layer.requad; split_ifs <;> simp
  change |∑ q : Fin 2, Layer.requad q (-(B.PMkappa M t 0 * pd 0 ((Z j).th.g l q t) 0)) 0 s| ≤ _
  rw [Fin.sum_univ_two, hT0]
  refine (abs_add_le _ _).trans ?_
  have h0 := hreq 0 (-(B.kappaC t * pd 0 ((Z j).th.g l 0 t) 0))
  have h1 := hreq 1 (-(B.kappaC t * pd 0 ((Z j).th.g l 1 t) 0))
  rw [abs_neg, abs_mul] at h0 h1
  linarith

/-- Row O9 of the first piece vanishes at the node, because that piece is flat there. -/
theorem node_column_ring_s_for_2_aux_O9one (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (l : ℕ) (s : Fin 2) (t : ℝ) :
    (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev 1) 1).g l s t 0 = 0 := by
  have h := node_column_ring_s_for_2_aux_O9node R p.N (pieceFam Pr p R Nprev 1) 1 l s t
  have hp : pieceFam Pr p R Nprev 1 1 = piece Pr p R Nprev 1 := rfl
  rw [hp] at h
  obtain ⟨h0, -, -, -⟩ := node_column_ring_s_for_2_aux_flat1 Pr p R Nprev t l 0 0
  obtain ⟨h1, -, -, -⟩ := node_column_ring_s_for_2_aux_flat1 Pr p R Nprev t l 1 0
  rw [h0, h1, abs_zero, add_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Row O9 of piece `j` at the node is at most
`ν l (6 max C 0 + 5 Cg)(log N) ^ (...) θ_seed growth N ^ (-1 + β)`. -/
private theorem node_column_ring_s_for_2_aux_O9bound (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R) (hCg : 0 ≤ Cg) (C : ℝ) (j : ℕ) (hj : 2 ≤ j) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (h470 : ∀ (l : ℕ) (q : Fin 2), Analysis.cnorm 1 ((piece Pr p R Nprev j).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R (j - 1) t *
        Layer.lamPow p 1 * p.N ^ (-(2 * p.β))))
    (hband : ∀ (q : Fin 2), (piece Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) (l : ℕ) (s : Fin 2) :
    |(Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l s t 0| ≤
      (B.nu κ p.N * l) * ((6 * max C 0 + 5 * Cg) * Real.log p.N ^
        (6 * max C 0 + 5 * Cg) * p.thetaSeed *
        R.growth t * p.N ^ (-1 + p.β)) := by
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hp : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  have hnode := node_column_ring_s_for_2_aux_O9node R p.N (pieceFam Pr p R Nprev j) j l s t
  rw [hp] at hnode
  have hRHS : 0 ≤ (B.nu κ p.N * l) *
      ((6 * max C 0 + 5 * Cg) * Real.log p.N ^ (6 * max C 0 + 5 * Cg) * p.thetaSeed *
      R.growth t * p.N ^ (-1 + p.β)) := by positivity
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have e0 : ∀ q : Fin 2, pd 0 ((piece Pr p R Nprev j).th.g 0 q t) 0 = 0 := fun q ↦ by
      rw [hband q]; simp [pd]
    rw [e0 0, e0 1, abs_zero, add_zero, mul_zero] at hnode
    exact hnode.trans hRHS
  have hd : ∀ q : Fin 2, |pd 0 ((piece Pr p R Nprev j).th.g l q t) 0| ≤
      max (C * Real.log p.N ^ C * envScale p R (j - 1) t *
        Layer.lamPow p 1 * p.N ^ (-(2 * p.β))) 0 := by
    intro q
    have h := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le (h470 l q) [0] (by simp) 0
    exact h
  have hlam : Layer.lamPow p 1 * p.N ^ (-(2 * p.β)) = 1 := by
    unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; norm_num
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one_ring p R t hgr hN1 (j - 1) (by omega)
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; norm_num
  have hX :
      max (C * Real.log p.N ^ C * envScale p R (j - 1) t *
        Layer.lamPow p 1 * p.N ^ (-(2 * p.β))) 0 ≤
      max C 0 * Real.log p.N ^ (max C 0) * (R.growth t * p.thetaSeed) := by
    refine max_le ?_ (by positivity)
    rw [mul_assoc (C * Real.log p.N ^ C * envScale p R (j - 1) t), hlam, mul_one]
    have hCL : C * Real.log p.N ^ C ≤ max C 0 * Real.log p.N ^ (max C 0) := by
      rcases le_or_gt C 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hlog0 _)).trans (by positivity)
      · rw [max_eq_left h.le]
    calc C * Real.log p.N ^ C * envScale p R (j - 1) t ≤
          max C 0 * Real.log p.N ^ (max C 0) * envScale p R (j - 1) t :=
          mul_le_mul_of_nonneg_right hCL hes0
      _ ≤ max C 0 * Real.log p.N ^ (max C 0) * (R.growth t * p.thetaSeed) :=
          mul_le_mul_of_nonneg_left (hes1 ▸ hes) (by positivity)
  have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hg0 : 0 < p.gauge Cg := by linarith
  have hκc : |B.kappaC t| ≤ 3 * p.gauge Cg ^ 4 := by
    have hGam : |B.GamC t| ≤ p.gauge Cg := by
      have hk : 0 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := Nat.zero_le _
      have hcn := hH.taylorTh t ht 0 hk
      have hP0 : (0 : ℝ) ≤ K.P ^ (0 + 1) := by have := K.P_one; positivity
      have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hP0 hcn [] (by simp) 0
          (Metric.mem_ball_self (by norm_num))
      have e1 : iteratedPartialDeriv [] (B.Th t) 0 = B.GamC t := rfl
      rw [e1] at hpt
      have hP1 : K.P ^ (0 + 1) = K.P := by norm_num
      rw [hP1] at hpt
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
    unfold NodeBackground.kappaC
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos hrcpos 3), div_eq_mul_inv]
    calc 2 * |B.GamC t| * (B.rc t ^ 3)⁻¹ ≤ 2 * p.gauge Cg * ((8 / 7) ^ 3 * p.gauge Cg ^ 3) :=
          mul_le_mul (by linarith) hinv3 (by positivity) (by positivity)
      _ = 2 * (8 / 7) ^ 3 * p.gauge Cg ^ 4 := by ring
      _ ≤ 3 * p.gauge Cg ^ 4 := by nlinarith [pow_pos hg0 4]
  obtain ⟨-, hNν⟩ := Layer.corrector_small_aux_envC_nu p B.toBackground K Nprev Cg hG
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hstep : |(Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l s t 0| ≤
      3 * p.gauge Cg ^ 4 * (2 *
        (max C 0 * Real.log p.N ^ (max C 0) * (R.growth t * p.thetaSeed))) :=
    hnode.trans (mul_le_mul hκc (by linarith [hd 0, hd 1, hX]) (by positivity) (by positivity))
  refine hstep.trans ?_
  have hGL : p.gauge Cg ^ 5 = Real.log p.N ^ (5 * Cg) := by
    unfold Layer.LayerParams.gauge; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
  have hNinv : 1 ≤ B.nu κ p.N * p.gauge Cg * p.N⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hNpos, one_mul]; exact hNν
  have hNb : p.N⁻¹ ≤ p.N ^ (-1 + p.β) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
  have hLL : Real.log p.N ^ (max C 0) * Real.log p.N ^ (5 * Cg) =
      Real.log p.N ^ (max C 0 + 5 * Cg) :=
    (Real.rpow_add (by linarith) _ _).symm
  have hLmono : Real.log p.N ^ (max C 0 + 5 * Cg) ≤ Real.log p.N ^ (6 * max C 0 + 5 * Cg) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by have := le_max_right C 0; linarith)
  have hC6 : 6 * max C 0 ≤ 6 * max C 0 + 5 * Cg := by linarith
  calc 3 * p.gauge Cg ^ 4 * (2 * (max C 0 * Real.log p.N ^ (max C 0) * (R.growth t * p.thetaSeed)))
      = (6 * max C 0) * (p.gauge Cg ^ 4 * Real.log p.N ^ (max C 0)) * p.thetaSeed *
        R.growth t * 1 := by ring
    _ ≤ (6 * max C 0) * (p.gauge Cg ^ 4 * Real.log p.N ^ (max C 0)) * p.thetaSeed * R.growth t *
          (B.nu κ p.N * p.gauge Cg * p.N⁻¹ * l) := by
        have : 0 ≤ max C 0 := le_max_right _ _
        gcongr
        nlinarith [hNinv, hl1, mul_nonneg (mul_nonneg hν hg0.le) (inv_nonneg.2 hNpos.le)]
    _ = (B.nu κ p.N * l) * ((6 * max C 0) * (p.gauge Cg ^ 5 * Real.log p.N ^ (max C 0)) *
        p.thetaSeed * p.N⁻¹ *
          R.growth t) := by ring
    _ ≤ (B.nu κ p.N * l) * ((6 * max C 0 + 5 * Cg) * Real.log p.N ^
        (6 * max C 0 + 5 * Cg) * p.thetaSeed *
          p.N ^ (-1 + p.β) * R.growth t) := by
        have : 0 ≤ max C 0 := le_max_right _ _
        have : 0 ≤ Real.log p.N ^ (6 * max C 0 + 5 * Cg) := Real.rpow_nonneg hlog0 _
        rw [hGL, mul_comm (Real.log p.N ^ (5 * Cg)), hLL]
        gcongr
    _ = (B.nu κ p.N * l) * ((6 * max C 0 + 5 * Cg) * Real.log p.N ^
        (6 * max C 0 + 5 * Cg) * p.thetaSeed *
          R.growth t * p.N ^ (-1 + p.β)) := by ring

/-- The envelope bound is monotone in its constant. -/
private theorem node_column_ring_s_for_2_aux_envMono {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg} {M : ℕ}
    (Z : ℕ → Layer.Pres2) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) {C C' : ℝ}
    (i m : ℕ) (s : ℝ)
    (hlog : 1 ≤ Real.log p.N) (hν : 0 ≤ B.nu κ p.N) (hes : 0 ≤ envScale p R i s)
    (hlam : 0 ≤ Layer.lamPow p m)
    (hCC : C ≤ C') (hC' : 0 ≤ C') (h : EnvBoundAt Z p κ B R C i m s) :
      EnvBoundAt Z p κ B R C' i m s := by
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hCL : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    rcases le_or_gt C 0 with hc | _
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)).trans
        (mul_nonneg hC' (Real.rpow_nonneg hlog0 _))
    · exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hlog hCC)
          (Real.rpow_nonneg hlog0 _) hC'
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hm : C * Real.log p.N ^ C * envScale p R i s * Layer.lamPow p m ≤
      C' * Real.log p.N ^ C' * envScale p R i s * Layer.lamPow p m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hes) hlam
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hm),
    h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hm (mul_nonneg hν (Nat.cast_nonneg l))))⟩

/-- Envelope bounds for all pieces up to `M + 1` at order `2 M + 3` with one constant, past a
threshold in `N`. -/
theorem node_column_ring_s_for_2_aux_envUpTo (rg : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M + 1 →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (0 + 2 * p.M + 3) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Ne, he⟩ := envBound_recipe_ring rg Pr β Cg hCg
  have he' : ∀ m i : ℕ, ∃ C : ℝ, 1 ≤ i → ∀ (p : Layer.LayerParams), p.β = β → Ne ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → i ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C i m t := by
    intro m i
    by_cases hi : 1 ≤ i
    · obtain ⟨C, hC⟩ := he m i hi
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Ce hCe using he'
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = ∑ i ∈ Finset.range (Mβ + 2), ∑ m ∈ Finset.range (2 * Mβ + 4),
      max (Ce m i) 0 :=
    ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by
    rw [hC₀def]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ le_max_right _ _
  have hle : ∀ i < Mβ + 2, ∀ m < 2 * Mβ + 4, max (Ce m i) 0 ≤ C₀ := by
    intro i hi m hm
    rw [hC₀def]
    have h1 : max (Ce m i) 0 ≤ ∑ m' ∈ Finset.range (2 * Mβ + 4), max (Ce m' i) 0 :=
      Finset.single_le_sum (f := fun m' ↦ max (Ce m' i) 0) (fun m' _ ↦ le_max_right _ _)
        (Finset.mem_range.mpr hm)
    exact h1.trans (Finset.single_le_sum (f := fun i' ↦
        ∑ m' ∈ Finset.range (2 * Mβ + 4), max (Ce m' i') 0)
      (fun i' _ ↦ Finset.sum_nonneg fun m' _ ↦ le_max_right _ _) (Finset.mem_range.mpr hi))
  refine ⟨Ne, C₀, hC₀0, fun p hpβ hpN κ B R K Nprev hH hA j _ hjM ↦ ?_⟩
  have hG := hH.gauge
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  intro i hi hij m' hm' s hs
  have hb := hCe m' i hi p hpβ hpN R K Nprev hH hA (by omega) s hs
  have hes : 0 ≤ envScale p R i s :=
    (envScale_le_envScale_one_ring p R s (hA s hs).1 hN1 i hi).1
  have hlam : 0 ≤ Layer.lamPow p m' := (Layer.lamPow_pos p m').le
  exact node_column_ring_s_for_2_aux_envMono _ p R i m' s hlog1 hν hes hlam
    ((le_max_left _ _).trans (hle i (by omega) m' (by omega))) hC₀0 hb

/-- The vorticity source table of piece `j` holds at order 0 with a constant depending on `j`. -/
private theorem node_column_ring_s_for_2_aux_tableO0 (rg : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∃ Ct : ℕ → ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ,
        SourceTableOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R
          (Ct j) j 0 s := by
  obtain ⟨Ne, C₀, -, hE⟩ := node_column_ring_s_for_2_aux_envUpTo rg Pr β Cg hCg
  obtain ⟨Nt, ht⟩ := tables_rows_ring rg Pr β Cg
  have ht' : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → Nt ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (0 + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ, SourceTableOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p
        κ B R C j 0 s := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := ht 0 j hj C₀
      exact ⟨C, fun _ p hpβ hpN κ B R K Nprev hH hA hjM hUp s hs ↦
          (hC p hpβ hpN R K Nprev hH hA hjM hUp s hs).2.1⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Ct hCt using ht'
  refine ⟨max Ne Nt, Ct, fun p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs ↦ ?_⟩
  exact hCt j hj p hpβ ((le_max_right _ _).trans hpN) R K Nprev hH hA hjM
    (hE p hpβ ((le_max_left _ _).trans hpN) R K Nprev hH hA j hj (by omega)) s hs

/-- Remark 4.70 at order 1 for the recipe pieces, with constants depending on `j`. -/
private theorem node_column_ring_s_for_2_aux_r470one (rg : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∃ Cr : ℕ → ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 2 ≤ j → j ≤ p.M + 1 → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm 1 ((piece Pr p R Nprev j).th.g l q t) ≤
          ENNReal.ofReal (Cr j * Real.log p.N ^ Cr j * envScale p R (j - 1) t *
            Layer.lamPow p 1 * p.N ^ (-(2 * p.β))) ∧
        Analysis.cnorm 1 ((piece Pr p R Nprev j).om.g l q t) ≤
          ENNReal.ofReal (B.nu κ p.N * l * (Cr j * Real.log p.N ^ Cr j * envScale p R (j - 1) t *
            Layer.lamPow p 1 * p.N ^ (-(2 * p.β)))) := by
  obtain ⟨Nr, hr⟩ := cnorm_recipe_piece_le_prev_envScale_ring rg Pr β Cg hCg
  have hr' : ∀ j : ℕ, ∃ C : ℝ, 2 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → Nr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm 1 ((piece Pr p R Nprev j).th.g l q t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R (j - 1) t *
            Layer.lamPow p 1 * p.N ^ (-(2 * p.β))) ∧
        Analysis.cnorm 1 ((piece Pr p R Nprev j).om.g l q t) ≤
          ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R (j - 1) t *
            Layer.lamPow p 1 * p.N ^ (-(2 * p.β)))) := by
    intro j
    by_cases hj : 2 ≤ j
    · obtain ⟨C, hC⟩ := hr 1 j le_rfl hj
      exact ⟨C, fun _ p hpβ hpN κ B R K Nprev hH hA hjM t ht l q ↦
          hC p hpβ hpN R K Nprev hH hA hjM t ht l q⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Cr hCr using hr'
  exact ⟨Nr, Cr, fun p hpβ hpN κ B R K Nprev hH hA j hj hjM t ht l q ↦
      hCr j hj p hpβ hpN R K Nprev hH hA hjM t ht l q⟩

/-- Monotonicity `K L ^ K ≤ K' L ^ K'` for `L ≥ 1`. -/
theorem node_column_ring_s_for_2_aux_KlogK {L K K' : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hKK : K ≤ K') :
    K * L ^ K ≤ K' * L ^ K' :=
  mul_le_mul hKK (Real.rpow_le_rpow_of_exponent_le hL hKK)
    (Real.rpow_nonneg (by linarith) _) (hK.trans hKK)

/-- Rows O13 and O14 of piece `j` are at most `ν l C (log N) ^ C θ_seed growth N ^ (-1 + β)` at the
node. -/
theorem node_column_ring_s_for_2_aux_rowsSup (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) ∧
        |(Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) ∧
        |(Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) ∧
        |(Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) ∧
        |(Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed *
            R.growth s * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Nt, Ct, hT⟩ := node_column_ring_s_for_2_aux_tableO0 rg Pr β Cg hCg
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (∑ j ∈ Finset.range (Mβ + 1), max (Ct j) 0) + Cg := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (Mβ + 1), max (Ct j) 0 := Finset.sum_nonneg fun j _ ↦
      le_max_right _ _
  have hC0 : 0 ≤ C := by rw [hCdef]; linarith
  have hCj : ∀ j < Mβ + 1, max (Ct j) 0 + Cg ≤ C := by
    intro j hj; rw [hCdef]
    have := Finset.single_le_sum (f := fun j' ↦ max (Ct j') 0) (fun j' _ ↦ le_max_right _ _)
        (Finset.mem_range.mpr hj)
    linarith
  refine ⟨Nt, C, hC0, fun p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs l q ↦ ?_⟩
  have hG := hH.gauge
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hgr : 0 ≤ R.growth s := (hA s hs).1
  have htab := hT p hpβ hpN R K Nprev hH hA j hj hjM s hs
  obtain ⟨h3, h4, h10, h13, h14⟩ :=
    node_column_ring_s_for_2_aux_supRows Pr p R K hH hA hCg (Ct j) j hj s hs htab l q
  have hK0 : 0 ≤ max (Ct j) 0 + Cg := by have := le_max_right (Ct j) 0; linarith
  have hup : B.nu κ p.N * l * ((max (Ct j) 0 + Cg) * Real.log p.N ^ (max (Ct j) 0 + Cg) *
      p.thetaSeed * R.growth s *
      p.N ^ (-1 + p.β)) ≤ B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^
        (-1 + p.β)) := by
    have hk := node_column_ring_s_for_2_aux_KlogK hlog1 hK0 (hCj j (by omega))
    have : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk hΘ.le) hgr) this) (mul_nonneg hν (Nat.cast_nonneg l))
  exact ⟨h3.trans hup, h4.trans hup, h10.trans hup, h13.trans hup, h14.trans hup⟩

/-- Row O9 of piece `j` is at most `ν l C (log N) ^ C θ_seed growth N ^ (-1 + β)` at the node. -/
theorem node_column_ring_s_for_2_aux_rowO9 (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed *
            R.growth s * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Nr, Cr, hR⟩ := node_column_ring_s_for_2_aux_r470one rg Pr β Cg hCg
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 6 * (∑ j ∈ Finset.range (Mβ + 1), max (Cr j) 0) + 5 * Cg :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (Mβ + 1), max (Cr j) 0 := Finset.sum_nonneg fun j _ ↦
      le_max_right _ _
  have hC0 : 0 ≤ C := by rw [hCdef]; linarith
  have hCj : ∀ j < Mβ + 1, 6 * max (Cr j) 0 + 5 * Cg ≤ C := by
    intro j hj; rw [hCdef]
    have := Finset.single_le_sum (f := fun j' ↦ max (Cr j') 0) (fun j' _ ↦ le_max_right _ _)
        (Finset.mem_range.mpr hj)
    linarith
  refine ⟨Nr, C, hC0, fun p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs l q ↦ ?_⟩
  have hG := hH.gauge
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hgr : 0 ≤ R.growth s := (hA s hs).1
  have hRHS : 0 ≤ B.nu κ p.N * l *
      (C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by
    positivity
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have : j = 1 := by omega
    subst this
    rw [node_column_ring_s_for_2_aux_O9one Pr p R Nprev l q s, abs_zero]
    exact hRHS
  · obtain ⟨-, -, -, -, hb0, -⟩ := piece_bands_ring Pr p R Nprev j hj
    have h := node_column_ring_s_for_2_aux_O9bound Pr p R K hH hA hCg (Cr j) j hj2 s hs
      (fun l' q' ↦ (hR p hpβ hpN R K Nprev hH hA j hj2 (by omega) s hs l' q').1)
        (fun q ↦ hb0 q s) l q
    refine h.trans ?_
    have hK0 : 0 ≤ 6 * max (Cr j) 0 + 5 * Cg := by have := le_max_right (Cr j) 0; linarith
    have hk := node_column_ring_s_for_2_aux_KlogK hlog1 hK0 (hCj j (by omega))
    have : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk hΘ.le) hgr) this) (mul_nonneg hν (Nat.cast_nonneg l))

/-- Each piece and its first derivatives at the node are at most `Cq (log N) ^ Cq envScale 1`, times
`ν l` for the vorticity. -/
theorem node_column_ring_s_for_2_aux_pkPiece (rg : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr Cq : ℝ, 0 ≤ Cq ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ i, 1 ≤ i → i ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (Differentiable ℝ ((piece Pr p R Nprev i).th.g l q t) ∧
          Differentiable ℝ ((piece Pr p R Nprev i).om.g l q t)) ∧
        |(piece Pr p R Nprev i).th.g l q t 0| ≤ Cq * Real.log p.N ^ Cq * envScale p R 1 t ∧
        |(piece Pr p R Nprev i).om.g l q t 0| ≤
            B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) ∧
        ∀ m : Fin 2,
          |pd m ((piece Pr p R Nprev i).th.g l q t) 0| ≤ Cq * Real.log p.N ^ Cq * envScale p R 1 t ∧
          |pd m ((piece Pr p R Nprev i).om.g l q t) 0| ≤
              B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Ne, C₀, hC₀0, hE⟩ := node_column_ring_s_for_2_aux_envUpTo rg Pr β Cg hCg
  obtain ⟨Nr, Cr, hR⟩ := node_column_ring_s_for_2_aux_r470one rg Pr β Cg hCg
  obtain ⟨Cq, hCqdef⟩ : ∃ Cq : ℝ, Cq = C₀ + ∑ i ∈ Finset.range (Mβ + 2), max (Cr i) 0 := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (Mβ + 2), max (Cr i) 0 := Finset.sum_nonneg fun i _ ↦
      le_max_right _ _
  have hCq0 : 0 ≤ Cq := by rw [hCqdef]; linarith
  have hC₀le : C₀ ≤ Cq := by rw [hCqdef]; linarith
  have hCrle : ∀ i < Mβ + 2, max (Cr i) 0 ≤ Cq := by
    intro i hi; rw [hCqdef]
    have := Finset.single_le_sum (f := fun i' ↦ max (Cr i') 0) (fun i' _ ↦ le_max_right _ _)
        (Finset.mem_range.mpr hi)
    linarith
  refine ⟨max Ne Nr, Cq, hCq0, fun p hpβ hpN κ B R K Nprev hH hA i hi hiM t ht l q ↦ ?_⟩
  have hG := hH.gauge
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one_ring p R t hgr hN1 i hi
  have hes1 : 0 ≤ envScale p R 1 t := hes0.trans hes
  obtain ⟨⟨hsθ, -⟩, ⟨hsω, -⟩, -, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH i hi t ht l q
  have hdθ : Differentiable ℝ ((piece Pr p R Nprev i).th.g l q t) := hsθ.differentiable (by simp)
  have hdω : Differentiable ℝ ((piece Pr p R Nprev i).om.g l q t) := hsω.differentiable (by simp)
  have hKq : ∀ {K : ℝ}, K ≤ Cq → K * Real.log p.N ^ K * envScale p R i t ≤
      Cq * Real.log p.N ^ Cq * envScale p R 1 t := by
    intro K hK
    have hCL : K * Real.log p.N ^ K ≤ Cq * Real.log p.N ^ Cq := by
      rcases le_or_gt K 0 with hk | hk
      · exact (mul_nonpos_of_nonpos_of_nonneg hk (Real.rpow_nonneg hlog0 _)).trans (by positivity)
      · exact node_column_ring_s_for_2_aux_KlogK hlog1 hk.le hK
    exact mul_le_mul hCL hes hes0 (by positivity)
  have hUp := hE p hpβ ((le_max_left _ _).trans hpN) R K Nprev hH hA i hi (by omega)
  obtain ⟨hv1, hv2⟩ := hUp i hi le_rfl 0 (Nat.zero_le _) t ht l q
  have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; norm_num
  rw [hlam0, mul_one] at hv1 hv2
  have hvθ : |(piece Pr p R Nprev i).th.g l q t 0| ≤ Cq * Real.log p.N ^ Cq * envScale p R 1 t := by
    have h := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hv1 [] (by simp) 0
    exact h.trans (max_le (hKq hC₀le) (by positivity))
  have hvω : |(piece Pr p R Nprev i).om.g l q t 0| ≤
      B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) := by
    have h := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hv2 [] (by simp) 0
    exact h.trans (max_le (mul_le_mul_of_nonneg_left (hKq hC₀le) hνl) (by positivity))
  refine ⟨⟨hdθ, hdω⟩, hvθ, hvω, fun m ↦ ?_⟩
  rcases Nat.lt_or_ge i 2 with hi1 | hi2
  · have : i = 1 := by omega
    subst this
    obtain ⟨h1, h2, -, -⟩ := node_column_ring_s_for_2_aux_flat1 Pr p R Nprev t l q m
    rw [h1, h2, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · obtain ⟨hr1, hr2⟩ := hR p hpβ ((le_max_right _ _).trans hpN) R K Nprev hH hA i hi2
        (by omega) t ht l q
    have hlam : Layer.lamPow p 1 * p.N ^ (-(2 * p.β)) = 1 := by
      unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; norm_num
    have e1 : Cr i * Real.log p.N ^ Cr i * envScale p R (i - 1) t * Layer.lamPow p 1 *
        p.N ^ (-(2 * p.β)) =
        Cr i * Real.log p.N ^ Cr i * envScale p R (i - 1) t := by grind
    rw [e1] at hr1 hr2
    obtain ⟨hes0', hes'⟩ := envScale_le_envScale_one_ring p R t hgr hN1 (i - 1) (by omega)
    have hKq' : Cr i * Real.log p.N ^ Cr i * envScale p R (i - 1) t ≤
        Cq * Real.log p.N ^ Cq * envScale p R 1 t := by
      have hK : max (Cr i) 0 ≤ Cq := hCrle i (by omega)
      have hCL : Cr i * Real.log p.N ^ Cr i ≤ Cq * Real.log p.N ^ Cq := by
        rcases le_or_gt (Cr i) 0 with hk | hk
        · exact (mul_nonpos_of_nonpos_of_nonneg hk (Real.rpow_nonneg hlog0 _)).trans (by positivity)
        · exact node_column_ring_s_for_2_aux_KlogK hlog1 hk.le ((le_max_left _ _).trans hK)
      exact mul_le_mul hCL hes' hes0' (by positivity)
    have hpd : ∀ (f : R2 → ℝ), pd m f 0 = iteratedPartialDeriv [m] f 0 := fun f ↦ rfl
    constructor
    · have h := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hr1 [m] (by simp) 0
      rw [hpd]; exact h.trans (max_le hKq' (by positivity))
    · have h := Layer.abs_iteratedPartialDeriv_le_of_cnorm_le hr2 [m] (by simp) 0
      rw [hpd]; exact h.trans (max_le (mul_le_mul_of_nonneg_left hKq' hνl) (by positivity))

end Layer
end Ring
end EulerBlowup
