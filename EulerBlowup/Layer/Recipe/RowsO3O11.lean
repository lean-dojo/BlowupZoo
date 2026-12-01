/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PolyFam
import BoussinesqBlowup.Analysis.PresentationCalculus
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.Recipe.RowsO3O11.Advection

/-!
# Rows O7 to O11 of the source table

The rows O7, O9, O10 and O11 of the table of source bounds, the buoyancy-jet torque, the envelope
torque and the nodal and Taylor pumping terms (`row_O7`, `row_O9`, `row_O10`, `row_O11`). They use
the smoothness of the background swirl near an admissible node and the deviation of a Taylor
truncation from its value at the node (`taylorTrunc_sub_cnormOn_le`). Rows O3, O4 and O5 are in
`EulerBlowup.Layer.Recipe.RowsO3O11.Advection`.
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

/-- The closed ball of radius `2 ρ < 3 r₀ / 4` lies in the half-plane `x 1 > -3 r₀ / 4`. -/
theorem row_O7_s_pot_6_aux_hpρ (g : RingGeom) (ρ : ℝ) (hρ : 2 * ρ < 3 * g.r₀ / 4) :
    Metric.closedBall (0 : R2) (2 * ρ) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  intro x hx
  have h1 : |x 1| ≤ ‖x‖ := by
    have hn : ‖x‖ = √((x 0) ^ 2 + (x 1) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hn]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 0)])
  have hx' : ‖x‖ ≤ 2 * ρ := by simpa using hx
  change -(3 * g.r₀ / 4) < x 1
  have := neg_abs_le (x 1)
  linarith

/-- The slab of the window times the half-plane `x 1 > -3 r₀ / 4` lies in the region `r > 0` when
the node stays admissible. -/
theorem row_O7_s_pot_6_aux_hpN {g : RingGeom} {B : NodeBackground g}
    (hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t)) :
    Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine ⟨ht, ?_⟩
  have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
    have hn : ‖B.xc t‖ = √(((B.xc t) 0) ^ 2 + ((B.xc t) 1) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hn]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((B.xc t) 0)])
  have hxc : ‖B.xc t‖ ≤ g.R₀ / 2 := hok t ht
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hx' : -(3 * g.r₀ / 4) < x 1 := hx
  have := neg_abs_le ((B.xc t) 1)
  change 0 < g.r₀ + (B.xc t + x) 1
  have e : (B.xc t + x) 1 = (B.xc t) 1 + x 1 := rfl
  rw [e]; linarith

/-- The background swirl is smooth on the half-plane `x 1 > -3 r₀ / 4` at every time of the window.
-/
private theorem row_O7_s_pot_6_aux_thH {g : RingGeom} {B : NodeBackground g}
    (hwf : B.WellFormed) {s : ℝ}
    (hs : s ∈ Icc B.tIn B.τ) :
    ContDiffOn ℝ ∞ (B.Th s) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    row_O7_s_pot_6_aux_hpN hwf.node_ok
  have hF0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothTh.mono hsub
  exact hF0.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨hs, hy⟩)

/-- The ball of radius `min 1 (r₀ / 16)` lies in the half-plane `x 1 > -3 r₀ / 4`. -/
private theorem row_O7_s_pot_6_aux_SH (g : RingGeom) : Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) ⊆
    Ring3D.halfPlane (3 * g.r₀ / 4) := by
  intro x hx
  have hr := g.r₀_pos
  have h2 : 2 * (min 1 (g.r₀ / 16)) < 3 * g.r₀ / 4 := by
    have := min_le_right (1 : ℝ) (g.r₀ / 16); linarith
  exact row_O7_s_pot_6_aux_hpρ g (min 1 (g.r₀ / 16)) h2
      (Metric.closedBall_subset_closedBall
        (by have := (lt_min one_pos (by linarith : (0 : ℝ) < g.r₀/16)); linarith)
        (Metric.ball_subset_closedBall hx))

/-- Near an admissible node the effective buoyancy field is smooth on the ball of radius
`min 1 (r₀ / 16)` with `C^M` norm at most `J₀ P ^ (M + 1)`. -/
private theorem row_O7_s_pot_6_auxJet (g : RingGeom) (M : ℕ) :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ,
        ContDiffOn ℝ ∞ (B.Th s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        ContDiffOn ℝ ∞ (B.kappaEffN s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) M (B.kappaEffN s) ≤
          ENNReal.ofReal (J₀ * K.P ^ (M + 1)) := by
  obtain ⟨Bq, hBq, hq⟩ := rad_pow_inv_contDiffOn_and_cnormOn_le g 3 M
  refine ⟨2 ^ M * 2 * Bq, by positivity, fun p κ B R K Nprev Cg hH hM s hs ↦ ?_⟩
  set S := Metric.ball (0 : R2) (min 1 (g.r₀ / 16))
  have hSo : IsOpen S := Metric.isOpen_ball
  obtain ⟨hqs, -, hqb⟩ := hq B s (hH.wf.node_ok s hs)
  have hTh : ContDiffOn ℝ ∞ (B.Th s) S :=
    (row_O7_s_pot_6_aux_thH hH.wf hs).mono (row_O7_s_pot_6_aux_SH g)
  have hP1 : 1 ≤ K.P := K.P_one
  have hS2 : S ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (by norm_num))
  have hb1 : Analysis.cnormOn S M (B.Th s) ≤ ENNReal.ofReal (K.P ^ (M + 1)) :=
    (Analysis.cnormOn_mono_set hS2 _ _).trans (hH.taylorTh s hs M hM)
  have hb2 : Analysis.cnormOn S M (fun x ↦ 2 * B.Th s x) ≤ ENNReal.ofReal (2 * K.P ^ (M + 1)) := by
    have := Evolution.cnormOn_const_mul_le (S := S) 2 hb1
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have hfun : B.kappaEffN s = fun x ↦ (2 * B.Th s x) * (B.rad s x ^ 3)⁻¹ := by rfl
  have hmul := Evolution.cnormOn_mul_le hSo (contDiffOn_const.mul hTh) hqs
      (by positivity) hBq hb2 hqb
  refine ⟨hTh, ?_, ?_⟩
  · rw [hfun]; exact (contDiffOn_const.mul hTh).mul hqs
  · rw [hfun]; refine hmul.trans (le_of_eq ?_); ring_nf

/-- The Taylor truncation of order `M` of a function `f` whose `C^M` norm on a set `S` containing
the origin is at most `J`, minus `f 0`, is smooth, and on balls of radius `ℓ' ≤ 1` with `1 ≤ lam`
and `1 ≤ lam * ℓ'` its `C^i` norm is at most `KH * J * ℓ' * lam ^ i` for `i ≤ m`. -/
private theorem taylorTrunc_sub_cnormOn_le (M m : ℕ) :
    ∃ KH : ℝ, 0 ≤ KH ∧ ∀ (f : R2 → ℝ) (S : Set R2), (0 : R2) ∈ S → ∀ J : ℝ, 0 ≤ J →
      Analysis.cnormOn S M f ≤ ENNReal.ofReal J →
      ∀ (ℓ' lam : ℝ), 0 < ℓ' → ℓ' ≤ 1 → 1 ≤ lam → 1 ≤ lam * ℓ' →
        ContDiff ℝ ∞ (fun x ↦ Analysis.taylorTrunc M f x + -(f 0)) ∧
        ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i (fun x ↦
          Analysis.taylorTrunc M f x + -(f 0)) ≤
          ENNReal.ofReal (KH * J * ℓ' * lam ^ i) := by
  obtain ⟨CT, hCT, hT⟩ := Evolution.cnormOn_taylorTrunc_le M m 1
  obtain ⟨C1, hC1, hT1⟩ := Evolution.cnormOn_taylorTrunc_le M 1 1
  refine ⟨2 * C1 + CT, by positivity, fun f S h0S J hJ0 hfb ℓ' lam hℓ hℓ1 hlam hlamℓ ↦ ?_⟩
  have hjets : ∀ a b : ℕ, a + b ≤ M → |Analysis.mixedPartial a b f 0| ≤ J := by
    intro a b hab
    exact Evolution.abs_iterPartial_le_of_cnormOn hJ0 hfb _ (by simp; omega) 0 h0S
  set T := Analysis.taylorTrunc M f with hTdef
  have hTm : Analysis.cnormOn (Metric.ball (0 : R2) 1) m T ≤ ENNReal.ofReal (CT * J) :=
    hT f J hJ0 hjets
  have hT1' : Analysis.cnormOn (Metric.ball (0 : R2) 1) 1 T ≤ ENNReal.ofReal (C1 * J) :=
    hT1 f J hJ0 hjets
  have hTs : ContDiff ℝ ∞ T := by
    rw [hTdef, Analysis.taylorTrunc_eq_sum_monom]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hT0 : T 0 = f 0 := by
    have := Analysis.D3_1_jet M f 0 0
    simpa [Analysis.mixedPartial, iteratedPartialDeriv_word] using this
  have hhs : ContDiff ℝ ∞ (fun x ↦ T x + -(f 0)) := hTs.add contDiff_const
  have hgrad : ∀ x ∈ Metric.ball (0 : R2) 1, ‖fderiv ℝ (fun x ↦ T x + -(f 0)) x‖ ≤
      2 * (C1 * J) := by
    intro x hx
    have hfd : fderiv ℝ (fun x ↦ T x + -(f 0)) x = fderiv ℝ T x := by norm_num
    rw [hfd]
    refine (row_O4_s_asm_4_aux_p6Op _).trans ?_
    have hi : ∀ i : Fin 2, ‖fderiv ℝ T x (e i)‖ ≤ C1 * J := by
      intro i
      rw [Real.norm_eq_abs]
      have := Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hT1' [i] (by simp) x hx
      simpa [iteratedPartialDeriv_word, PDE.partialDeriv, e] using this
    linarith [hi 0, hi 1]
  have hlin : ∀ y ∈ Metric.ball (0 : R2) 1, |T y + -(f 0)| ≤ 2 * (C1 * J) * ‖y‖ := by
    intro y hy
    have h := (convex_ball (0 : R2) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hhs.differentiable (by simp)).differentiableAt) hgrad
        (Metric.mem_ball_self one_pos) hy
    rw [hT0] at h
    simpa [Real.norm_eq_abs] using h
  set Kh := (2 * C1 + CT) * J with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  have hball : ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) 1) i (fun x ↦ T x + -(f 0)) ≤
      ENNReal.ofReal Kh := by
    intro i hi
    refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    rcases w with _ | ⟨a, w⟩
    · have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
      calc |iteratedPartialDeriv [] (fun x ↦ T x + -(f 0)) x| = |T x + -(f 0)| := rfl
        _ ≤ 2 * (C1 * J) * ‖x‖ := hlin x hx
        _ ≤ 2 * (C1 * J) * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
        _ ≤ Kh := by rw [hKh]; nlinarith [hCT, hJ0]
    · rw [Analysis.iterPartial_add (hTs.of_le (by exact_mod_cast le_top)) contDiff_const
          (a :: w) le_rfl,
        Analysis.iterPartial_const (-(f 0)) (a :: w) (by simp)]
      simp only [add_zero]
      calc |iteratedPartialDeriv (a :: w) T x| ≤ CT * J :=
            Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hTm (a :: w)
              (by simpa using hw.trans hi) x hx
        _ ≤ Kh := by rw [hKh]; nlinarith [hC1, hJ0]
  have hsub : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) 1 := Metric.ball_subset_ball hℓ1
  have hgr := Layer.cnormOn_graded_of_nodeVanishing (imax := m) hℓ hlam hlamℓ hKh0
    (fun y hy ↦ (hlin y (hsub hy)).trans
      (mul_le_mul_of_nonneg_right (by rw [hKh]; nlinarith [hCT, hJ0]) (norm_nonneg _)))
    (fun i _ hi ↦ (Analysis.cnormOn_mono_set hsub _ _).trans (hball i hi))
  exact ⟨hhs, fun i hi ↦ (hgr i hi).trans (le_of_eq (by rw [hKh]))⟩

/-- The deviation `P_M κ - κ_C` of the buoyancy Taylor polynomial from its node value is smooth with
`C^i` norm on the ball of radius `ℓ'` at most `KH P ^ (M + 1) ℓ' λ ^ i`. -/
private theorem row_O7_s_pot_6_auxH (g : RingGeom) (M m : ℕ) :
    ∃ KH : ℝ, 0 ≤ KH ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ, ∀ (ℓ' lam : ℝ), 0 < ℓ' → ℓ' ≤ 1 → 1 ≤ lam → 1 ≤ lam * ℓ' →
        ContDiff ℝ ∞ (fun x ↦ B.PMkappa M s x - B.kappaC s) ∧
        ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i (fun x ↦
          B.PMkappa M s x - B.kappaC s) ≤
          ENNReal.ofReal (KH * K.P ^ (M + 1) * ℓ' * lam ^ i) := by
  obtain ⟨J₀, hJ₀, hjet⟩ := row_O7_s_pot_6_auxJet g M
  obtain ⟨KT, hKT, hT⟩ := taylorTrunc_sub_cnormOn_le M m
  refine ⟨KT * J₀, by positivity, fun p κ B R K Nprev Cg hH hM s hs ℓ' lam hℓ hℓ1 hlam hlamℓ ↦ ?_⟩
  obtain ⟨_, -, hfb⟩ := hjet p R K Nprev Cg hH hM s hs
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos K.P_one
  obtain ⟨hhs, hgr⟩ :=
    hT (B.kappaEffN s) _ (Metric.mem_ball_self (lt_min one_pos (by linarith [g.r₀_pos])))
    _ (by positivity) hfb ℓ' lam hℓ hℓ1 hlam hlamℓ
  have hgz : B.kappaC s = B.kappaEffN s 0 := by
    have hr : B.rad s 0 = B.rc s := by rw [row_O4_s_asm_4_aux_p6Rad]; simp
    simp only [NodeBackground.kappaEffN, NodeBackground.kappaC, NodeBackground.GamC, hr]
  have hPM : (fun x ↦ B.PMkappa M s x - B.kappaC s) =
      fun x ↦ Analysis.taylorTrunc M (B.kappaEffN s) x + -(B.kappaEffN s 0) := by
    funext x; rw [hgz]; rfl
  rw [hPM]
  exact ⟨hhs, fun i hi ↦ (hgr i hi).trans (le_of_eq (by ring_nf))⟩

/-- Gauge facts for row O7: `|g_z| ≤ 3 gauge⁵`, `ν, σ ≥ 0` and `N gauge⁻² ≤ ν σ`. -/
private theorem row_O7_s_pot_6_auxG (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (s : ℝ) (hs : s ∈ Icc B.tIn B.τ) :
    1 ≤ p.gauge Cg ∧ 0 < p.N ∧ 1 ≤ Real.log p.N ∧
    |B.gz s| ≤ 3 * p.gauge Cg ^ 5 ∧
    0 ≤ B.nu κ p.N ∧ 0 ≤ B.sigma κ ∧ p.N * (p.gauge Cg)⁻¹ ^ 2 ≤ B.nu κ p.N * B.sigma κ := by
  have hG := hH.gauge
  set P := p.gauge Cg
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hN : 0 < p.N := p.N_pos
  have hP1 : 1 ≤ P := by
    have := hG.Aflat; linarith [this.1, this.2]
  have hP0 : 0 < P := by linarith
  obtain ⟨hk0, _, hPk⟩ := hG.kappa
  obtain ⟨hA1, hAP⟩ := hG.Aflat
  have hxc : |B.xc s 1| ≤ g.r₀ / 8 := by
    have h1 : |B.xc s 1| ≤ ‖B.xc s‖ := by
      have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 := hH.wf.node_ok s hs
    unfold RingGeom.NodeOK at h2
    linarith [g.R₀_le]
  have hrc : 7 * g.r₀ / 8 ≤ B.rc s := by
    change 7 * g.r₀ / 8 ≤ Ring3D.rr g.r₀ (B.xc s)
    unfold Ring3D.rr
    linarith [neg_abs_le (B.xc s 1)]
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have hrc0 : 0 < B.rc s := by linarith
  have hr0P : g.r₀⁻¹ ≤ P := hH.r0_gauge.2
  have hGz : |B.G s 0| ≤ K.P ^ 2 := by
    have hGi : B.G s 0 = pd 0 (B.Th s) 0 := by simp [Layer.Background.G, e]
    rw [hGi]
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by have := K.P_one; positivity)
        (hH.taylorTh s hs 1 (by nlinarith))
      [0] (by simp) 0 (Metric.mem_ball_self (by norm_num))
  have hKP : K.P ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith [K.P_one]) hG.P 2
  have hgz : |B.gz s| ≤ 3 * P ^ 5 := by
    unfold NodeBackground.gz
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hrc0 3)]
    rw [div_le_iff₀ (pow_pos hrc0 3)]
    have h1 : (1 : ℝ) ≤ P * g.r₀ := by
      have : g.r₀⁻¹ * g.r₀ = 1 := inv_mul_cancel₀ hr0.ne'
      nlinarith [hr0P, hr0]
    have h2 : (7 * g.r₀ / 8) ^ 3 ≤ B.rc s ^ 3 := pow_le_pow_left₀ (by positivity) hrc 3
    have h3 : P ^ 2 * 1 ≤ P ^ 2 * (P * g.r₀) ^ 3 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by positivity)
    nlinarith [hGz, hKP, h2, h3, pow_pos hP0 2, pow_pos hP0 5, pow_pos hr0 3]
  have hνdef : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσdef : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hA0 : 0 < B.Aflat := by linarith
  have hPinv : 0 < P⁻¹ := inv_pos.mpr hP0
  have hν : p.N * P⁻¹ ≤ B.nu κ p.N := by
    rw [hνdef]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    rw [Real.le_sqrt hPinv.le (div_nonneg hk0.le hA0.le), le_div_iff₀ hA0]
    calc P⁻¹ ^ 2 * B.Aflat ≤ P⁻¹ ^ 2 * P := mul_le_mul_of_nonneg_left hAP (by positivity)
      _ = P⁻¹ * (P⁻¹ * P) := by ring
      _ = P⁻¹ := by rw [inv_mul_cancel₀ hP0.ne', mul_one]
      _ ≤ κ := hPk
  have hσ : P⁻¹ ≤ B.sigma κ := by
    rw [hσdef, Real.le_sqrt hPinv.le (mul_nonneg hk0.le hA0.le)]
    calc P⁻¹ ^ 2 = P⁻¹ * P⁻¹ := sq _
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hP1) hPinv.le
      _ ≤ κ * B.Aflat := by rw [mul_one]; exact hPk.trans (le_mul_of_one_le_right hk0.le hA1)
  refine ⟨hP1, hN, hlog, hgz, by rw [hνdef]; positivity,
      by rw [hσdef]; exact Real.sqrt_nonneg _, ?_⟩
  calc p.N * P⁻¹ ^ 2 = (p.N * P⁻¹) * P⁻¹ := by ring
    _ ≤ B.nu κ p.N * B.sigma κ := mul_le_mul hν hσ hPinv.le (by rw [hνdef]; positivity)

/-- Row O7 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the buoyancy-jet torque source of piece `j`
is smooth and row O7 holds with exponent `-2β`. -/
theorem row_O7 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O7).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O7
          (-(2 * p.β)) := by
  refine ⟨0, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨KH, hKH0, hHH⟩ := row_O7_s_pot_6_auxH g (Nat.ceil (1 / β ^ 2)) m
  refine ⟨2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / β ^ 2) : ℝ) + 5) * |Cg| + 1, ?_⟩
  intro p hβ _ κ B R K Nprev hH hA hjM hE s hs
  subst hβ
  obtain ⟨hP1, hN, hlog, -, hν0, hσ0, hνσ⟩ := row_O7_s_pot_6_auxG p R K Nprev Cg hH s hs
  have hG := hH.gauge
  set P := p.gauge Cg
  set L := Real.log p.N
  have hPL : P = L ^ Cg := rfl
  have hL0 : 0 < L := by linarith
  have hMeq : p.M = Nat.ceil (1 / p.β ^ 2) := rfl
  have hwin : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  set hf := fun x ↦ B.PMkappa p.M s x - B.kappaC s with hhfdef
  set w := fun x ↦ pd 0 (R.X s) x with hwdef
  have hrow : ∀ (l : ℕ) (q : Fin 2), ∃ (q' : Fin 2) (c : ℝ), |c| = p.N * l ∧
      (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O7).g l q s =
        fun x ↦ c * ((piece Pr p R Nprev j).th.g l q' s x * (hf x * w x)) := by
    intro l q
    have hNl : 0 ≤ p.N * l := by positivity
    fin_cases q
    · refine ⟨1, p.N * l, abs_of_nonneg hNl, ?_⟩
      funext x
      change (∑ q' : Fin 2, Layer.requad q' 0 (-((B.PMkappa p.M s x - B.kappaC s) *
        ((pieceFam Pr p R Nprev j j).th.g l q' s x * (p.N * l * pd 0 (R.X s) x)))) 0) = _
      simp only [Fin.sum_univ_two, Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero,
          hhfdef, hwdef, piece]
      ring
    · refine ⟨0, -(p.N * l), by rw [abs_neg, abs_of_nonneg hNl], ?_⟩
      funext x
      change (∑ q' : Fin 2, Layer.requad q' 0 (-((B.PMkappa p.M s x - B.kappaC s) *
        ((pieceFam Pr p R Nprev j j).th.g l q' s x * (p.N * l * pd 0 (R.X s) x)))) 1) = _
      simp only [Fin.sum_univ_two, Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero,
          hhfdef, hwdef, piece]
      ring
  have hsm := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj s hs
  have hb0 := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1
  have hPR := hH.phase s hs
  have hHX := hPR.hx
  set ℓ' := p.gammaStar * p.ell with hℓ'def
  set lam := p.N ^ (2 * p.β) with hlamdef
  have hℓ0 : 0 < ℓ' := hPR.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hPR.ℓ'_le.trans (min_le_left _ _)
  have hγ1 : 1 ≤ p.gammaStar := hPR.one_le_γ
  have hγP : p.gammaStar ≤ P := hG.gammaStar
  have hCX : 0 < K.CX := K.CX_pos
  have hCXP : K.CX ≤ P := hG.CX
  have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hlam1 : 1 ≤ lam := Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge])
      (by linarith [p.β_pos])
  have hlaml : lam * p.ell = 1 := by
    rw [hlamdef, hell, Real.rpow_neg hN.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hN _).ne']
  have hlamℓ : 1 ≤ lam * ℓ' := by
    rw [hℓ'def, show lam * (p.gammaStar * p.ell) =
        p.gammaStar * (lam * p.ell) by ring, hlaml, mul_one]
    exact hγ1
  have hlampow : ∀ i : ℕ, Layer.lamPow p i = lam ^ i := by
    intro i; rw [hlamdef, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  obtain ⟨hhs, hhb⟩ := hHH p R K Nprev Cg hH (hMeq ▸ hwin) s hs ℓ' lam hℓ0 hℓ1 hlam1 hlamℓ
  rw [← hMeq] at hhs hhb
  have hXG : R.X s = Analysis.Poly.eval (R.Xt s) := rfl
  obtain ⟨hRs, hRvan⟩ := Layer.poly_sub_linear_high_deriv_eq_zero (R.Xt s)
  have hDX : Differentiable ℝ (R.X s) := by rw [hXG]; exact Analysis.R10_propagator_aux1 _
  have hT1s : ContDiff ℝ (⊤ : ℕ∞) (Analysis.taylorTrunc 1 (R.X s)) := by
    rw [Analysis.taylorTrunc_eq_sum_monom]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (R.X s)) := hT1s.differentiable (by simp)
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X s) := by
    have : R.X s = fun x ↦
        (Analysis.Poly.eval (R.Xt s) x - Analysis.taylorTrunc 1 (Analysis.Poly.eval (R.Xt s)) x) +
        Analysis.taylorTrunc 1 (R.X s) x := by funext x; rw [hXG]; ring
    rw [this]; exact hRs.add (hXG ▸ hT1s)
  have hws : ContDiff ℝ ∞ w := (contDiff_infty_iff_fderiv.mp hXs).2.clm_apply contDiff_const
  set hfun := fun x ↦ pd 0 (R.X s) x - pd 0 (R.X s) 0 with hhfun
  have hheq : hfun = iteratedPartialDeriv [0]
      (fun x ↦ Analysis.Poly.eval (R.Xt s) x -
        Analysis.taylorTrunc 1 (Analysis.Poly.eval (R.Xt s)) x) := by
    funext x
    rw [hhfun, ← hXG]
    change pd 0 (R.X s) x - pd 0 (R.X s) 0 =
      ∂[0] (fun x ↦ R.X s x - Analysis.taylorTrunc 1 (R.X s) x) x
    have : (fun x ↦ R.X s x - Analysis.taylorTrunc 1 (R.X s) x) =
        fun x ↦ R.X s x + (-1) * Analysis.taylorTrunc 1 (R.X s) x := by
      funext y; ring
    rw [this, Analysis.partialDeriv_add hDX (hDT.const_mul _), Analysis.partialDeriv_const_mul]
    beta_reduce
    rw [Analysis.partialDeriv_taylorTrunc_one]
    simp only [pd, e, Fin.isValue, PDE.partialDeriv, neg_mul, one_mul]
    ring
  have hhfuns : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [hheq]; exact contDiff_top_iteratedPartialDeriv hRs [0]
  have hc0 : |pd 0 (R.X s) 0| ≤ p.gammaStar := by
    have h1 : |pd 0 (R.X s) 0| ≤ gradSize (R.X s) 0 := by
      unfold pd gradSize
      calc |fderiv ℝ (R.X s) 0 (e 0)| = ‖fderiv ℝ (R.X s) 0 (e 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (R.X s) 0‖ * ‖e 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (R.X s) 0‖ := by simp [e]
    exact h1.trans hHX.grad_upper
  have hwdec : w = fun x ↦ hfun x + pd 0 (R.X s) 0 := by funext x; simp [hwdef, hhfun]
  have hB : ∀ (v : List (Fin 2)) (y : R2), y ∈ Metric.ball (0 : R2) (2 * ℓ') →
      |iteratedPartialDeriv v w y| ≤ K.CX + p.gammaStar := by
    intro v y hy
    rw [hwdec, Analysis.iterPartial_add (hhfuns.of_le (by exact_mod_cast le_top))
        contDiff_const v le_rfl]
    have hfirst : |iteratedPartialDeriv v hfun y| ≤ K.CX := by
      rw [hheq, ← Analysis.iterPartial_append]
      rcases Nat.lt_or_ge (p.M + 2) (v.length + 1) with hbig | hsmall
      · rw [hRvan (v ++ [0]) (by simp; omega) y, abs_zero]; exact hCX.le
      · have hnl := hHX.nonlin (v.length + 1) hsmall
        have h1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) hnl
            (v ++ [0]) (by simp) y hy
        refine h1.trans (mul_le_of_le_one_right hCX.le (pow_le_one₀ hℓ0.le hℓ1))
    have hsecond : |iteratedPartialDeriv v (fun _ : R2 ↦ pd 0 (R.X s) 0) y| ≤ p.gammaStar := by
      rcases v with _ | ⟨a, v⟩
      · exact hc0
      · rw [Analysis.iterPartial_const _ (a :: v) (by simp), abs_zero]
        exact zero_le_one.trans hγ1
    exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  set Aw := K.CX + p.gammaStar with hAwdef
  have hAw0 : 0 ≤ Aw := by positivity
  have hsub2 : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hwb : ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i w ≤
      ENNReal.ofReal (Aw * lam ^ i) := by
    intro i _
    refine (BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun v _ y hy ↦
        hB v y (hsub2 hy)).trans ?_
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hAw0 (one_le_pow₀ hlam1))
  have hSo : IsOpen (Metric.ball (0 : R2) ℓ') := Metric.isOpen_ball
  have hA0 : 0 ≤ KH * K.P ^ (p.M + 1) * ℓ' := by have := K.P_one; positivity
  set Ahw := 2 ^ m * (KH * K.P ^ (p.M + 1) * ℓ') * Aw with hAhwdef
  have hAhw0 : 0 ≤ Ahw := by positivity
  have hhw : ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i (fun x ↦ hf x * w x) ≤
      ENNReal.ofReal (Ahw * lam ^ i) := by
    intro i hi
    have h := Layer.cnormOn_mul_le_graded hSo (n := i) hhs.contDiffOn hws.contDiffOn hA0 hAw0 hlam1
      (fun i' hi' ↦ hhb i' (hi'.trans hi)) (fun i' hi' ↦ hwb i' (hi'.trans hi))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hAhwdef]
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hi
    have : 0 ≤ (KH * K.P ^ (p.M + 1) * ℓ') * Aw * lam ^ i := by positivity
    nlinarith
  constructor
  · intro l q
    obtain ⟨q', c, -, hr⟩ := hrow l q
    rw [hr]
    exact contDiff_const.mul ((hsm l q').1.1.mul (hhs.mul hws))
  intro l q
  obtain ⟨q', c, hc, hr⟩ := hrow l q
  rw [hr]
  show Analysis.cnorm m (fun x ↦ c * ((piece Pr p R Nprev j).th.g l q' s x * (hf x * w x))) ≤
    rowRhsOm p κ B R (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1)
      j m s l (-(2 * p.β))
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have h0 : (fun x ↦ c * ((piece Pr p R Nprev j).th.g 0 q' s x * (hf x * w x))) = fun _ ↦ 0 := by
      cas
    rw [h0, Analysis.cnorm_zero]; exact bot_le
  set gg := (piece Pr p R Nprev j).th.g l q' s
  have hE0 : 0 ≤ envScale p R j s := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hN _).le)
        (Real.rpow_pos_of_pos hN _).le
  set Bg := |C₀| * L ^ |C₀| * envScale p R j s with hBgdef
  have hBg0 : 0 ≤ Bg := by positivity
  have hgb : ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i gg ≤
      ENNReal.ofReal (Bg * lam ^ i) := by
    intro i hi
    have henv := (hE j hj le_rfl i (by omega) s hs l q').1
    have henv' : Analysis.cnorm i gg ≤
        ENNReal.ofReal (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p i) := henv
    calc Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i gg ≤ Analysis.cnorm i gg := by
          rw [← Analysis.cnormOn_univ]; exact Analysis.cnormOn_mono_set (subset_univ _) _ _
      _ ≤ ENNReal.ofReal (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p i) := henv'
      _ ≤ ENNReal.ofReal (Bg * lam ^ i) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hlampow, hBgdef]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hE0
          calc C₀ * L ^ C₀ ≤ |C₀| * L ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg hL0.le _)
            _ ≤ |C₀| * L ^ |C₀| :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (abs_nonneg _)
  have hprod := Layer.cnormOn_mul_le_graded hSo (n := m) (hsm l q').1.1.contDiffOn
      (hhs.mul hws).contDiffOn
    hBg0 hAhw0 hlam1 hgb hhw
  obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
  have hsuppg : tsupport gg ⊆ Metric.ball (0 : R2) ℓ' := (hrows j hj l q').1.trans hseed
  have hsupp : tsupport (fun x ↦ c * (gg x * (hf x * w x))) ⊆ Metric.ball (0 : R2) ℓ' :=
    (closure_mono ((Function.support_mul_subset_right _ _).trans
      (Function.support_mul_subset_left _ _))).trans hsuppg
  have hrowsm : ContDiff ℝ m (fun x ↦ c * (gg x * (hf x * w x))) :=
    (contDiff_const.mul ((hsm l q').1.1.mul (hhs.mul hws))).of_le (by exact_mod_cast le_top)
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsupp]
  have hA' : 0 ≤ 2 ^ m * Bg * Ahw * lam ^ m := by positivity
  refine (BoussinesqBlowup.Evolution.cnormOn_const_mul_le c hprod).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [hc]
  have hKP : K.P ^ (p.M + 1) ≤ P ^ (p.M + 1) := pow_le_pow_left₀ (by linarith [K.P_one]) hG.P _
  have hℓP : ℓ' ≤ P * p.N ^ (-(2 * p.β)) := by
    rw [hℓ'def, hell]; exact mul_le_mul_of_nonneg_right hγP (Real.rpow_pos_of_pos hN _).le
  have hAwP : Aw ≤ 2 * P := by rw [hAwdef]; linarith
  have hN2β : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hN _
  have hpow : P ^ (p.M + 5) * L ^ |C₀| ≤
      L ^ (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) := by
    rw [hPL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have : ((p.M : ℕ) : ℝ) = (Nat.ceil (1 / p.β ^ 2) : ℝ) := by rw [hMeq]
    push_cast
    rw [this]
    have h2m : (0 : ℝ) ≤ 2 * 4 ^ m * KH * |C₀| := by positivity
    have hcg : Cg * ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) ≤
        |Cg| * ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity)
    linarith
  have hCpos :
      0 < (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) := by
    positivity
  have hlamm : lam ^ m = Layer.lamPow p m := (hlampow m).symm
  have h4 : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have h3 : (2 * 4 ^ m * KH * |C₀|) * (P ^ (p.M + 5) * L ^ |C₀|) ≤
      (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
      (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) :=
    mul_le_mul
      (by linarith [abs_nonneg C₀,
           mul_nonneg (by positivity : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) (abs_nonneg Cg)])
      hpow
      (by positivity) hCpos.le
  have h3' : (2 * (2 ^ m * 2 ^ m) * KH * |C₀|) * (P ^ (p.M + 5) * L ^ |C₀|) ≤
      (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
      (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) := by
    grind
  have hNνσ : p.N ≤ B.nu κ p.N * B.sigma κ * P ^ 2 := by
    calc p.N = p.N * P⁻¹ ^ 2 * P ^ 2 := by field_simp
      _ ≤ B.nu κ p.N * B.sigma κ * P ^ 2 := mul_le_mul_of_nonneg_right hνσ (sq_nonneg _)
  have hE' : 0 ≤ envScale p R j s * Layer.lamPow p m :=
    mul_nonneg hE0 (Real.rpow_pos_of_pos hN _).le
  have hpre : 0 ≤ (l : ℝ) * (envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β)) := by
    positivity
  calc p.N * l * (2 ^ m * Bg * Ahw * lam ^ m)
      = p.N * l * (2 ^ m * 2 ^ m) * (KH * K.P ^ (p.M + 1) * ℓ' * Aw) * Bg * lam ^ m := by
        rw [hAhwdef]; ring
    _ ≤ p.N * l * (2 ^ m * 2 ^ m) * (KH * P ^ (p.M + 1) * (P * p.N ^ (-(2 * p.β))) * (2 * P)) *
        Bg * lam ^ m := by
        gcongr
    _ = (l * (envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β))) *
          ((2 * (2 ^ m * 2 ^ m) * KH * |C₀|) * (P ^ (p.M + 3) * L ^ |C₀|)) * p.N := by
        rw [hBgdef, hlamm]; ring
    _ ≤ (l * (envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β))) *
          ((2 * (2 ^ m * 2 ^ m) * KH * |C₀|) * (P ^ (p.M + 3) * L ^ |C₀|)) *
            (B.nu κ p.N * B.sigma κ * P ^ 2) :=
        mul_le_mul_of_nonneg_left hNνσ (mul_nonneg hpre (by positivity))
    _ = (l * (envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β))) *
        (B.nu κ p.N * B.sigma κ) *
          ((2 * (2 ^ m * 2 ^ m) * KH * |C₀|) * (P ^ (p.M + 5) * L ^ |C₀|)) := by ring
    _ ≤ (l * (envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β))) *
        (B.nu κ p.N * B.sigma κ) *
          ((2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
            (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1)) :=
        mul_le_mul_of_nonneg_left h3' (mul_nonneg hpre (mul_nonneg hν0 hσ0))
    _ = B.nu κ p.N * l *
        ((2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
          (2 * 4 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) *
          B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by ring

/-- Near an admissible node the effective buoyancy field has `C^M` norm at most `J₀ P ^ (M + 2)` on
the ball of radius `min 1 (r₀ / 16)`. -/
private theorem row_O9_aux_kJetK (g : RingGeom) (M : ℕ) :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ,
        ContDiffOn ℝ ∞ (B.Th s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        ContDiffOn ℝ ∞ (B.kappaEffN s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) M (B.kappaEffN s) ≤
          ENNReal.ofReal (J₀ * K.P ^ (M + 2)) := by
  obtain ⟨Bq, hBq, hq⟩ := rad_pow_inv_contDiffOn_and_cnormOn_le g 3 M
  refine ⟨2 ^ M * 2 * Bq, by positivity, fun p κ B R K Nprev Cg hH hM s hs ↦ ?_⟩
  set S := Metric.ball (0 : R2) (min 1 (g.r₀ / 16))
  have hSo : IsOpen S := Metric.isOpen_ball
  obtain ⟨hqs, -, hqb⟩ := hq B s (hH.wf.node_ok s hs)
  have hSN : S ⊆ halfPlaneN g (B.xc s) := by
    intro x hx
    have hxc : ‖B.xc s‖ ≤ g.R₀ / 2 := hH.wf.node_ok s hs
    have h1 : |B.xc s 1| ≤ ‖B.xc s‖ := by have := PiLp.norm_apply_le (B.xc s) 1; simpa using this
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have hxn : ‖x‖ < g.r₀ / 16 := lt_of_lt_of_le (mem_ball_zero_iff.1 hx) (min_le_right _ _)
    have hR := g.R₀_le; have hr := g.r₀_pos
    change 0 < g.radN (B.xc s) x
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    have := neg_abs_le (B.xc s 1); have := neg_abs_le (x 1)
    linarith
  have hThS : ContDiffOn ℝ ∞ (B.Th s) S := by
    exact hH.wf.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨hs, hSN hy⟩)
  have hP1 : 1 ≤ K.P := K.P_one
  have hS2 : S ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (by norm_num))
  have hb1 : Analysis.cnormOn S M (B.Th s) ≤ ENNReal.ofReal (K.P ^ (M + 2)) := by
    calc Analysis.cnormOn S M (B.Th s) ≤
          Analysis.cnormOn (Metric.ball (0 : R2) 2) M (B.Th s) := Analysis.cnormOn_mono_set hS2 _ _
      _ ≤ ENNReal.ofReal (K.P ^ (M + 1)) := hH.taylorTh s hs M (by omega)
      _ ≤ ENNReal.ofReal (K.P ^ (M + 2)) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hP1 (by omega))
  have hb2 : Analysis.cnormOn S M (fun x ↦ 2 * B.Th s x) ≤ ENNReal.ofReal (2 * K.P ^ (M + 2)) := by
    have := Evolution.cnormOn_const_mul_le (S := S) 2 hb1
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have hfun : B.kappaEffN s = fun x ↦ (2 * B.Th s x) * (B.rad s x ^ 3)⁻¹ := by rfl
  have hmul := Evolution.cnormOn_mul_le hSo (contDiffOn_const.mul hThS) hqs
      (by positivity) hBq hb2 hqb
  refine ⟨hThS, ?_, ?_⟩
  · rw [hfun]; exact (contDiffOn_const.mul hThS).mul hqs
  · rw [hfun]; refine hmul.trans (le_of_eq ?_); ring_nf

/-- Row O9 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the envelope torque source of piece `j` is
smooth and row O9 holds with exponent `-1 + 2β`. -/
theorem row_O9 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O9).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O9
          (-1 + 2 * p.β) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ _ ↦
      absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨J₀, hJ₀0, hJ⟩ := row_O9_aux_kJetK g M₀
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  refine ⟨N₂, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨CT, hCT0, hT⟩ := BoussinesqBlowup.Evolution.cnormOn_taylorTrunc_le M₀ m 3
  refine ⟨2 ^ m * (|C₀| + 1) * (CT * J₀ + 1) + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA hjM hE t ht
  refine ⟨(src_rows_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht).2 RowOmega.O9, ?_⟩
  intro l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := 2 ^ m * (|C₀| + 1) * (CT * J₀ + 1) + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hCdef
  have hC1 : 2 ^ m * |C₀| * (CT * J₀) ≤ C := by
    have : 0 ≤ 2 ^ m * (CT * J₀) := by positivity
    have : 0 ≤ (2 : ℝ) ^ m := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 3) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 3) ≤ ((M₀ : ℝ) + 4) * |Cg| := by
      nlinarith [abs_nonneg Cg, le_abs_self Cg, neg_abs_le Cg]
    have : 0 ≤ 2 ^ m * (|C₀| + 1) * (CT * J₀ + 1) := by positivity
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  change Analysis.cnorm m ((Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
    ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * B.sigma κ * envScale p R j t *
      Layer.lamPow p m * p.N ^ (-1 + 2 * p.β)))
  rw [← hLdef]
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  obtain ⟨gθ, hgdef⟩ : ∃ gθ : R2 → ℝ, gθ = (piece Pr p R Nprev j).th.g l s t := ⟨_, rfl⟩
  have hcoef : (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ (-1) * (∂[0] gθ x * B.PMkappa p.M t x) := by
    funext x
    rw [hgdef]
    simp only [Def46r.FtO_torqueEnv, hZ, Fin.sum_univ_two, Layer.requad, Fin.isValue, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false]
    fin_cases s <;> simp [pd, PDE.partialDeriv, e] <;> ring
  rw [hcoef]
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hlamdef : ∀ n : ℕ, Layer.lamPow p n = p.N ^ (2 * p.β * (n : ℝ)) := fun n ↦ rfl
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlam_mono : ∀ a b : ℕ, a ≤ b → Layer.lamPow p a ≤ Layer.lamPow p b := by
    intro a b hab
    rw [hlamdef, hlamdef]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      nlinarith [p.β_pos])
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hrhs0 : 0 ≤ B.nu κ p.N * l * (C * L ^ C * B.sigma κ * envScale p R j t *
      Layer.lamPow p m * p.N ^ (-1 + 2 * p.β)) := by
    have := hlam m; have : 0 < L ^ C := Real.rpow_pos_of_pos hLpos _
    have : 0 < p.N ^ (-1 + 2 * p.β) := Real.rpow_pos_of_pos hNpos _
    have : 0 ≤ B.nu κ p.N := by rw [hν]; positivity
    have : 0 ≤ B.sigma κ := by rw [hσ]; exact Real.sqrt_nonneg _
    positivity
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hg0 : gθ = fun _ ↦ 0 := hgdef ▸ (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1 s t
    have hz : (fun x ↦ (-1) * (∂[0] gθ x * B.PMkappa p.M t x)) = fun _ ↦ (0 : ℝ) := by
      funext x; rw [hg0]; simp [PDE.partialDeriv]
    rw [hz]
    exact Analysis.cnorm_zero_le m _ hrhs0
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hgs : ContDiff ℝ ∞ gθ :=
    hgdef ▸ (piece_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht l s).1.1
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ1 : p.ell ≤ 1 := by
    unfold Layer.LayerParams.ell
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [p.β_pos])
  have hDs : ContDiff ℝ (⊤ : ℕ∞) (∂[0] gθ) := contDiff_top_iteratedPartialDeriv hgs [0]
  have hDsupp : tsupport (∂[0] gθ) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    (tsupport_iteratedPartialDeriv_subset [0] _).trans (hgdef ▸ ((hsupp1 j hj l s).1.trans hsupp2))
  set A0 : ℝ := |C₀| * L ^ C₀ * envScale p R j t with hA0
  have hA00 : 0 ≤ A0 := by have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _; positivity
  have hAg : ∀ u : List (Fin 2), u.length ≤ m → ∀ y,
      |iteratedPartialDeriv u (∂[0] gθ) y| ≤ A0 * Layer.lamPow p (u.length + 1) := by
    intro u hu y
    have happ : iteratedPartialDeriv u (∂[0] gθ) = iteratedPartialDeriv (u ++ [0]) gθ := by
      rw [Analysis.iterPartial_append]; rfl
    rw [happ]
    have h1 := (hE j hj le_rfl (u.length + 1) (by omega) t ht l s).1
    simp only [pieces] at h1
    rw [← hgdef] at h1
    have h2 : Analysis.cnorm (u.length + 1) gθ ≤
        ENNReal.ofReal (A0 * Layer.lamPow p (u.length + 1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have h0 : 0 ≤ L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1) := by cas
      calc C₀ * Real.log p.N ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1)
          = C₀ * (L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1)) := by rw [hLdef]; ring
        _ ≤ |C₀| * (L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by have := hlam (u.length + 1); positivity) h2
      (u ++ [0]) (by simp) y
  have hMcond : M₀ + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hMeq]; nlinarith
  obtain ⟨-, -, hfb⟩ := hJ p R K Nprev Cg hS hMcond t ht
  set J : ℝ := J₀ * K.P ^ (M₀ + 2) with hJdef
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos K.P_one
  have hJ0 : 0 ≤ J := by positivity
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) :=
    Metric.mem_ball_self (lt_min one_pos (by linarith [g.r₀_pos]))
  have hjets : ∀ a b : ℕ, a + b ≤ M₀ → |Analysis.mixedPartial a b (B.kappaEffN t) 0| ≤ J := by
    intro a b hab
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hJ0 hfb _ (by simp; omega) 0 h0S
  have hTT := hT (B.kappaEffN t) J hJ0 hjets
  have hPM : B.PMkappa p.M t = Analysis.taylorTrunc M₀ (B.kappaEffN t) := by rw [← hMeq]; rfl
  have hPMs : ContDiff ℝ (⊤ : ℕ∞) (B.PMkappa p.M t) := by
    have h : B.PMkappa p.M t = fun x ↦ ∑ i ∈ Finset.range (p.M + 1), ∑ j ∈ Finset.range (i + 1),
        Analysis.monom j (i - j) x / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) (B.kappaEffN t) 0 := by rfl
    rw [h]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((Analysis.monom_contDiff j (i - j)).div_const _).mul contDiff_const
  have hBh : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) 3,
      |iteratedPartialDeriv v (B.PMkappa p.M t) y| ≤ CT * J := by
    intro v hv y hy
    rw [hPM]
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hTT v hv y hy
  set Mb : ℝ := A0 * Layer.lamPow p (m + 1) * (CT * J) with hMb
  have hMb0 : 0 ≤ Mb := by have := hlam (m + 1); positivity
  have hℓ'1 : p.gammaStar * p.ell ≤ 1 := by
    have hγg : p.gammaStar ≤ L ^ Cg := hG.gammaStar
    have h2 := hN₂ p.N hN
    rw [← hLdef] at h2
    unfold Layer.LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ L ^ Cg * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hsuppS : tsupport (∂[0] gθ) ⊆ Metric.ball (0 : R2) 3 :=
    hDsupp.trans (Metric.ball_subset_ball (by linarith))
  have hprod : Analysis.cnorm m (fun x ↦ ∂[0] gθ x * B.PMkappa p.M t x) ≤
      ENNReal.ofReal (2 ^ m * Mb) := by
    refine Layer.cnorm_mul_le_of_tsupport_subset (Metric.ball (0 : R2) 3) m (∂[0] gθ)
      (B.PMkappa p.M t) (fun a ↦ A0 * Layer.lamPow p (a + 1)) (fun _ ↦ CT * J)
      (hDs.of_le (by exact_mod_cast le_top)) (hPMs.of_le (by exact_mod_cast le_top)) hsuppS hAg hBh
      (fun a ↦ by have := hlam (a + 1); positivity) Mb hMb0 ?_
    intro a b hab
    calc A0 * Layer.lamPow p (a + 1) * (CT * J) ≤ A0 * Layer.lamPow p (m + 1) * (CT * J) := by
          have := hlam_mono (a + 1) (m + 1) (by omega)
          gcongr
      _ = Mb := rfl
  refine (Layer.cnorm_const_mul_le_of_le (by positivity) hprod (-1)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_neg, abs_one, one_mul]
  have hgauge : p.gauge Cg = L ^ Cg := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  have hlam1 : Layer.lamPow p (m + 1) = Layer.lamPow p m * p.N ^ (2 * p.β) := by
    rw [hlamdef, hlamdef, ← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hNrw : p.N * p.N ^ (-1 + 2 * p.β) = p.N ^ (2 * p.β) := by
    rw [show (-1 + 2 * p.β) = (2 * p.β) + (-1 : ℝ) by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
    field_simp
  have hPg : K.P ≤ L ^ Cg := hG.P
  have hKP : K.P ^ (M₀ + 2) ≤ L ^ (Cg * ((M₀ : ℝ) + 2)) := by
    calc K.P ^ (M₀ + 2) ≤ (L ^ Cg) ^ (M₀ + 2) := pow_le_pow_left₀ hP0.le hPg _
      _ = L ^ (Cg * ((M₀ : ℝ) + 2)) := by
          rw [← Real.rpow_natCast (L ^ Cg) (M₀ + 2), ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hpow : L ^ C₀ * L ^ (Cg * ((M₀ : ℝ) + 2)) * L ^ Cg ≤ L ^ C := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hkey : 2 ^ m * (|C₀| * L ^ C₀) * (CT * J) ≤ κ * (C * L ^ C) := by
    have h1 : 2 ^ m * (|C₀| * L ^ C₀) * (CT * J) =
        (2 ^ m * |C₀| * (CT * J₀)) * (L ^ C₀ * K.P ^ (M₀ + 2)) := by
      linarith
    have h2 : (2 ^ m * |C₀| * (CT * J₀)) * (L ^ C₀ * K.P ^ (M₀ + 2)) ≤
        C * (L ^ C₀ * L ^ (Cg * ((M₀ : ℝ) + 2))) := by
      apply mul_le_mul hC1 _ (by positivity) hC0
      exact mul_le_mul_of_nonneg_left hKP (Real.rpow_nonneg hLpos.le _)
    have h3 : C * (L ^ C₀ * L ^ (Cg * ((M₀ : ℝ) + 2))) =
        (L ^ Cg)⁻¹ * (C * (L ^ C₀ * L ^ (Cg * ((M₀ : ℝ) + 2)) * L ^ Cg)) := by
      have : (L ^ Cg) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      field_simp
    have h4 : (L ^ Cg)⁻¹ * (C * (L ^ C₀ * L ^ (Cg * ((M₀ : ℝ) + 2)) * L ^ Cg)) ≤
        κ * (C * L ^ C) := by
      apply mul_le_mul (hgauge ▸ hk2) (mul_le_mul_of_nonneg_left hpow hC0) (by positivity) hk0.le
    linarith [h1.le, h2, h3.le, h4]
  have hrest : 0 ≤ envScale p R j t * Layer.lamPow p m * p.N ^ (2 * p.β) := by cas
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  clear_value Mb A0 L C J
  calc 2 ^ m * Mb = (2 ^ m * (|C₀| * L ^ C₀) * (CT * J)) *
        (envScale p R j t * Layer.lamPow p m * p.N ^ (2 * p.β)) := by
        grind
    _ ≤ (κ * (C * L ^ C)) * (envScale p R j t * Layer.lamPow p m * p.N ^ (2 * p.β)) :=
        mul_le_mul_of_nonneg_right hkey hrest
    _ ≤ (κ * (C * L ^ C)) * (envScale p R j t * Layer.lamPow p m * p.N ^ (2 * p.β)) * l := by
        have h0 : 0 ≤ (κ * (C * L ^ C)) * (envScale p R j t * Layer.lamPow p m * p.N ^ (2 * p.β)) :=
          mul_nonneg (mul_nonneg hk0.le (mul_nonneg hC0 (Real.rpow_nonneg hLpos.le _))) hrest
        calc _ = (κ * (C * L ^ C)) *
              (envScale p R j t * Layer.lamPow p m * p.N ^ (2 * p.β)) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl1 h0
    _ = (p.N * κ) * l * (C * L ^ C * envScale p R j t * Layer.lamPow p m *
        p.N ^ (-1 + 2 * p.β)) := by
        grind
    _ = B.nu κ p.N * l * (C * L ^ C * B.sigma κ * envScale p R j t * Layer.lamPow p m *
        p.N ^ (-1 + 2 * p.β)) := by
        rw [← hνσ]; ring

/-- Row O10 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the nodal pumping source of piece `j` is
smooth and row O10 holds with exponent `-1`. -/
theorem row_O10 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O10).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s
          .O10 (-1) := by
  refine ⟨Real.exp 1, fun m j hj C₀ ↦ ⟨3 * |C₀| + 7 * |Cg| + 1, ?_⟩⟩
  intro p hβ _ κ B R K Nprev hH hA hjM hE s hs
  obtain ⟨hP1, hN, hlog, hgz, hν0, hσ0, hνσ⟩ := row_O7_s_pot_6_auxG p R K Nprev Cg hH s hs
  set P := p.gauge Cg
  set L := Real.log p.N
  have hPL : P = L ^ Cg := rfl
  have hrow : ∀ (l : ℕ) (q : Fin 2),
      (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O10).g l q s =
      fun x ↦ -B.gz s * (piece Pr p R Nprev j).th.g l q s x := by
    intro l q; funext x; rfl
  have hsm := piece_smooth_ring Pr β Cg p hβ R K Nprev hH j hj s hs
  have hb0 := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1
  constructor
  · intro l q
    rw [hrow]
    exact contDiff_const.mul (hsm l q).1.1
  intro l q
  rw [hrow]
  show Analysis.cnorm m (fun x ↦ -B.gz s * (piece Pr p R Nprev j).th.g l q s x) ≤
    rowRhsOm p κ B R (3 * |C₀| + 7 * |Cg| + 1) j m s l (-1)
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have h0 : (fun x ↦ -B.gz s * (piece Pr p R Nprev j).th.g 0 q s x) = fun _ ↦ 0 := by grind
    rw [h0, Analysis.cnorm_zero]; exact bot_le
  have henv := (hE j hj le_rfl m (by omega) s hs l q).1
  have henv' : Analysis.cnorm m ((piece Pr p R Nprev j).th.g l q s) ≤
      ENNReal.ofReal (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p m) := henv
  have hE0 : 0 ≤ envScale p R j s := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hN _).le)
        (Real.rpow_pos_of_pos hN _).le
  have hlam : 0 ≤ Layer.lamPow p m := (Real.rpow_pos_of_pos hN _).le
  set E := envScale p R j s * Layer.lamPow p m with hEdef
  have hL0 : 0 < L := by linarith
  have hmax : max (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p m) 0 ≤ |C₀| * L ^ |C₀| * E := by
    refine max_le ?_ (by positivity)
    rw [hEdef, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hlam
    apply mul_le_mul_of_nonneg_right _ hE0
    calc C₀ * L ^ C₀ ≤ |C₀| * L ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hL0.le _)
      _ ≤ |C₀| * L ^ |C₀| :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (abs_nonneg _)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hpow : P ^ 7 * L ^ |C₀| ≤ L ^ (3 * |C₀| + 7 * |Cg| + 1) := by
    rw [hPL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    push_cast
    nlinarith [le_abs_self Cg, abs_nonneg Cg, abs_nonneg C₀]
  have hCpos : 0 < 3 * |C₀| + 7 * |Cg| + 1 := by positivity
  refine (row_O3_s_unq_1_aux2 henv').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.rpow_neg_one]
  calc |-B.gz s| * max (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p m) 0
      ≤ (3 * P ^ 5) * (|C₀| * L ^ |C₀| * E) := by
        rw [abs_neg]; exact mul_le_mul hgz hmax (le_max_right _ _) (by positivity)
    _ = (p.N * P⁻¹ ^ 2) * 1 * ((3 * |C₀|) * (P ^ 7 * L ^ |C₀|)) * E * p.N⁻¹ := by grind
    _ ≤ (B.nu κ p.N * B.sigma κ) * l * ((3 * |C₀| + 7 * |Cg| + 1) * L ^ (3 * |C₀| + 7 * |Cg| + 1)) *
        E * p.N⁻¹ := by
        have h3 : (3 * |C₀|) * (P ^ 7 * L ^ |C₀|) ≤
            (3 * |C₀| + 7 * |Cg| + 1) * L ^ (3 * |C₀| + 7 * |Cg| + 1) :=
          mul_le_mul (by linarith [abs_nonneg Cg]) hpow (by positivity) hCpos.le
        gcongr
    _ = B.nu κ p.N * l * ((3 * |C₀| + 7 * |Cg| + 1) * L ^ (3 * |C₀| + 7 * |Cg| + 1) * B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N⁻¹) := by linarith

/-- The deviation `P_M g_z - g_z` of the pumping Taylor polynomial from its node value is smooth
with `C^i` norm on the ball of radius `ℓ'` at most `KH P ^ (M + 2) ℓ' λ ^ i`. -/
private theorem row_O11_s_pot_6_auxH (g : RingGeom) (M m : ℕ) :
    ∃ KH : ℝ, 0 ≤ KH ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ, ∀ (ℓ' lam : ℝ), 0 < ℓ' → ℓ' ≤ 1 → 1 ≤ lam → 1 ≤ lam * ℓ' →
        ContDiff ℝ ∞ (fun x ↦ B.PMgz M s x - B.gz s) ∧
        ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i (fun x ↦ B.PMgz M s x - B.gz s) ≤
          ENNReal.ofReal (KH * K.P ^ (M + 2) * ℓ' * lam ^ i) := by
  obtain ⟨J₀, hJ₀, hjet⟩ := row_O4_s_asm_4_aux_p6Jet g M
  obtain ⟨KT, hKT, hT⟩ := taylorTrunc_sub_cnormOn_le M m
  refine ⟨KT * J₀, by positivity, fun p κ B R K Nprev Cg hH hM s hs ℓ' lam hℓ hℓ1 hlam hlamℓ ↦ ?_⟩
  obtain ⟨_, -, hfb⟩ := hjet p R K Nprev Cg hH hM s hs
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos K.P_one
  obtain ⟨hhs, hgr⟩ :=
    hT (B.gzField s) _ (Metric.mem_ball_self (lt_min one_pos (by linarith [g.r₀_pos])))
    _ (by positivity) hfb ℓ' lam hℓ hℓ1 hlam hlamℓ
  have hgz : B.gz s = B.gzField s 0 := by
    have hr : B.rad s 0 = B.rc s := by rw [row_O4_s_asm_4_aux_p6Rad]; simp
    simp only [NodeBackground.gzField, NodeBackground.gz, hr, Layer.Background.G, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    simp [e]
  have hPM : (fun x ↦ B.PMgz M s x - B.gz s) =
      fun x ↦ Analysis.taylorTrunc M (B.gzField s) x + -(B.gzField s 0) := by
    funext x; rw [hgz]; rfl
  rw [hPM]
  exact ⟨hhs, fun i hi ↦ (hgr i hi).trans (le_of_eq (by ring_nf))⟩

/-- Row O11 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the pumping Taylor source of piece `j` is
smooth and row O11 holds with exponent `-1 - 2β`. -/
theorem row_O11 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O11).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O11
          (-1 - 2 * p.β) := by
  obtain ⟨Nthr, hthr⟩ := row_O5_s_cyl_5_auxThr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨KH, hKH0, hHH⟩ := row_O11_s_pot_6_auxH g (Nat.ceil (1 / β ^ 2)) m
  refine ⟨2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / β ^ 2) : ℝ) + 5) * |Cg| + 1, ?_⟩
  intro p hβ hNthr κ B R K Nprev hH hA hjM hE s hs
  subst hβ
  obtain ⟨hP1, hN, hlog, -, hν0, hσ0, hνσ⟩ := row_O7_s_pot_6_auxG p R K Nprev Cg hH s hs
  have hG := hH.gauge
  set P := p.gauge Cg
  set L := Real.log p.N
  have hPL : P = L ^ Cg := rfl
  have hL0 : 0 < L := by linarith
  have hMeq : p.M = Nat.ceil (1 / p.β ^ 2) := rfl
  have hwin : p.M + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  have hrow : ∀ (l : ℕ) (q : Fin 2),
      (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O11).g l q s =
      fun x ↦ -(B.PMgz p.M s x - B.gz s) * (piece Pr p R Nprev j).th.g l q s x := by
    intro l q; funext x; rfl
  have hsm := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj s hs
  have hb0 := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1
  set ℓ' := p.gammaStar * p.ell with hℓ'def
  set lam := p.N ^ (2 * p.β) with hlamdef
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hH.wf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hγP : p.gammaStar ≤ P := hG.gammaStar
  have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hell0 : 0 < p.ell := by rw [hell]; exact Real.rpow_pos_of_pos hN _
  have hℓ0 : 0 < ℓ' := by positivity
  have hthr' := hthr p.N hNthr hG.N_ge p.β_pos
  have hℓ1 : ℓ' ≤ 1 := by nlinarith
  have hlam1 : 1 ≤ lam := Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge])
      (by linarith [p.β_pos])
  have hlaml : lam * p.ell = 1 := by
    rw [hlamdef, hell, Real.rpow_neg hN.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hN _).ne']
  have hlamℓ : 1 ≤ lam * ℓ' := by
    rw [hℓ'def, show lam * (p.gammaStar * p.ell) =
        p.gammaStar * (lam * p.ell) by ring, hlaml, mul_one]
    exact hγ1
  have hlampow : ∀ i : ℕ, Layer.lamPow p i = lam ^ i := by
    intro i; rw [hlamdef, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  obtain ⟨hhs, hhb⟩ := hHH p R K Nprev Cg hH (hMeq ▸ hwin) s hs ℓ' lam hℓ0 hℓ1 hlam1 hlamℓ
  rw [← hMeq] at hhs hhb
  constructor
  · intro l q
    rw [hrow]
    exact hhs.neg.mul (hsm l q).1.1
  intro l q
  rw [hrow]
  change Analysis.cnorm m (fun x ↦
      -(B.PMgz p.M s x - B.gz s) * (piece Pr p R Nprev j).th.g l q s x) ≤
    rowRhsOm p κ B R (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) j m
      s l (-1 - 2 * p.β)
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have h0 : (fun x ↦ -(B.PMgz p.M s x - B.gz s) * (piece Pr p R Nprev j).th.g 0 q s x) =
        fun _ ↦ 0 := by
      cas
    rw [h0, Analysis.cnorm_zero]; exact bot_le
  set gg := (piece Pr p R Nprev j).th.g l q s
  have hE0 : 0 ≤ envScale p R j s := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hN _).le)
        (Real.rpow_pos_of_pos hN _).le
  set Bg := |C₀| * L ^ |C₀| * envScale p R j s with hBgdef
  have hBg0 : 0 ≤ Bg := by positivity
  have hgb : ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i gg ≤
      ENNReal.ofReal (Bg * lam ^ i) := by
    intro i hi
    have henv := (hE j hj le_rfl i (by omega) s hs l q).1
    have henv' : Analysis.cnorm i gg ≤
        ENNReal.ofReal (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p i) := henv
    calc Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i gg ≤ Analysis.cnorm i gg := by
          rw [← Analysis.cnormOn_univ]; exact Analysis.cnormOn_mono_set (subset_univ _) _ _
      _ ≤ ENNReal.ofReal (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p i) := henv'
      _ ≤ ENNReal.ofReal (Bg * lam ^ i) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hlampow, hBgdef]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hE0
          calc C₀ * L ^ C₀ ≤ |C₀| * L ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg hL0.le _)
            _ ≤ |C₀| * L ^ |C₀| :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (abs_nonneg _)
  have hSo : IsOpen (Metric.ball (0 : R2) ℓ') := Metric.isOpen_ball
  have hA0 : 0 ≤ KH * K.P ^ (p.M + 2) * ℓ' := by have := K.P_one; positivity
  have hprod := Layer.cnormOn_mul_le_graded hSo (n := m) hhs.contDiffOn (hsm l q).1.1.contDiffOn hA0
      hBg0 hlam1 hhb hgb
  obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
  have hsuppg : tsupport gg ⊆ Metric.ball (0 : R2) ℓ' := (hrows j hj l q).1.trans hseed
  have hsupp : tsupport (fun x ↦ -(B.PMgz p.M s x - B.gz s) * gg x) ⊆ Metric.ball (0 : R2) ℓ' :=
    (closure_mono (Function.support_mul_subset_right _ _)).trans hsuppg
  have hrowsm : ContDiff ℝ m (fun x ↦ -(B.PMgz p.M s x - B.gz s) * gg x) :=
    (hhs.neg.mul (hsm l q).1.1).of_le (by exact_mod_cast le_top)
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsupp]
  have hneg : (fun x ↦ -(B.PMgz p.M s x - B.gz s) * gg x) =
      fun x ↦ (-1) * ((B.PMgz p.M s x - B.gz s) * gg x) := by funext x; ring
  rw [hneg]
  have hA' : 0 ≤ 2 ^ m * (KH * K.P ^ (p.M + 2) * ℓ') * Bg * lam ^ m := by positivity
  refine (BoussinesqBlowup.Evolution.cnormOn_const_mul_le (-1) hprod).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_neg, abs_one, one_mul]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hKP : K.P ^ (p.M + 2) ≤ P ^ (p.M + 2) := pow_le_pow_left₀ (by linarith [K.P_one]) hG.P _
  have hℓP : ℓ' ≤ P * p.N ^ (-(2 * p.β)) := by
    rw [hℓ'def, hell]; exact mul_le_mul_of_nonneg_right hγP (Real.rpow_pos_of_pos hN _).le
  have hpow : P ^ (p.M + 5) * L ^ |C₀| ≤
      L ^ (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) := by
    rw [hPL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have : ((p.M : ℕ) : ℝ) = (Nat.ceil (1 / p.β ^ 2) : ℝ) := by rw [hMeq]
    push_cast
    rw [this]
    have hc0 : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) := Nat.cast_nonneg _
    have h2m : (0 : ℝ) ≤ 2 ^ m * KH * |C₀| := by positivity
    nlinarith [le_abs_self Cg, abs_nonneg Cg, abs_nonneg C₀, hc0, h2m]
  have hCpos : 0 < (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) := by
    positivity
  have hlamm : lam ^ m = Layer.lamPow p m := (hlampow m).symm
  have hexp : p.N ^ (-1 - 2 * p.β) = p.N⁻¹ * p.N ^ (-(2 * p.β)) := by
    rw [show (-1 - 2 * p.β) = (-1) + (-(2 * p.β)) by ring, Real.rpow_add hN, Real.rpow_neg_one]
  calc 2 ^ m * (KH * K.P ^ (p.M + 2) * ℓ') * Bg * lam ^ m
      ≤ 2 ^ m * (KH * P ^ (p.M + 2) * (P * p.N ^ (-(2 * p.β)))) * Bg * lam ^ m := by
        gcongr
    _ = (p.N * P⁻¹ ^ 2) * 1 * ((2 ^ m * KH * |C₀|) * (P ^ (p.M + 5) * L ^ |C₀|)) *
          (envScale p R j s * Layer.lamPow p m) * (p.N⁻¹ * p.N ^ (-(2 * p.β))) := by
        rw [hlamm, hBgdef]; field_simp; ring
    _ ≤ (B.nu κ p.N * B.sigma κ) * l *
        ((2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
          (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1)) *
          (envScale p R j s * Layer.lamPow p m) * (p.N⁻¹ * p.N ^ (-(2 * p.β))) := by
        have h3 : (2 ^ m * KH * |C₀|) * (P ^ (p.M + 5) * L ^ |C₀|) ≤
            (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
            (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) :=
          mul_le_mul
            (by linarith [abs_nonneg C₀,
                 mul_nonneg (by positivity : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) + 5)
                 (abs_nonneg Cg)]) hpow
            (by positivity) hCpos.le
        have hE' : 0 ≤ envScale p R j s * Layer.lamPow p m :=
          mul_nonneg hE0 (Real.rpow_pos_of_pos hN _).le
        gcongr
    _ = B.nu κ p.N * l *
        ((2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * L ^
          (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) * B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-1 - 2 * p.β)) := by grind

end Layer
end Ring
end EulerBlowup
