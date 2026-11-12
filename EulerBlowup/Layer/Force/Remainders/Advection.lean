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
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Force.Quadratic
import EulerBlowup.Layer.Force.Targets
import CAS.CEGA

/-!
# Advection of the Taylor remainders

The model velocity of piece `j` advects the vorticity Taylor remainder `Ω - P_M Ω` into a smooth
compactly supported function (`lemma48_e_ring_s_cyl_4_aux_core`), and its radial part times
`Ω / r - P_M (Ω / r)` is supported in a ball (`lemma48_e_ring_s_cyl_4_aux_coreOmR`). Both use
globally smooth stand-ins for the background swirl, vorticity and velocity near the node
(`lemma48_e_ring_s_cyl_4_aux_wf_tilde`). From these, `lemma48_e_ring_s_cyl_4_aux_main` bounds the
torque and stretching remainders of piece `j` by `N ^ (-2)` in velocity-form norm, given bounds on
its model velocity (`lemma48_e_ring_s_cyl_4_aux_vMg`, `lemma48_e_ring_s_cyl_4_aux_vMgR`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {g : RingGeom}

/-- A smooth compactly supported cutoff equal to 1 on a ball of radius larger than 2 and supported
in the half-plane `x 1 > -3 r₀ / 4`. -/
private theorem lemma48_e_ring_s_cyl_4_aux_wf_bump2 (g : RingGeom)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ y ∈ Metric.closedBall (0 : R2) 2, χ y = 1) ∧
      (∃ ρ : ℝ, 2 < ρ ∧ ∀ z ∈ Metric.ball (0 : R2) ρ, χ z = 1) ∧
      tsupport χ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  have h2 : (2 : ℝ) < 3 * g.r₀ / 4 := by
    have hm : (EuclideanSpace.single (1 : Fin 2) (-2 : ℝ) : R2) ∈ Metric.closedBall (0 : R2) 2 := by
      norm_num
    have := hgeo hm
    simp only [Ring3D.halfPlane, Set.mem_ofPred_eq, PiLp.single_apply, ite_true] at this
    linarith
  let χ : ContDiffBump (0 : R2) := ⟨2 + (3 * g.r₀ / 4 - 2) / 3, 2 + 2 * (3 * g.r₀ / 4 - 2) / 3,
      by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun y hy ↦ χ.one_of_mem_closedBall ?_,
    ⟨2 + (3 * g.r₀ / 4 - 2) / 3, by linarith, fun z hz ↦
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)⟩, ?_⟩
  · exact Metric.closedBall_subset_closedBall
        (by change (2 : ℝ) ≤ 2 + (3 * g.r₀ / 4 - 2) / 3; linarith) hy
  · rw [χ.tsupport_eq]
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy2 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa [Real.norm_eq_abs] using this
    change -(3 * g.r₀ / 4) < y 1
    have := (abs_le.mp hy2).1
    have hy3 : ‖y‖ ≤ 2 + 2 * (3 * g.r₀ / 4 - 2) / 3 := hy
    linarith

/-- Each component of a time slice of the background velocity is smooth on the half-plane `r > 0` of
offsets. -/
private theorem lemma48_e_ring_s_cyl_4_aux_wf_sliceU {g : RingGeom} {B : NodeBackground g}
    (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (m : Fin 2) :
      ContDiffOn ℝ ∞ (fun x ↦ B.U t x m) (halfPlaneN g (B.xc t)) := by
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    exact hB.smoothU
  have h1 : ContDiffOn ℝ ∞ (B.U t) (halfPlaneN g (B.xc t)) :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨ht, hy⟩
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn h1).congr
      fun z _ ↦ rfl

/-- A time slice of the background swirl is smooth on the half-plane `r > 0` of offsets. -/
private theorem lemma48_e_ring_s_cyl_4_aux_wf_sliceTh {g : RingGeom} {B : NodeBackground g}
    (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) : ContDiffOn ℝ ∞ (B.Th t) (halfPlaneN g (B.xc t)) := by
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    exact hB.smoothTh
  exact hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨ht, hy⟩

/-- Globally smooth stand-ins for the background swirl, vorticity and velocity at time `t`, equal to
them near the disc of radius 2, with the stand-in vorticity the curl of the stand-in velocity. -/
theorem lemma48_e_ring_s_cyl_4_aux_wf_tilde {g : RingGeom}
    {B : NodeBackground g} (hB : B.WellFormed)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) :
    ∃ Tht Omt : R2 → ℝ, ∃ Ut : Fin 2 → R2 → ℝ,
      ContDiff ℝ ∞ Tht ∧ ContDiff ℝ ∞ Omt ∧ (∀ i, ContDiff ℝ ∞ (Ut i)) ∧
      (Omt = fun x ↦ pd 0 (Ut 1) x + (-1 : ℝ) * pd 1 (Ut 0) x) ∧
      (∀ y ∈ Metric.closedBall (0 : R2) 2, Tht =ᶠ[𝓝 y] B.Th t) ∧
      (∀ y ∈ Metric.closedBall (0 : R2) 2, Omt =ᶠ[𝓝 y] B.Om t) ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : R2) 2, Ut i =ᶠ[𝓝 y] fun x ↦ B.U t x i) := by
  obtain ⟨χ, hχs, -, -, ⟨ρ, hρ2, hχ1⟩, hχH⟩ := lemma48_e_ring_s_cyl_4_aux_wf_bump2 g hgeo
  have hO : ∀ y ∈ Metric.closedBall (0 : R2) 2, Metric.ball (0 : R2) ρ ∈ 𝓝 y := fun y hy ↦
    Metric.isOpen_ball.mem_nhds
      (by rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; linarith)
  have hρH : Metric.ball (0 : R2) ρ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun z hz ↦
    hχH (subset_tsupport _ (by simp [hχ1 z hz]))
  have hxc : g.NodeOK (B.xc t) := hB.node_ok t ht
  have hHN : Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g (B.xc t) :=
    halfPlane_subset_halfPlaneN hxc
  have hVo := velCnormRing_add_s_pot_9_aux_open g (B.xc t)
  have hχV : tsupport χ ⊆ halfPlaneN g (B.xc t) := hχH.trans hHN
  have hUt : ∀ i, ContDiff ℝ ∞ (fun x ↦ χ x * B.U t x i) := fun i ↦
    by simpa only [mul_comm] using contDiff_mul_of_contDiffOn_tsupport_subset hVo
        (lemma48_e_ring_s_cyl_4_aux_wf_sliceU hB t ht i) hχs hχV
  have hTht : ContDiff ℝ ∞ (fun x ↦ χ x * B.Th t x) :=
    by simpa only [mul_comm] using contDiff_mul_of_contDiffOn_tsupport_subset hVo
        (lemma48_e_ring_s_cyl_4_aux_wf_sliceTh hB t ht) hχs hχV
  set Ut : Fin 2 → R2 → ℝ := fun i x ↦ χ x * B.U t x i with hUtdef
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 (Ut 1)) := contDiff_top_iteratedPartialDeriv (hUt 1) [0]
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 (Ut 0)) := contDiff_top_iteratedPartialDeriv (hUt 0) [1]
  refine ⟨fun x ↦ χ x * B.Th t x, fun x ↦ pd 0 (Ut 1) x + (-1 : ℝ) * pd 1 (Ut 0) x, Ut, hTht,
    ((hp0.add (contDiff_const.mul hp1)).of_le (by exact_mod_cast le_top)), hUt, rfl, ?_, ?_, ?_⟩
  · intro y hy
    filter_upwards [hO y hy] with z hz
    simp [hχ1 z hz]
  · intro y hy
    have hU1 : ∀ i, ∀ z ∈ Metric.ball (0 : R2) ρ, Ut i =ᶠ[𝓝 z] fun x ↦ B.U t x i := fun i z hz ↦ by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; simp [hUtdef, hχ1 w hw]
    have hev0 : (fun x ↦ pd 0 (Ut 1) x) =ᶠ[𝓝 y] fun x ↦ pd 0 (fun z ↦ B.U t z 1) x := by
      filter_upwards [hO y hy] with z hz
      unfold pd; rw [(hU1 1 z hz).fderiv_eq]
    have hev1 : (fun x ↦ pd 1 (Ut 0) x) =ᶠ[𝓝 y] fun x ↦ pd 1 (fun z ↦ B.U t z 0) x := by
      filter_upwards [hO y hy] with z hz
      unfold pd; rw [(hU1 0 z hz).fderiv_eq]
    have hevOm : B.Om t =ᶠ[𝓝 y] fun x ↦
        pd 0 (fun z ↦ B.U t z 1) x + (-1 : ℝ) * pd 1 (fun z ↦ B.U t z 0) x := by
      filter_upwards [hO y hy] with z hz
      rw [NodeBackground.WellFormed.Om_eq hB t ht z (hHN (hρH hz))]; simp [curl2]; ring
    filter_upwards [hev0, hev1, hevOm] with z h0 h1 hOm
    rw [hOm, h0, h1]
  · intro i y hy
    filter_upwards [hO y hy] with z hz; simp [hUtdef, hχ1 z hz]

/-- The curl of velocity components with `C^k` norms at most `P ^ (k + 1)` on the ball of radius 2
has `C^k` norm at most `2 P ^ (Mβ + 3)` there for `k ≤ Mβ + 1`. -/
private theorem lemma48_e_ring_s_cyl_4_aux_wf_OmBall {P : ℝ} (hP1 : 1 ≤ P)
    (M m0 Mβ : ℕ) (hMβ : Mβ + 2 ≤ m0 + 2 + (M + 1) * (2 * M + 2)) (Ut : Fin 2 → R2 → ℝ)
    (hUs : ∀ i, ContDiff ℝ ∞ (Ut i))
    (hU : ∀ (i : Fin 2), ∀ k ≤ m0 + 2 + (M + 1) * (2 * M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (Ut i) ≤ ENNReal.ofReal (P ^ (k + 1))) :
    ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
      pd 0 (Ut 1) x + (-1 : ℝ) * pd 1 (Ut 0) x) ≤
      ENNReal.ofReal (2 * P ^ (Mβ + 3)) := by
  intro k hk
  refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 (Ut 1)) := contDiff_top_iteratedPartialDeriv (hUs 1) [0]
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 (Ut 0)) := contDiff_top_iteratedPartialDeriv (hUs 0) [1]
  rw [Analysis.iterPartial_add (hp0.of_le (by exact_mod_cast le_top))
    ((contDiff_const.mul hp1).of_le (by exact_mod_cast le_top)) w le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  have hb : ∀ (k' j : Fin 2), |iteratedPartialDeriv w (pd j (Ut k')) x| ≤ P ^ (Mβ + 3) := by
    intro k' j
    rw [Layer.iteratedPartialDeriv_pd j _ w]
    have h1 := hU k' (w.length + 1) (by omega)
    have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) h1
        (w ++ [j]) (by simp) x hx
    exact h2.trans (pow_le_pow_right₀ hP1 (by omega))
  calc |iteratedPartialDeriv w (pd 0 (Ut 1)) x + -1 * iteratedPartialDeriv w (pd 1 (Ut 0)) x|
      ≤ |iteratedPartialDeriv w (pd 0 (Ut 1)) x| + |(-1 : ℝ) * iteratedPartialDeriv w (pd 1 (Ut 0))
        x| := abs_add_le _ _
    _ ≤ P ^ (Mβ + 3) + P ^ (Mβ + 3) := by grind
    _ = 2 * P ^ (Mβ + 3) := by ring

/-- Advection of the vorticity Taylor remainder `Ω - P_M Ω` by the model velocity of piece `j` is
smooth, supported in the ball of radius `γ* ℓ`, with `C^{m0}` norm at most `A (log N) ^ e N ^ (-3)`.
-/
private theorem lemma48_e_ring_s_cyl_4_aux_core (g : RingGeom) (Pr : Layer.Profiles) (β Cg Cu : ℝ)
    (hCu1 : 1 ≤ Cu)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
          tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + p.m0))) →
        Analysis.cnorm p.m0 (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Th t y - B.PMTh p.M t y)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-3 : ℝ)) ∧
        ContDiff ℝ ∞ (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y)) ∧
        tsupport (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Om t y - B.PMOm p.M t y)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-3 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball Mβ
  have hCu0 : 0 ≤ Cu := zero_le_one.trans hCu1
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := Layer.beta_add_two_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ := by
    have : (k : ℝ) ≤ (Mβ : ℝ) := by nlinarith
    exact_mod_cast this
  set A : ℝ := 4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ with hAdef
  refine ⟨N₃, A, max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS j hj hjM t ht hvM
  have hN₃' : N₃ ≤ p.N := hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hS.phase t ht
  have hwf := hS.wf
  have hG := hS.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1 : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by
          have : p.gauge Cg = Real.log p.N ^ Cg := rfl
          rw [← this]; linarith
      _ ≤ _ := h1
  have hL1 : 1 ≤ (2 * ℓ')⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : (2 * ℓ')⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  obtain ⟨Tht, Omt, Ut, hThts, hOmts, hUts, hOmtdef, hThteq, hOmteq, hUteq⟩ :=
    lemma48_e_ring_s_cyl_4_aux_wf_tilde hwf hgeo t ht
  have hb2 : Metric.ball (0 : R2) 2 ⊆ Metric.closedBall (0 : R2) 2 := Metric.ball_subset_closedBall
  set Rθ : R2 → ℝ := fun x ↦ Tht x - Analysis.taylorTrunc Mβ Tht x with hRθ
  set Rω : R2 → ℝ := fun x ↦ Omt x - Analysis.taylorTrunc Mβ Omt x with hRω
  set KT : ℝ := CT * (2 * K.P ^ (Mβ + 3)) * (2 * ℓ') ^ Mβ with hKT
  have hKT0 : 0 ≤ KT := by positivity
  have hAP0 : 0 ≤ 2 * K.P ^ (Mβ + 3) := by positivity
  have hMβle : Mβ + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hM]; nlinarith
  have hThb : ∀ k' ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k' Tht ≤
      ENNReal.ofReal (2 * K.P ^ (Mβ + 3)) := by
    intro k' hk'
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball (fun y hy ↦
        (hThteq y (hb2 hy)).eq_of_nhds) k']
    refine (hS.taylorTh t ht k' (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc K.P ^ (k' + 1) ≤ K.P ^ (Mβ + 3) := pow_le_pow_right₀ hP1 (by omega)
      _ ≤ 2 * K.P ^ (Mβ + 3) := by linarith [pow_nonneg (zero_le_one.trans hP1) (Mβ + 3)]
  have hUtb : ∀ (i : Fin 2), ∀ k' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k' (Ut i) ≤ ENNReal.ofReal (K.P ^ (k' + 1)) := by
    intro i k' hk'
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball (fun y hy ↦
        (hUteq i y (hb2 hy)).eq_of_nhds) k']
    exact hS.taylorU t ht i k' hk'
  have hOmb := lemma48_e_ring_s_cyl_4_aux_wf_OmBall hP1 p.M p.m0 Mβ hMβle Ut hUts hUtb
  rw [← hOmtdef] at hOmb
  have hremθ : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i Rθ) ∧
      ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (pd i Rθ) y| ≤ KT * ((2 * ℓ')⁻¹) ^ v.length := fun i ↦
    Layer.abs_deriv_pd_taylor_remainder_le Mβ CT hCT0 hCT Tht _ hAP0 hThts hThb i ℓ' hℓpos h2ℓ k hkM
  have hremω : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i Rω) ∧
      ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (pd i Rω) y| ≤ KT * ((2 * ℓ')⁻¹) ^ v.length := fun i ↦
    Layer.abs_deriv_pd_taylor_remainder_le Mβ CT hCT0 hCT Omt _ hAP0 hOmts hOmb i ℓ' hℓpos h2ℓ k hkM
  set Gz : ℝ := Cu * Real.log p.N ^ Cu * p.N ^ (β + k) with hGz
  have hGz0 : 0 ≤ Gz := by positivity
  set uM : Fin 2 → R2 → ℝ :=
    fun i x ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev j j) t x i with huMdef
  have huMf : ∀ i : Fin 2, ContDiff ℝ ∞ (uM i) ∧ tsupport (uM i) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (uM i) ≤ ENNReal.ofReal Gz := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hvM i
    rw [hm0, hp] at h3
    exact ⟨h1, h2, h3⟩
  set X : ℝ := 2 ^ k * KT * (((k : ℝ) + 1) * (Gz * p.N ^ k)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hprodθ : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uM i x * pd i Rθ x) ∧
      tsupport (fun x ↦ uM i x * pd i Rθ x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ uM i x * pd i Rθ x) ≤ ENNReal.ofReal X := fun i ↦
    Layer.cnorm_envelope_mul_le k (uM i) (pd i Rθ) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N (huMf i).1 (huMf i).2.1
      (hremθ i).1 hKT0 hL1 hLN hGz0 (hremθ i).2 (huMf i).2.2
  have hprodω : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uM i x * pd i Rω x) ∧
      tsupport (fun x ↦ uM i x * pd i Rω x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ uM i x * pd i Rω x) ≤ ENNReal.ofReal X := fun i ↦
    Layer.cnorm_envelope_mul_le k (uM i) (pd i Rω) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N (huMf i).1 (huMf i).2.1
      (hremω i).1 hKT0 hL1 hLN hGz0 (hremω i).2 (huMf i).2.2
  have hPMTh : B.PMTh p.M t = Analysis.taylorTrunc Mβ (B.Th t) :=
    (congrArg (fun n ↦ B.PMTh n t) hM).trans rfl
  have hPMOm : B.PMOm p.M t = Analysis.taylorTrunc Mβ (B.Om t) :=
    (congrArg (fun n ↦ B.PMOm n t) hM).trans rfl
  have h0cb : (0 : R2) ∈ Metric.closedBall (0 : R2) 2 := by simp
  have hTθ : Analysis.taylorTrunc Mβ Tht = Analysis.taylorTrunc Mβ (B.Th t) :=
    taylorTrunc_congr_of_eventuallyEq Mβ (hThteq 0 h0cb)
  have hTω : Analysis.taylorTrunc Mβ Omt = Analysis.taylorTrunc Mβ (B.Om t) :=
    taylorTrunc_congr_of_eventuallyEq Mβ (hOmteq 0 h0cb)
  have hballℓ : Metric.ball (0 : R2) ℓ' ⊆ Metric.closedBall (0 : R2) 2 := fun y hy ↦ by
    rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]; linarith
  have hpdθ : ∀ i : Fin 2, ∀ x ∈ Metric.closedBall (0 : R2) 2,
      pd i (fun y ↦ B.Th t y - B.PMTh p.M t y) x = pd i Rθ x := by
    intro i x hx
    have hev : (fun y ↦ B.Th t y - B.PMTh p.M t y) =ᶠ[𝓝 x] Rθ := by
      filter_upwards [hThteq x hx] with y hy
      simp only [hRθ, hPMTh, hTθ, hy]
    unfold pd; rw [hev.fderiv_eq]
  have hpdω : ∀ i : Fin 2, ∀ x ∈ Metric.closedBall (0 : R2) 2,
      pd i (fun y ↦ B.Om t y - B.PMOm p.M t y) x = pd i Rω x := by
    intro i x hx
    have hev : (fun y ↦ B.Om t y - B.PMOm p.M t y) =ᶠ[𝓝 x] Rω := by
      filter_upwards [hOmteq x hx] with y hy
      simp only [hRω, hPMOm, hTω, hy]
    unfold pd; rw [hev.fderiv_eq]
  have huM0 : ∀ i : Fin 2, ∀ x, x ∉ Metric.ball (0 : R2) ℓ' → uM i x = 0 := fun i x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx ((huMf i).2.1 h)
  have hfunθ : advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
      B.Th t y - B.PMTh p.M t y) =
      fun x ↦ uM 0 x * pd 0 Rθ x + uM 1 x * pd 1 Rθ x := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : R2) ℓ'
    · simp only [advect, huMdef, hpdθ 0 x (hballℓ hx), hpdθ 1 x (hballℓ hx)]
    · have h0 := huM0 0 x hx; have h1 := huM0 1 x hx
      simp only [huMdef] at h0 h1
      simp only [advect, huMdef, h0, h1, zero_mul, add_zero]
  have hfunω : advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
      B.Om t y - B.PMOm p.M t y) =
      fun x ↦ uM 0 x * pd 0 Rω x + uM 1 x * pd 1 Rω x := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : R2) ℓ'
    · simp only [advect, huMdef, hpdω 0 x (hballℓ hx), hpdω 1 x (hballℓ hx)]
    · have h0 := huM0 0 x hx; have h1 := huM0 1 x hx
      simp only [huMdef] at h0 h1
      simp only [advect, huMdef, h0, h1, zero_mul, add_zero]
  have h2X : 2 * X ≤ A * Real.log p.N ^ (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) *
      p.N ^ (-3 : ℝ) := by
    have harith := Layer.remainder_advection_arith k Mβ p.N (Real.log p.N) β (p.gauge Cg) Cg CT
        K.P p.gammaStar Cu
      hN1 hlog1 hΓG hCT0 hP1 hPG hγs hγG hCu0 hexpo
    calc 2 * X = 2 * (2 ^ k *
        (CT * (2 * K.P ^ (Mβ + 3)) * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ Mβ) *
          (((k : ℝ) + 1) * (Cu * Real.log p.N ^ Cu * p.N ^ (β + k) * p.N ^ k))) := by grind
      _ ≤ _ := harith
      _ = _ := by rw [hAdef]
  have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (k : ℕ∞) f := fun hf ↦
    hf.of_le (by exact_mod_cast le_top)
  rw [hm0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunθ]
    refine (Analysis.cnorm_add_le (hcast (hprodθ 0).1) (hcast (hprodθ 1).1)).trans ?_
    refine (add_le_add (hprodθ 0).2.2 (hprodθ 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X
  · rw [hfunω]; exact (hprodω 0).1.add (hprodω 1).1
  · rw [hfunω]
    exact (tsupport_add (fun x ↦ uM 0 x * pd 0 Rω x) (fun x ↦ uM 1 x * pd 1 Rω x)).trans
      (Set.union_subset (hprodω 0).2.1 (hprodω 1).2.1)
  · rw [hfunω]
    refine (Analysis.cnorm_add_le (hcast (hprodω 0).1) (hcast (hprodω 1).1)).trans ?_
    refine (add_le_add (hprodω 0).2.2 (hprodω 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X

/-- The radial model velocity of piece `j` times the remainder `Ω / r - P_M (Ω / r)` is supported in
the ball of radius `γ* ℓ` with `C^{m0}` norm at most `A (log N) ^ e N ^ (-3)`. -/
private theorem lemma48_e_ring_s_cyl_4_aux_coreOmR (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg Cu : ℝ)
    (hCu1 : 1 ≤ Cu)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4))
    (CW : ℝ) (hCW0 : 0 ≤ CW)
    (hW : ∀ (xc : R2), g.NodeOK xc → ∀ ℓ' : ℝ, 0 < ℓ' → 2 * ℓ' ≤ 1 → 4 * ℓ' ≤ g.R₀ →
      ∃ W : R2 → ℝ, ContDiff ℝ ∞ W ∧
      (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), W y = g.radN xc y ^ (-1 : ℤ)) ∧
        Analysis.taylorTrunc (Nat.ceil (1 / β ^ 2)) W =
          Analysis.taylorTrunc (Nat.ceil (1 / β ^ 2)) (fun y ↦
          g.radN xc y ^ (-1 : ℤ)) ∧
        (∀ k ≤ Nat.ceil (1 / β ^ 2) + 1,
          Analysis.cnormOn (Metric.ball (0 : R2) 2) k W ≤ ENNReal.ofReal CW)) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1) ∧
          tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + p.m0))) →
        ContDiff ℝ ∞ (fun x ↦ (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ∧
        tsupport (fun x ↦ (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ⊆ Metric.ball (0 :
              R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (fun x ↦ (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-3 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball Mβ
  have hCu0 : 0 ≤ Cu := zero_le_one.trans hCu1
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := Layer.beta_add_two_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ := by
    have : (k : ℝ) ≤ (Mβ : ℝ) := by nlinarith
    exact_mod_cast this
  set A : ℝ := 4 * 2 ^ k * CT * (((k : ℝ) + 1) * Cu) * 2 ^ Mβ with hAdef
  refine ⟨N₃, 2 ^ Mβ * CW * A, max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS j hj hjM t ht hvM
  have hN₃' : N₃ ≤ p.N := hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hS.phase t ht
  have hwf := hS.wf
  have hG := hS.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1 : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by
          have : p.gauge Cg = Real.log p.N ^ Cg := rfl
          rw [← this]; linarith
      _ ≤ _ := h1
  have hL1 : 1 ≤ (2 * ℓ')⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : (2 * ℓ')⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  have hℓR : 2 * ℓ' ≤ g.R₀ := by
    have h1 := hPH.ℓ'_le
    unfold ell0Ring at h1
    have : ℓ' ≤ g.R₀ / 2 := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  obtain ⟨W, hWs, hWeq, -, hWcn⟩ :=
    hW (B.xc t) (hwf.node_ok t ht) (ℓ' / 2) (by positivity) (by linarith) (by linarith)
  have hWeq' : ∀ y ∈ Metric.ball (0 : R2) ℓ', W y = (B.rad t y)⁻¹ := by
    intro y hy
    have := hWeq y (by simpa [show 2 * (ℓ' / 2) = ℓ' by ring] using hy)
    rw [this, zpow_neg_one]; rfl
  obtain ⟨Tht, Omt, Ut, _, hOmts, hUts, hOmtdef, _, hOmteq, hUteq⟩ :=
    lemma48_e_ring_s_cyl_4_aux_wf_tilde hwf hgeo t ht
  have hb2 : Metric.ball (0 : R2) 2 ⊆ Metric.closedBall (0 : R2) 2 := Metric.ball_subset_closedBall
  have hballℓ : Metric.ball (0 : R2) ℓ' ⊆ Metric.closedBall (0 : R2) 2 := fun y hy ↦ by
    rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]; linarith
  have hOm : ContDiff ℝ (⊤ : ℕ∞) Omt := hOmts
  have hMβle : Mβ + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hM]; nlinarith
  have hUtb : ∀ (i : Fin 2), ∀ k' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k' (Ut i) ≤ ENNReal.ofReal (K.P ^ (k' + 1)) := by
    intro i k' hk'
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball (fun y hy ↦
        (hUteq i y (hb2 hy)).eq_of_nhds) k']
    exact hS.taylorU t ht i k' hk'
  have hOmb := lemma48_e_ring_s_cyl_4_aux_wf_OmBall hP1 p.M p.m0 Mβ hMβle Ut hUts hUtb
  rw [← hOmtdef] at hOmb
  set Q : R2 → ℝ := fun x ↦ Omt x * W x with hQdef
  have hQs : ContDiff ℝ ∞ Q := hOm.mul hWs
  set A2 : ℝ := 2 ^ (Mβ + 1) * (2 * K.P ^ (Mβ + 3)) * CW with hA2
  have hA20 : 0 ≤ A2 := by positivity
  have hQb : ∀ k' ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k' Q ≤ ENNReal.ofReal A2 := by
    intro k' hk'
    have h := BoussinesqBlowup.Evolution.cnormOn_mul_le Metric.isOpen_ball (n := k')
        hOm.contDiffOn hWs.contDiffOn
      (by positivity) hCW0 (hOmb k' hk') (hWcn k' (by rw [← hM]; omega))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hA2]
    have : (2 : ℝ) ^ k' ≤ 2 ^ (Mβ + 1) := pow_le_pow_right₀ (by norm_num) hk'
    have hP0 : 0 ≤ 2 * K.P ^ (Mβ + 3) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hP0) hCW0
  have hPM : B.PMOmOverR p.M t = Analysis.taylorTrunc Mβ Q := by
    have e1 : B.PMOmOverR p.M t = Analysis.taylorTrunc Mβ (fun x ↦ B.Om t x / B.rad t x) := by
      rw [hM]; rfl
    rw [e1]
    apply taylorTrunc_congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hℓpos),
        hOmteq 0 (by simp)] with y hy hOy
    rw [hQdef]; simp only [hWeq' y hy, div_eq_mul_inv, hOy]
  set T : R2 → ℝ := fun x ↦ Q x - Analysis.taylorTrunc Mβ Q x with hTdef
  have hTs : ContDiff ℝ (⊤ : ℕ∞) T := hQs.sub (Layer.brace_split_aux_taylor Mβ _)
  set KT : ℝ := CT * (2 * K.P ^ (Mβ + 3)) * (2 * ℓ') ^ Mβ with hKT
  have hTb : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v T y| ≤ (2 ^ (Mβ + 1) * CW * KT) * ((2 * ℓ')⁻¹) ^ v.length := by
    intro v hv y hy
    have hy1 : ‖y‖ < 2 * ℓ' := by rwa [Metric.mem_ball, dist_zero_right] at hy
    have h := hCT Q A2 hA20 hQs hQb v (by omega) y (by linarith)
    refine h.trans ?_
    have hvM : v.length ≤ Mβ + 1 := by omega
    have h2ℓ0 : 0 < 2 * ℓ' := by positivity
    have hp1 : ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1 - v.length) :=
      pow_le_pow_left₀ (norm_nonneg _) hy1.le _
    have hp2 : (2 * ℓ') ^ (Mβ + 1 - v.length) = (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
      rw [inv_pow, pow_sub₀ _ h2ℓ0.ne' hvM]
    have hp3 : (2 * ℓ') ^ (Mβ + 1) ≤ (2 * ℓ') ^ Mβ :=
      pow_le_pow_of_le_one h2ℓ0.le h2ℓ (Nat.le_succ _)
    calc CT * A2 * ‖y‖ ^ (Mβ + 1 - v.length) ≤
          CT * A2 * ((2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length) := by
          rw [← hp2]; exact mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ ≤ CT * A2 * ((2 * ℓ') ^ Mβ * ((2 * ℓ')⁻¹) ^ v.length) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp3 (by positivity)) (by positivity)
      _ = (2 ^ (Mβ + 1) * CW * KT) * ((2 * ℓ')⁻¹) ^ v.length := by rw [hA2, hKT]; ring
  set Gz : ℝ := Cu * Real.log p.N ^ Cu * p.N ^ (β + k) with hGz
  have hGz0 : 0 ≤ Gz := by positivity
  set uM1 : R2 → ℝ := fun x ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev j j) t x 1 with huM1
  obtain ⟨hu1, hu2, hu3⟩ := hvM
  rw [hm0, hp] at hu3
  set X : ℝ := 2 ^ k * (2 ^ (Mβ + 1) * CW * KT) * (((k : ℝ) + 1) * (Gz * p.N ^ k))
  have hprod := Layer.cnorm_envelope_mul_le k uM1 T ℓ' (2 ^ (Mβ + 1) * CW * KT)
      ((2 * ℓ')⁻¹) Gz p.N hu1 hu2
    hTs (by positivity) hL1 hLN hGz0 hTb hu3
  have hfun : (fun x ↦ (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
      (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) = fun x ↦ uM1 x * T x := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : R2) ℓ'
    · simp only [huM1, hTdef, hQdef, hPM, hWeq' x hx, div_eq_mul_inv,
          (hOmteq x (hballℓ hx)).eq_of_nhds]
    · have hx0 : uM1 x = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦ hx (hu2 hh)
      have : (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 = 0 := hx0
      rw [this, hx0]; ring
  rw [hfun, hm0]
  refine ⟨hprod.1, hprod.2.1, hprod.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have harith := Layer.remainder_advection_arith k Mβ p.N (Real.log p.N) β (p.gauge Cg) Cg CT
      K.P p.gammaStar Cu
    hN1 hlog1 hΓG hCT0 hP1 hPG hγs hγG hCu0 hexpo
  have hcoreX : 2 * (2 ^ k * KT * (((k : ℝ) + 1) * (Gz * p.N ^ k))) ≤
      A * Real.log p.N ^ (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) * p.N ^ (-3 : ℝ) := by grind
  calc 2 ^ k * (2 ^ (Mβ + 1) * CW * KT) * (((k : ℝ) + 1) * (Gz * p.N ^ k))
      = 2 ^ Mβ * CW * (2 * (2 ^ k * KT * (((k : ℝ) + 1) * (Gz * p.N ^ k)))) := by
        rw [pow_succ]; ring
    _ ≤ 2 ^ Mβ * CW * (A * Real.log p.N ^
        (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) * p.N ^ (-3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoreX (by positivity)
    _ = 2 ^ Mβ * CW * A * Real.log p.N ^ (max Cg 0 * ((2 * Mβ + 3 : ℕ) : ℝ) + Cu) * p.N ^
        (-3 : ℝ) := by ring

/-- The torque and stretching remainders of piece `j` have velocity-form norms at most `N ^ (-2)`,
given bounds on the realized pieces, the envelope bounds and the band structure of the pieces. -/
theorem lemma48_e_ring_s_cyl_4_aux_main (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4))
    (hVM : ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + p.m0)))
    (CW : ℝ) (hCW0 : 0 ≤ CW)
    (hW : ∀ (xc : R2), g.NodeOK xc → ∀ ℓ' : ℝ, 0 < ℓ' → 2 * ℓ' ≤ 1 → 4 * ℓ' ≤ g.R₀ →
      ∃ W : R2 → ℝ, ContDiff ℝ ∞ W ∧
      (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), W y = g.radN xc y ^ (-1 : ℤ)) ∧
        Analysis.taylorTrunc (Nat.ceil (1 / β ^ 2)) W =
          Analysis.taylorTrunc (Nat.ceil (1 / β ^ 2)) (fun y ↦
          g.radN xc y ^ (-1 : ℤ)) ∧
        (∀ k ≤ Nat.ceil (1 / β ^ 2) + 1,
          Analysis.cnormOn (Metric.ball (0 : R2) 2) k W ≤ ENNReal.ofReal CW))
    (hT3 : ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 G ≤ ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
          Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t = G)
    (hT4 : ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 G ≤ ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
          Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t = G) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Th t y - B.PMTh p.M t y)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (fun x ↦
            advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
              B.Om t y - B.PMOm p.M t y) x -
              (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
                (B.Om t x / B.rad t x - B.PMOmOverR p.M t x))) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  obtain ⟨Nv, Cu, hCu1, hvm⟩ := hVM
  obtain ⟨N₀, A, e, hA0, hcore⟩ := lemma48_e_ring_s_cyl_4_aux_core g Pr β Cg Cu hCu1 hgeo
  obtain ⟨N₀', A', e', hA0', hOmR⟩ :=
    lemma48_e_ring_s_cyl_4_aux_coreOmR g Pr β Cg Cu hCu1 hgeo CW hCW0 hW
  obtain ⟨N3, A3, e3, hA30, h3⟩ := hT3
  obtain ⟨N4, A4, e4, hA40, h4⟩ := hT4
  obtain ⟨CK, hCK⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK k
  obtain ⟨N₁, hN₁⟩ := Layer.polylog_absorb A e 1 one_pos
  obtain ⟨N₂, hN₂⟩ := Layer.polylog_absorb ((CK : ℝ) * (A + A')) (max e e') 1 one_pos
  obtain ⟨N₅, hN₅⟩ := Layer.polylog_absorb ((CK : ℝ) * A3) e3 (4 * β) (by linarith)
  obtain ⟨N₆, hN₆⟩ := Layer.polylog_absorb ((CK : ℝ) * A4) e4 (4 * β) (by linarith)
  refine ⟨max (max (max Nv N₀) (max N₀' N3)) (max (max N4 N₁) (max (max N₂ N₅) N₆)), ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hNv : Nv ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₀ : N₀ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₀' : N₀' ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN3 : N3 ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN4 : N4 ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN₁' : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN₂' : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (le_max_right _ _)) hN
  have hN₅' : N₅ ≤ p.N :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
        (le_max_right _ _)) hN
  have hN₆' : N₆ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hwf := hS.wf
  have hG := hS.gauge
  have hPH := hS.phase t ht
  have hxc := hwf.node_ok t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hballR : Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    have h1 := hPH.ℓ'_le
    unfold ell0Ring at h1
    have : p.gammaStar * p.ell ≤ g.R₀ / 2 := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos]))
  have hcpt : ∀ {F : R2 → ℝ}, tsupport F ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      HasCompactSupport F :=
    fun hF ↦ IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) g.R₀) (isClosed_tsupport _)
      (hF.trans hballR)
  have hvM := hvm p hp hNv R K Nprev hS hA j hj hjM t ht
  obtain ⟨hθ, hωs, hωt, hω⟩ := hcore p hp hN₀ R K Nprev hS j hj hjM t ht hvM
  obtain ⟨hRs, hRt, hR⟩ := hOmR p hp hN₀' R K Nprev hS j hj hjM t ht (hvM 1)
  obtain ⟨G3, hG3s, hG3t, hG3, hG3eq⟩ := h3 p hp hN3 R K Nprev hS hA j hj hjM t ht
  obtain ⟨G4, hG4s, hG4t, hG4, hG4eq⟩ := h4 p hp hN4 R K Nprev hS hA j hj hjM t ht
  have hvel : ∀ {F : R2 → ℝ} {b : ℝ}, ContDiff ℝ ∞ F →
      tsupport F ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      Analysis.cnorm p.m0 F ≤ ENNReal.ofReal b → 0 ≤ b →
      velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) F) ≤
        ENNReal.ofReal ((CK : ℝ) * b) := by
    intro F b hF hFt hFb hb
    rw [hm0] at hFb ⊢
    refine (hCK (B.xc t) hxc F hF (hcpt hFt) (hFt.trans hballR)).trans ?_
    rw [ENNReal.ofReal_mul CK.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hFb _
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hθ.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hN₁ p.N hN₁'
    calc A * Real.log p.N ^ e * p.N ^ (-3 : ℝ) ≤ p.N ^ (1 : ℝ) * p.N ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
  · have hFs : ContDiff ℝ ∞ (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
        (fun y ↦ B.Om t y - B.PMOm p.M t y) x -
        (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
          (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) :=
      hωs.sub hRs
    have hFt : tsupport (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
        (fun y ↦ B.Om t y - B.PMOm p.M t y) x -
        (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
          (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      have e1 : (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
          (fun y ↦ B.Om t y - B.PMOm p.M t y) x -
          (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) =
          (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
            B.Om t y - B.PMOm p.M t y)) +
          (fun x ↦ -((Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x))) := by rfl
      rw [e1]
      refine (tsupport_add _ _).trans (Set.union_subset hωt ?_)
      change tsupport (-(fun x ↦ (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
        (B.Om t x / B.rad t x - B.PMOmOverR p.M t x))) ⊆ _
      rw [tsupport_neg]; exact hRt
    have hFb : Analysis.cnorm p.m0 (fun x ↦
        advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t)
        (fun y ↦ B.Om t y - B.PMOm p.M t y) x -
        (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
          (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) ≤
        ENNReal.ofReal ((A + A') * Real.log p.N ^ (max e e') * p.N ^ (-3 : ℝ)) := by
      have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (p.m0 : ℕ∞) f :=
        fun hf ↦ hf.of_le (by exact_mod_cast le_top)
      have hsub := Analysis.cnorm_add_le (hcast hωs) (hcast hRs.neg)
      have e1 : (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Om t y - B.PMOm p.M t y) x +
          -((Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x))) =
          (fun x ↦ advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
            B.Om t y - B.PMOm p.M t y) x -
          (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
            (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)) := by
        rfl
      rw [e1, Evolution.reg_neg_size_aux] at hsub
      refine hsub.trans ((add_le_add hω hR).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.log p.N ^ e ≤ Real.log p.N ^ (max e e') :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
      have h2 : Real.log p.N ^ e' ≤ Real.log p.N ^ (max e e') :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
      have hN3nn : 0 ≤ p.N ^ (-3 : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hA0, mul_le_mul_of_nonneg_left h2 hA0',
        mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hlog0 (max e e'))) hN3nn]
    refine (hvel hFs hFt hFb (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hN₂ p.N hN₂'
    calc (CK : ℝ) * ((A + A') * Real.log p.N ^ (max e e') * p.N ^ (-3 : ℝ))
        = ((CK : ℝ) * (A + A') * Real.log p.N ^ (max e e')) * p.N ^ (-3 : ℝ) := by ring
      _ ≤ p.N ^ (1 : ℝ) * p.N ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
  · rw [hG3eq]
    refine (hvel hG3s hG3t hG3 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hN₅ p.N hN₅'
    rw [hp]
    calc (CK : ℝ) * (A3 * Real.log p.N ^ e3 * p.N ^ (-2 - 4 * β))
        = ((CK : ℝ) * A3 * Real.log p.N ^ e3) * p.N ^ (-2 - 4 * β) := by ring
      _ ≤ p.N ^ (4 * β) * p.N ^ (-2 - 4 * β) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; ring_nf
  · rw [hG4eq]
    refine (hvel hG4s hG4t hG4 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hN₆ p.N hN₆'
    rw [hp]
    calc (CK : ℝ) * (A4 * Real.log p.N ^ e4 * p.N ^ (-2 - 4 * β))
        = ((CK : ℝ) * A4 * Real.log p.N ^ e4) * p.N ^ (-2 - 4 * β) := by ring
      _ ≤ p.N ^ (4 * β) * p.N ^ (-2 - 4 * β) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; ring_nf

/-- Bounds on the model velocity of piece `j` from bounds on the realized pieces and on the
envelopes: each component is smooth, supported in the ball of radius `γ* ℓ`, with `C^n` norm at most
`Cu (log N) ^ Cu N ^ (β + n)` for `n ≤ m0 + 1`. -/
private theorem lemma48_e_ring_s_cyl_4_aux_vMg (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hTar : ∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k)))
    (hEnv : ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t)
    (hBands : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
      (R : NodeRecipeKin κ p.M B) (Nprev : ℝ),
      ∀ j, 1 ≤ j → (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
      (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0)) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ n ≤ p.m0 + 1, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 1, le_rfl, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  set K0 : ℕ := Nat.floor (1 / (8 * β)) - 10 with hK0
  have hall := fun n ↦ exists_cnorm_vMf_le g Kop hK Pr β Cg n hTar hEnv hBands
  choose Nf Cf hCf1 hf using hall
  refine ⟨∑ n ∈ Finset.range (K0 + 2), |Nf n|, ∑ n ∈ Finset.range (K0 + 2), Cf n, ?_, ?_⟩
  · have h1 : Cf 0 ≤ ∑ n ∈ Finset.range (K0 + 2), Cf n :=
      Finset.single_le_sum (f := Cf) (fun n _ ↦ zero_le_one.trans (hCf1 n))
        (Finset.mem_range.mpr (by omega))
    exact (hCf1 0).trans h1
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht n hn i
  have hm0 : p.m0 = K0 := by rw [hK0]; unfold Layer.LayerParams.m0; rw [hp]
  have hnK : n < K0 + 2 := by omega
  have hNn : Nf n ≤ p.N := by
    have h1 : |Nf n| ≤ ∑ n' ∈ Finset.range (K0 + 2), |Nf n'| :=
      Finset.single_le_sum (f := fun n' ↦ |Nf n'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hnK)
    exact (le_abs_self _).trans (h1.trans hN)
  obtain ⟨h1, h2, h3⟩ := hf n p hp hNn R K Nprev hS hA j hj hjM t ht i
  refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hS.gauge.one_le_log_N
  have hCle : Cf n ≤ ∑ n' ∈ Finset.range (K0 + 2), Cf n' :=
    Finset.single_le_sum (f := Cf) (fun n' _ ↦ zero_le_one.trans (hCf1 n'))
      (Finset.mem_range.mpr hnK)
  have hC0 : 0 ≤ Cf n := zero_le_one.trans (hCf1 n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hCle (Real.rpow_le_rpow_of_exponent_le hlog1 hCle)
      (Real.rpow_nonneg (by linarith) _) (hC0.trans hCle))
    (Real.rpow_nonneg hNpos.le _)

/-- The same model velocity bound with no extra hypotheses, past a threshold in `N`. -/
theorem lemma48_e_ring_s_cyl_4_aux_vMgR (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ n ≤ p.m0 + 1, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) := by
  obtain ⟨NT, hT⟩ := targets_ring g Pr β (max Cg 0)
  obtain ⟨NE, hE⟩ := envBound_recipe_ring g Pr β (max Cg 0) (le_max_right _ _)
  obtain ⟨Nthr, Cu, hCu, h⟩ := lemma48_e_ring_s_cyl_4_aux_vMg g Kop hK Pr β (max Cg 0)
    ⟨NT, fun k ↦ by
      obtain ⟨T, hT1, hTk⟩ := hT k
      exact ⟨T, hT1, fun p hp hN {κ} {B} R K Nprev hS hA j hj hjM t ht ↦
          (hTk p hp hN R K Nprev hS hA j hj hjM t ht).2.1.2.2⟩⟩
    ⟨NE, fun m j hj ↦ by
      obtain ⟨C, hC⟩ := hE m j hj
      exact ⟨C, fun p hp hN {κ} {B} R K Nprev hS hA hjM t ht ↦
          hC p hp hN R K Nprev hS hA (by omega) t ht⟩⟩
    (fun p {κ} {B} R Nprev j hj ↦
          ⟨(piece_bands_ring Pr p R Nprev j hj).2.1,
            (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1⟩)
  exact ⟨Nthr, Cu, hCu, fun p hp hN {κ} {B} R K Nprev hS hA ↦
    h p hp hN R K Nprev (targets_ring_s_cyl_8_aux_recipeMono p R K Nprev (le_max_left Cg 0) hS) hA⟩

/-- Derivative bounds `A L ^ |v|` and `B L ^ |v|` on `S` add for a sum. -/
theorem abs_iteratedPartialDeriv_add_le_pow (S : Set R2) (n : ℕ) (f h : R2 → ℝ) (A B L : ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hA : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v f y| ≤ A * L ^ v.length)
    (hB : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v h y| ≤ B * L ^ v.length) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ f y + h y) ∧
      ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v (fun y ↦ f y + h y) y| ≤
        (A + B) * L ^ v.length := by
  refine ⟨hf.add hh, fun v hv y hy ↦ ?_⟩
  have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast le_top)
  have hhn : ContDiff ℝ n h := hh.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_add hfn hhn v hv]
  calc |iteratedPartialDeriv v f y + iteratedPartialDeriv v h y|
      ≤ |iteratedPartialDeriv v f y| + |iteratedPartialDeriv v h y| := abs_add_le _ _
    _ ≤ A * L ^ v.length + B * L ^ v.length := add_le_add (hA v hv y hy) (hB v hv y hy)
    _ = (A + B) * L ^ v.length := by ring

/-- A derivative bound `A L ^ |v|` on `S` scales by `|c|` for `c f`. -/
theorem abs_iteratedPartialDeriv_const_mul_le_pow (S : Set R2) (n : ℕ) (f : R2 → ℝ) (c A L : ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hA : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v f y| ≤ A * L ^ v.length) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c * f y) ∧
      ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v (fun y ↦ c * f y) y| ≤
        (|c| * A) * L ^ v.length := by
  refine ⟨contDiff_const.mul hf, fun v hv y hy ↦ ?_⟩
  rw [Analysis.iterPartial_const_mul c f v, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA v hv y hy) (abs_nonneg _)

/-- Exponent arithmetic for Lemma 4.8 (e): with `m0 = ⌊1 / (8 β)⌋ - 10` and `M = ⌈1 / β²⌉`,
`m0 + 1 - 2 β M ≤ -3 - 4 β`. -/
theorem lemma48_e_ring_s_pot_10_aux_expo3 (β : ℝ) (hβ0 : 0 < β)
    (hβ80 : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : m0 = Nat.floor (1 / (8 * β)) - 10) (hM : M = Nat.ceil (1 / β ^ 2)) :
    (m0 : ℝ) + 1 - 2 * β * M ≤ -3 - 4 * β := by
  have h1 : (m0 : ℝ) ≤ 1 / (8 * β) := by
    have : (m0 : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by rw [hm0]; exact_mod_cast Nat.sub_le _ _
    exact this.trans (Nat.floor_le (by positivity))
  have h2 : 1 / β ^ 2 ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  have h3 : 2 / β ≤ 2 * β * M := by
    have : 2 * β * (1 / β ^ 2) = 2 / β := by field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (8 * β) + 4 + 4 * β - 2 / β ≤ 0 := by
    rw [show 1 / (8 * β) + 4 + 4 * β - 2 / β = (1 + (4 + 4 * β) * (8 * β) - 16) / (8 * β) by
      field_simp; ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  linarith

/-- Arithmetic step for the torque remainder: the product of the factor bounds is at most an
explicit constant times a power of `log N` times `N ^ (-2 - 4β)`. -/
theorem lemma48_e_ring_s_pot_10_aux_arithG (k Mβ q : ℕ) (N G β Cg C0 P γs Cz Gz lgN : ℝ)
    (hN : 1 ≤ N)
    (hGdef : G = lgN ^ Cg) (hlg : 1 ≤ lgN) (hC0 : 0 ≤ C0) (hP1 : 1 ≤ P) (hPG : P ≤ G) (hγ1 : 1 ≤ γs)
    (hγG : γs ≤ G) (hCz : 0 ≤ Cz) (hGz0 : 0 ≤ Gz) (hGz : Gz ≤ Cz * lgN ^ Cz * N ^ β) (hβ : 0 < β)
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) :
    2 * (2 ^ k * ((C0 * G ^ q) * P ^ (Mβ + 2) * (2 * (γs * N ^ (-(2 * β)))) ^ (Mβ + 1)) *
        (((k : ℝ) + 1) * (Gz * N ^ (k + 1)))) ≤
      (2 * 2 ^ k * C0 * (((k : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) * lgN ^
        (Cg * (2 * Mβ + 3) + Cz + Cg * q) *
        N ^ (-2 - 4 * β) := by
  have hG : 1 ≤ G := by linarith
  have hlg0 : 0 ≤ lgN := by linarith
  have hlgpos : 0 < lgN := by linarith
  have harith := Layer.transport_term_arith k Mβ N G β Cg (C0 * G ^ q) P γs Cz Gz lgN
      hN hGdef hlg
    (by positivity) hP1 hPG hγ1 hγG hCz hGz0 hGz hβ hexpo
  have e2 : (C0 * G ^ q) = C0 * lgN ^ (Cg * (q : ℝ)) := by
    rw [hGdef, ← Real.rpow_natCast (lgN ^ Cg) q, ← Real.rpow_mul hlg0]
  refine harith.trans (le_of_eq ?_)
  rw [e2]
  calc (2 * 2 ^ k * (C0 * lgN ^ (Cg * (q : ℝ))) * (((k : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) *
        lgN ^ (Cg * (2 * Mβ + 3) + Cz) * N ^ (-2 - 4 * β)
      = (2 * 2 ^ k * C0 * (((k : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) *
          (lgN ^ (Cg * (q : ℝ)) * lgN ^ (Cg * (2 * Mβ + 3) + Cz)) * N ^ (-2 - 4 * β) := by ring
    _ = _ := by rw [← Real.rpow_add hlgpos]; congr 2; ring_nf

/-- The same arithmetic step without the gauge factor `P`. -/
theorem lemma48_e_ring_s_pot_10_aux_arith3 (k Mβ : ℕ) (N G β Cg C0 γs Cz Gz lgN : ℝ)
    (hN : 1 ≤ N)
    (hGdef : G = lgN ^ Cg) (hlg : 1 ≤ lgN) (hC0 : 0 ≤ C0) (hγ1 : 1 ≤ γs)
    (hγG : γs ≤ G) (hCz : 0 ≤ Cz)
    (hGz0 : 0 ≤ Gz) (hGz : Gz ≤ Cz * lgN ^ Cz * N ^ (2 * β))
    (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -3 - 4 * β) :
    2 * (2 ^ k * (C0 * (2 * (γs * N ^ (-(2 * β)))) ^ (Mβ + 1)) *
      (((k : ℝ) + 1) * (Gz * N ^ (k + 1)))) ≤
      (2 * 2 ^ k * C0 * (((k : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) * lgN ^ (Cg * (Mβ + 1) + Cz) * N ^
        (-2 - 4 * β) := by
  have hG : 1 ≤ G := by linarith
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 ≤ lgN := by linarith
  have hlgpos : 0 < lgN := by linarith
  have hNpow : (N ^ (-(2 * β))) ^ (Mβ + 1) * (N ^ (2 * β) * N ^ (k + 1)) ≤ N ^ (-2 - 4 * β) := by
    rw [← Real.rpow_natCast (N ^ (-(2 * β))), ← Real.rpow_mul hN0.le, ← Real.rpow_natCast N (k + 1),
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    push_cast
    nlinarith
  have hγpow : γs ^ (Mβ + 1) ≤ G ^ (Mβ + 1) := pow_le_pow_left₀ (by linarith) hγG _
  have hGG : G ^ (Mβ + 1) = lgN ^ (Cg * (Mβ + 1)) := by
    rw [hGdef, ← Real.rpow_natCast, ← Real.rpow_mul hlg0]; congr 1; push_cast; ring
  have e : 2 * (2 ^ k * (C0 * (2 * (γs * N ^ (-(2 * β)))) ^ (Mβ + 1)) *
      (((k : ℝ) + 1) * (Gz * N ^ (k + 1)))) =
      (2 * 2 ^ k * C0 * ((k : ℝ) + 1) * 2 ^ (Mβ + 1)) * γs ^ (Mβ + 1) * Gz *
        ((N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ (k + 1)) := by ring
  rw [e]
  calc (2 * 2 ^ k * C0 * ((k : ℝ) + 1) * 2 ^ (Mβ + 1)) * γs ^ (Mβ + 1) * Gz * ((N ^ (-(2 * β))) ^
      (Mβ + 1) * N ^ (k + 1))
      ≤ (2 * 2 ^ k * C0 * ((k : ℝ) + 1) * 2 ^ (Mβ + 1)) * G ^ (Mβ + 1) *
        (Cz * lgN ^ Cz * N ^ (2 * β)) *
          ((N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ (k + 1)) := by gcongr
    _ = (2 * 2 ^ k * C0 * (((k : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) *
        (lgN ^ (Cg * (Mβ + 1)) * lgN ^ Cz) *
          ((N ^ (-(2 * β))) ^ (Mβ + 1) * (N ^ (2 * β) * N ^ (k + 1))) := by rw [hGG]; ring
    _ ≤ (2 * 2 ^ k * C0 * (((k : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) *
        (lgN ^ (Cg * (Mβ + 1)) * lgN ^ Cz) *
          N ^ (-2 - 4 * β) := by
        apply mul_le_mul_of_nonneg_left hNpow; positivity
    _ = _ := by rw [← Real.rpow_add hlgpos]

end EulerBlowup.Ring.Layer
