/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Strain
import PDE.Analysis.Normed.PiLp.CompareExp

public import EulerBlowup.Layer.Stage.NodeVorticity
import CAS.CEGA

/-!
# Clause (i) of the node census

Within `N ^ (-2 + 9β/4)` of the node the component of the layer velocity along the wave vector is
small (`layer_node_census_s_cyl_3_xP5_clause_i9`), in the form used by the stage output
(`layer_node_census_s_cyl_3_aux_glue_i9`). The proof bounds the recentred velocity of a packet at
the node through its displaced site jets (`layer_node_census_s_cyl_3_aux_jet`), using that the
shear along `ξ` takes values perpendicular to `ξ`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The shear along `ξ` takes values perpendicular to `ξ`. -/
private theorem layer_node_census_s_cyl_3_aux_inner_shear (ξ v : R2) :
    inner ℝ ξ (Layer.shearCLM ξ v) = 0 := by
  unfold Layer.shearCLM
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_smul_right,
    Tower.frame2D_facts_aux_inner_self_perp]
  ring

/-- The same for any multiple of `ξ`. -/
private theorem layer_node_census_s_cyl_3_aux_inner_shear' (ξ v : R2) (c : ℝ) :
    inner ℝ (c • ξ) ((Layer.shearCLM ξ) v) = 0 := by
  rw [real_inner_smul_left, layer_node_census_s_cyl_3_aux_inner_shear, mul_zero]

/-- The component of a packet velocity at offset `δ` along a multiple of `N ∇X(0)` is at most its
value at the node plus the shear and Taylor errors from the displaced site jets. -/
theorem layer_node_census_s_cyl_3_aux_packet_normal2 {rg : RingGeom}
    {Kop : (R2 → ℝ) → R2 → R2} {xc : R2}
    {X : R2 → ℝ} {N : ℝ} {l : ℕ} {ϑ : ℝ} {g : R2 → ℝ} {lam B Bθ εK d : ℝ} {nω nv : ℕ}
    (hJ : DisplacedSiteJets rg Kop xc X N l ϑ g lam B Bθ εK d nω nv) (hnv : 2 ≤ nv) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hNl : 0 ≤ N * l) (hε : 0 ≤ εK) (c V0 : ℝ)
    (hdiff : ∀ y : R2, ‖y‖ ≤ d → DifferentiableAt ℝ (KN Kop xc (Layer.packet N l X ϑ g)) y)
    (hV0 : |inner ℝ (c • (N • Layer.gradV X 0)) (KN Kop xc (Layer.packet N l X ϑ g) 0)| ≤ V0) :
    ∀ δ : R2, ‖δ‖ ≤ d →
      |inner ℝ (c • (N • Layer.gradV X 0)) (KN Kop xc (Layer.packet N l X ϑ g) δ)| ≤
        V0 + ‖c • (N • Layer.gradV X 0)‖ *
          (B * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + εK) * ‖δ‖ +
            2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖)) := by
  intro δ hδ
  set u := KN Kop xc (Layer.packet N l X ϑ g)
  set η := c • (N • Layer.gradV X 0) with hη
  set A := fderiv ℝ u 0 with hA
  set S := g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0)) with hS
  have hdiffi : ∀ i : Fin 2, ∀ y : R2, ‖y‖ ≤ d → DifferentiableAt ℝ (fun x ↦ u x i) y := by
    intro i y hy
    exact (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).differentiableAt.comp y (hdiff y hy)
  set rem : R2 := u δ - u 0 - A δ with hrem
  have hrem_i : ∀ i : Fin 2, |rem i| ≤ B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖ := by
    intro i
    have h := layer_node_census_s_cyl_3_aux_packet_taylor hJ hnv hd hB hNl hε i (hdiffi i) δ hδ
    rw [fderiv_coord_apply (hdiff 0 (by simp [hd])) δ i] at h
    simpa [hrem, hA] using h
  have hrem_norm : ‖rem‖ ≤ 2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖) := by
    have h2 : ‖rem‖ ≤ |rem 0| + |rem 1| := (PiLp.norm_le_sum_norm rem).trans_eq (Fin.sum_univ_two _)
    linarith [hrem_i 0, hrem_i 1]
  have hS0 : inner ℝ η (S δ) = 0 := by
    rw [hS, hη, smul_apply, smul_apply, inner_smul_right,
      inner_smul_right, layer_node_census_s_cyl_3_aux_inner_shear', mul_zero, mul_zero]
  have hdecomp : u δ = u 0 + (A - S) δ + S δ + rem := by
    simp only [hrem, sub_apply]; abel
  have hE := hJ.shear_node
  rw [hdecomp, inner_add_right, inner_add_right, inner_add_right, hS0, add_zero]
  have h2 : |inner ℝ η ((A - S) δ)| ≤
      ‖η‖ * (B * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + εK) * ‖δ‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have h3 : |inner ℝ η rem| ≤ ‖η‖ * (2 * (B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg _))
  calc |inner ℝ η (u 0) + inner ℝ η ((A - S) δ) + inner ℝ η rem|
      ≤ |inner ℝ η (u 0)| + |inner ℝ η ((A - S) δ)| + |inner ℝ η rem| := abs_add_three _ _ _
    _ ≤ _ := by nlinarith [hV0, h2, h3, norm_nonneg η]

/-- From the displaced site jets, the packet velocity moves by at most `2 B (1 + 2 N l εK) |δ|` from
the node to `δ`. -/
private theorem layer_node_census_s_cyl_3_aux_packet_disp_diff {rg : RingGeom}
    {Kop : (R2 → ℝ) → R2 → R2} {xc : R2}
    {X : R2 → ℝ} {N : ℝ} {l : ℕ} {ϑ : ℝ} {g : R2 → ℝ} {lam B Bθ εK d : ℝ} {nω nv : ℕ}
    (hJ : DisplacedSiteJets rg Kop xc X N l ϑ g lam B Bθ εK d nω nv) (hnv : 1 ≤ nv) :
    ∀ δ : R2, ‖δ‖ ≤ d →
      ‖KN Kop xc (Layer.packet N l X ϑ g) δ - KN Kop xc (Layer.packet N l X ϑ g) 0‖ ≤
        2 * (B * (1 + (2 * N * l) * εK) * ‖δ‖) := by
  intro δ hδ
  set u := KN Kop xc (Layer.packet N l X ϑ g)
  have hcomp : ∀ i : Fin 2, |u δ i - u 0 i| ≤ B * (1 + (2 * N * l) * εK) * ‖δ‖ := by
    intro i
    have h := hJ.vel_disp δ hδ 0 (by omega) i
    simp only [pow_zero, zero_add, pow_one] at h
    have e : ‖iteratedFDeriv ℝ 0 (fun x ↦ u x i) δ - iteratedFDeriv ℝ 0 (fun x ↦ u x i) 0‖ =
        ‖u δ i - u 0 i‖ := by
      rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin0 ℝ R2 ℝ), map_sub]
      simp [iteratedFDeriv_zero_apply]
    rw [← Real.norm_eq_abs, ← e]
    exact h
  have h2 : ‖u δ - u 0‖ ≤ |(u δ - u 0) 0| + |(u δ - u 0) 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg ((u δ - u 0) 0), abs_nonneg ((u δ - u 0) 1), sq_abs ((u δ - u 0) 0),
      sq_abs ((u δ - u 0) 1)]
  simp only [PiLp.sub_apply] at h2
  linarith [hcomp 0, hcomp 1]

/-- The vorticity envelopes of the first piece vanish outside the mode `(1, 0)`. -/
private theorem layer_node_census_s_cyl_3_aux_off {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (l : ℕ) (q : Fin 2)
    (h : ¬ (l = 1 ∧ q = 0)) (t : ℝ) (x : R2) : (piece Pr p R Nprev 1).om.g l q t x = 0 := by
  have hpiece : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by simp [piece, pieceFam]
  have hθ : (seedMode Pr p).th.coef l q B.tIn = fun _ ↦ (0 : ℝ) := by
    funext y
    unfold BoussinesqBlowup.Layer.seedMode Analysis.Pres.coef
    by_cases hl : l ≤ 1
    · simp only [hl, ite_true, h, ite_false]
    · simp only [hl, ite_false]
  have hω : (seedMode Pr p).om.coef l q B.tIn = fun _ ↦ (0 : ℝ) := by
    funext y
    unfold BoussinesqBlowup.Layer.seedMode Analysis.Pres.coef Analysis.Pres.zero
    split_ifs <;> rfl
  have hvec : ∀ y : R2, ((seedMode Pr p).th.coef l q B.tIn y) • e 0 +
      ((seedMode Pr p).om.coef l q B.tIn y / (B.nu κ p.N * l)) • e 1 = (0 : R2) := by
    intro y; rw [hθ, hω]; simp
  rw [hpiece]
  unfold mainPiece Layer.Pres2.smulTime Analysis.Pres.smulFun Layer.solOp Layer.solOpPair
  simp only [hvec, map_zero]
  simp

/-- `|Re (e^{iϑ} (D + i (a + S) x))| ≤ ‖D‖ + ‖S‖ |x| + |sin ϑ| |a| |x|`. -/
private theorem layer_node_census_s_cyl_3_aux_jet_cplx (ϑ : ℝ) (D S : ℂ) (a x : ℝ) :
    |(Complex.exp (Complex.I * ϑ) * (D + Complex.I * ((a : ℂ) + S) * (x : ℂ))).re| ≤
      ‖D‖ + ‖S‖ * |x| + |Real.sin ϑ| * |a| * |x| := by
  have hE : ‖Complex.exp (Complex.I * ϑ)‖ = 1 := Complex.norm_exp_I_mul_ofReal ϑ
  have hsplit : Complex.exp (Complex.I * ϑ) * (D + Complex.I * ((a : ℂ) + S) * (x : ℂ)) =
      Complex.exp (Complex.I * ϑ) * (D + Complex.I * S * (x : ℂ)) +
        Complex.exp (Complex.I * ϑ) * Complex.I * ((a * x : ℝ) : ℂ) := by cas
  have h1 : |(Complex.exp (Complex.I * ϑ) * (D + Complex.I * S * (x : ℂ))).re| ≤
      ‖D‖ + ‖S‖ * |x| := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hE, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (Complex.exp (Complex.I * ϑ) * Complex.I * ((a * x : ℝ) : ℂ)).re =
      -(Real.sin ϑ * (a * x)) := by
    rw [Complex.re_mul_ofReal]
    simp [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  rw [hsplit, Complex.add_re, h2]
  have h3 : |-(Real.sin ϑ * (a * x))| = |Real.sin ϑ| * |a| * |x| := by
    rw [abs_neg, abs_mul, abs_mul]; ring
  calc _ ≤ |(Complex.exp (Complex.I * ϑ) * (D + Complex.I * S * (x : ℂ))).re| +
        |-(Real.sin ϑ * (a * x))| :=
        abs_add_le _ _
    _ ≤ _ := by rw [h3]; exact add_le_add h1 le_rfl

/-- Arithmetic collecting the node velocity terms into one bound with the factor `4 + A2 + 2 Cz`. -/
private theorem layer_node_census_s_cyl_3_aux_jet_collect (A2 Cz P Pa Pz G0 S N l lam H rinv q : ℝ)
    (hA2 : 0 ≤ A2) (hCz : 0 ≤ Cz) (hP1 : 1 ≤ P) (hPa : Pa ≤ P) (hPz : Pz ≤ P)
    (hG0 : 0 ≤ G0) (hS : 0 ≤ S) (hNl : 1 ≤ N * l) (hlam : 0 ≤ lam) (hH : 0 ≤ H)
    (hrinv : 0 ≤ rinv) (hq : 0 ≤ q) :
    2 * (Cz * Pz * (G0 * q)) + (A2 * Pa * (G0 * (lam / (N * l) ^ 2)) + 4 * (S / (N * l))) ≤
      (4 + A2 + 2 * Cz) * P * (S / (N * l) +
        G0 * ((lam + H + rinv) / (N * l) ^ 2 + (2 * N * l) * q)) := by
  have hCP : 4 ≤ (4 + A2 + 2 * Cz) * P := by nlinarith
  have hT1 : 4 * (S / (N * l)) ≤ (4 + A2 + 2 * Cz) * P * (S / (N * l)) :=
    mul_le_mul_of_nonneg_right hCP (by positivity)
  have hT2 : A2 * Pa * (G0 * (lam / (N * l) ^ 2)) ≤
      (4 + A2 + 2 * Cz) * P * (G0 * ((lam + H + rinv) / (N * l) ^ 2)) := by
    have hfrac : lam / (N * l) ^ 2 ≤ (lam + H + rinv) / (N * l) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hPa0 : A2 * Pa ≤ (4 + A2 + 2 * Cz) * P := by nlinarith
    exact mul_le_mul hPa0 (mul_le_mul_of_nonneg_left hfrac hG0) (by positivity) (by positivity)
  have hT3 : 2 * (Cz * Pz * (G0 * q)) ≤ (4 + A2 + 2 * Cz) * P * (G0 * ((2 * N * l) * q)) := by
    have hq2 : q ≤ (2 * N * l) * q := le_mul_of_one_le_left hq (by linarith)
    have hPz0 : 2 * Cz * Pz ≤ (4 + A2 + 2 * Cz) * P := by nlinarith
    calc 2 * (Cz * Pz * (G0 * q)) = (2 * Cz * Pz) * (G0 * q) := by ring
      _ ≤ (4 + A2 + 2 * Cz) * P * (G0 * ((2 * N * l) * q)) :=
          mul_le_mul hPz0 (mul_le_mul_of_nonneg_left hq2 hG0) (by positivity) (by positivity)
  have e : (4 + A2 + 2 * Cz) * P *
      (S / (N * l) + G0 * ((lam + H + rinv) / (N * l) ^ 2 + (2 * N * l) * q)) =
      (4 + A2 + 2 * Cz) * P * (S / (N * l)) + (4 + A2 + 2 * Cz) * P *
        (G0 * ((lam + H + rinv) / (N * l) ^ 2)) +
        (4 + A2 + 2 * Cz) * P * (G0 * ((2 * N * l) * q)) := by ring
  rw [e]
  linarith

/-- The recentred velocity of a packet at the node is at most `C (γ + CX) ^ e` times
`|sin ϑ| |g(0)| / (N l)` plus `G0 ((λ + |Hess X| + 1/r₀) / (N l)² + 2 N l (λ / (N l)) ^ (K + 1))`.
-/
private theorem layer_node_census_s_cyl_3_aux_jet :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 2 * K + 2 ≤ imax → ∀ (ϑ : ℝ),
        ‖KN Kop xc (Layer.packet N l X ϑ g) 0‖ ≤
          C * (γ + CX) ^ e' *
            (|Real.sin ϑ| * |g 0| / (N * l) +
              G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2 +
                (2 * N * l) * (lam / (N * l)) ^ (K + 1))) := by
  intro rg Kop hK imax
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  obtain ⟨Ca, hCa, ea, hak⟩ := exists_cnormOnC_aRing_le rg imax
  have hr0 := rg.r₀_pos
  refine ⟨4 + 8 / rg.r₀ * (2 * imax + 1) * Ca + 2 * Cz, by positivity, ea + ez + 1, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam0 : 0 ≤ lam := (inv_pos.2 hr0).le.trans hE.r0inv_le_lam
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by positivity
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hE.lam_le
  have hq0 : 0 ≤ lam / (N * l) := by positivity
  have hg := hE.smooth
  have hsupp := hE.supp
  obtain ⟨hXs, -⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  obtain ⟨_, hrc⟩ := radN_pos_near_node rg xc hxc
  have hrc0 : 0 < rg.radN xc 0 := by linarith
  have hrcinv : (rg.radN xc 0)⁻¹ ≤ 2 / rg.r₀ := by
    rw [inv_le_comm₀ hrc0 (by positivity), inv_div]; linarith
  have hgradnorm : ‖Layer.gradV X 0‖ = gradSize X 0 := by
    unfold gradSize; rw [Layer.fderiv_eq_innerSL_gradV, innerSL_apply_norm]
  have hξlo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Layer.gradV X 0‖ := by
    rw [hgradnorm]; exact h.hx.grad_lower
  have hξhi : ‖Layer.gradV X 0‖ ≤ γ := by rw [hgradnorm]; exact h.hx.grad_upper
  have hhalf : (1 / 2 : ℝ) ≤ ‖Layer.gradV X 0‖ := by
    refine le_trans ?_ hξlo
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hηn : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ = l * N * ‖Layer.gradV X 0‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
        abs_of_pos hN0, mul_assoc]
  have hηγ : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ≤ N * l * γ := by
    rw [hηn, mul_comm (l : ℝ) N]; exact mul_le_mul_of_nonneg_left hξhi hNl.le
  have hηlo : N * l / 2 ≤ ‖(l : ℝ) • (N • Layer.gradV X 0)‖ := by
    rw [hηn, mul_comm (l : ℝ) N]; nlinarith [hhalf, hNl]
  have hηpos : 0 < ‖(l : ℝ) • (N • Layer.gradV X 0)‖ := by linarith [hηlo, hNl]
  have hηa : ∀ a : Fin 2, |((l : ℝ) • (N • Layer.gradV X 0)) a| ≤ N * l * γ := fun a ↦
    (abs_apply_le_norm _ a).trans hηγ
  have hηa' : ∀ a : Fin 2, |((l : ℝ) • (N • Layer.gradV X 0)) a| ≤
      ‖(l : ℝ) • (N • Layer.gradV X 0)‖ := fun a ↦
    abs_apply_le_norm _ a
  have hηsq : N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 = ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 := by
    have hpdφ : ∀ i, pd i (Layer.phiL l X) 0 = l * pd i X 0 := by
      intro i; unfold pd Layer.phiL; rw [fderiv_const_mul (hXd 0)]; rfl
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Layer.smul_smul_gradV_apply,
        Layer.smul_smul_gradV_apply]
    unfold Layer.gradSq; rw [hpdφ, hpdφ]; ring
  have ha0 : aRing rg xc N (Layer.phiL l X) g 0 0 =
      ((rg.radN xc 0 * g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 : ℝ) : ℂ) := by
    change ((rg.radN xc 0 * g 0 : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ) = _
    rw [hηsq]; push_cast; ring
  have hAs : ∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  have hAd : ∀ k, Differentiable ℝ (aRing rg xc N (Layer.phiL l X) g k) :=
    fun k ↦ (hAs k).differentiable (by simp)
  have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by positivity)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2) := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hjet0 : ∀ k ≤ K, ‖aRing rg xc N (Layer.phiL l X) g k 0‖ ≤ 2 * U * (lam / (N * l)) ^ k := by
    intro k hk
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 k (by omega)
    have := (Layer.norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).1 hb
    rw [hU]; refine this.trans_eq ?_; ring
  have hjet1 : ∀ k ≤ K, ∀ i, ‖Layer.pdC i (aRing rg xc N (Layer.phiL l X) g k) 0‖ ≤
      2 * U * lam := by
    intro k hk i
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 1 k (by omega)
    have := (Layer.norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).2.1 hb i
    refine this.trans ?_
    rw [hU]
    have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    calc 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 1))
        = 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * (lam / (N * l)) ^ k := by ring
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * 1 := by gcongr
      _ = _ := by ring
  have hD1 : ∀ a, Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1),
        Layer.pdC a (aRing rg xc N (Layer.phiL l X) g k) x := fun a ↦
    Layer.pdC_finset_sum (fun k _ ↦ hAd k) a
  have hmemK : ∀ k ∈ Finset.range (K + 1), k ≤ K :=
    fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnD1 : ∀ a, ‖Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0‖ ≤
      ((K : ℝ) + 1) * (2 * U * lam) := by
    intro a
    rw [hD1 a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), ‖Layer.pdC a (aRing rg xc N (Layer.phiL l X) g k) 0‖
        ≤ ∑ k ∈ Finset.range (K + 1), 2 * U * lam := Finset.sum_le_sum fun k hk ↦
          hjet1 k (hmemK k hk) a
      _ = _ := by simp
  have hAK0 : ARing rg xc N (Layer.phiL l X) g K 0 =
      aRing rg xc N (Layer.phiL l X) g 0 0 + ∑ k ∈ Finset.range K,
        aRing rg xc N (Layer.phiL l X) g (k + 1) 0 := by
    change ∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL l X) g k 0 = _
    rw [Finset.sum_range_succ']; ring
  have hnS : ‖∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖ ≤
      (K : ℝ) * (2 * U * (lam / (N * l))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range K, ‖aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖
        ≤ ∑ k ∈ Finset.range K, 2 * U * (lam / (N * l)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk : k + 1 ≤ K := Finset.mem_range.mp hk
          refine (hjet0 (k + 1) hk).trans ?_
          rw [pow_succ]
          have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
          calc 2 * U * ((lam / (N * l)) ^ k * (lam / (N * l))) =
                2 * U * (lam / (N * l)) * (lam / (N * l)) ^ k := by ring
            _ ≤ 2 * U * (lam / (N * l)) * 1 := by gcongr
            _ = _ := by ring
      _ = _ := by simp
  have ha0η : ∀ b : Fin 2, |rg.radN xc 0 * g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2| *
      |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤ rg.radN xc 0 * |g 0| * (2 / (N * l)) := by
    intro b
    rw [abs_div, abs_mul, abs_of_pos hrc0,
        abs_of_pos (by positivity : (0 : ℝ) < ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2)]
    have h1 : rg.radN xc 0 * |g 0| / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 *
        |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤
        rg.radN xc 0 * |g 0| / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 * ‖(l : ℝ) •
          (N • Layer.gradV X 0)‖ :=
      mul_le_mul_of_nonneg_left (hηa' b) (by positivity)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hηpos.ne']
    rw [div_le_iff₀ hηpos]
    calc rg.radN xc 0 * |g 0| = rg.radN xc 0 * |g 0| * (2 / (N * l)) * (N * l / 2) := by grind
      _ ≤ rg.radN xc 0 * |g 0| * (2 / (N * l)) * ‖(l : ℝ) • (N • Layer.gradV X 0)‖ := by gcongr
  have hcomp : ∀ b : Fin 2,
      |(Complex.exp (Complex.I * ϑ) *
          (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0 +
            Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ))).re| ≤
        ((K : ℝ) + 1) * (2 * U * lam) + (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) +
          |Real.sin ϑ| * (rg.radN xc 0 * |g 0| * (2 / (N * l))) := by
    intro b
    rw [hAK0, ha0]
    refine (layer_node_census_s_cyl_3_aux_jet_cplx ϑ _ _ _ _).trans ?_
    have t1 := hnD1 b
    have t2 : ‖∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖ *
        |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤ (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) :=
      mul_le_mul hnS (hηa b) (abs_nonneg _) (by positivity)
    have t3 : |Real.sin ϑ| * |rg.radN xc 0 * g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2| *
        |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤
            |Real.sin ϑ| * (rg.radN xc 0 * |g 0| * (2 / (N * l))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ha0η b) (abs_nonneg _)
    linarith
  have hvK : ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
      (8 / rg.r₀ * (2 * imax + 1) * Ca) * (γ + CX) ^ (ea + 1) * (G0 * (lam / (N * l) ^ 2)) +
        4 * (|Real.sin ϑ| * |g 0| / (N * l)) := by
    rw [vK_ring_apply_zero rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ,
        norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrc0), Tower.frame2D_facts_aux_norm_perp]
    have hc0 := hcomp 0
    have hc1 := hcomp 1
    generalize hv0 :
        (Complex.exp (Complex.I * ϑ) * (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 +
        Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
          ((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ) : ℂ))).re = v0
      at hc0 ⊢
    generalize hv1 :
        (Complex.exp (Complex.I * ϑ) * (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0 +
        Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
          ((((l : ℝ) • (N • Layer.gradV X 0)) 1 : ℝ) : ℂ))).re = v1
      at hc1 ⊢
    refine (mul_le_mul_of_nonneg_left
        (BoussinesqBlowup.norm_smul_e_add_smul_e_le v0 v1) (inv_pos.2 hrc0).le).trans ?_
    have hK1 : (K : ℝ) ≤ imax := by exact_mod_cast (by omega : K ≤ imax)
    have hB : ((K : ℝ) + 1) * (2 * U * lam) + (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) ≤
        (2 * imax + 1) * (2 * U * lam) * γ := by
      have e1 : (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) =
          (K : ℝ) * (2 * U * lam) * γ := by
        field_simp
      rw [e1]
      have h1 : ((K : ℝ) + 1) * (2 * U * lam) ≤ ((K : ℝ) + 1) * (2 * U * lam) * γ :=
        le_mul_of_one_le_right (by positivity) hγ
      calc ((K : ℝ) + 1) * (2 * U * lam) + (K : ℝ) * (2 * U * lam) * γ
          ≤ ((K : ℝ) + 1) * (2 * U * lam) * γ + (K : ℝ) * (2 * U * lam) * γ := by linarith
        _ = (2 * (K : ℝ) + 1) * (2 * U * lam) * γ := by ring
        _ ≤ (2 * imax + 1) * (2 * U * lam) * γ := by gcongr
    have hsum : |v0| + |v1| ≤
        2 * ((2 * imax + 1) * (2 * U * lam) * γ) +
          2 * (|Real.sin ϑ| * (rg.radN xc 0 * |g 0| * (2 / (N * l)))) := by
      linarith
    refine (mul_le_mul_of_nonneg_left hsum (inv_pos.2 hrc0).le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have hpow : (γ + CX) ^ ea * γ ≤ (γ + CX) ^ (ea + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc (rg.radN xc 0)⁻¹ * (2 * ((2 * imax + 1) * (2 * U * lam) * γ))
          ≤ (2 / rg.r₀) * (2 * ((2 * imax + 1) * (2 * U * lam) * γ)) :=
            mul_le_mul_of_nonneg_right hrcinv (by positivity)
        _ = (8 / rg.r₀ * (2 * imax + 1) * Ca) * ((γ + CX) ^ ea * γ) *
            (G0 * (lam / (N * l) ^ 2)) := by
            grind
        _ ≤ (8 / rg.r₀ * (2 * imax + 1) * Ca) * (γ + CX) ^ (ea + 1) *
            (G0 * (lam / (N * l) ^ 2)) := by
            gcongr
    · calc (rg.radN xc 0)⁻¹ * (2 * (|Real.sin ϑ| * (rg.radN xc 0 * |g 0| * (2 / (N * l)))))
          = ((rg.radN xc 0)⁻¹ * rg.radN xc 0) * (4 * (|Real.sin ϑ| * |g 0| / (N * l))) := by ring
        _ ≤ 4 * (|Real.sin ϑ| * |g 0| / (N * l)) := by rw [inv_mul_cancel₀ hrc0.ne', one_mul]
  have hsize := hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 K ϑ (by omega)
  obtain ⟨bz, hbz⟩ : ∃ bz : ℝ, bz =
      Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 0 * (lam / (N * l)) ^ (K + 1)) := ⟨_, rfl⟩
  have hbz0 : 0 ≤ bz := by rw [hbz]; positivity
  have hD : ‖KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
      2 * bz := by
    rw [hbz] at hbz0 ⊢
    have := norm_apply_zero_le_of_cnormVOn rg xc hxc hbz0 hsize
    exact this
  have hsplit : KN Kop xc (Layer.packet N l X ϑ g) 0 =
      (KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0) +
        vKRing rg xc N (Layer.phiL l X) ϑ g K 0 := by abel
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add hD hvK)).trans ?_
  rw [hbz, pow_zero, mul_one]
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (ea + ez + 1) := pow_le_pow_right₀ hP1 (by omega)
  have hPa : (γ + CX) ^ (ea + 1) ≤ (γ + CX) ^ (ea + ez + 1) := pow_le_pow_right₀ hP1 (by omega)
  have hh : 0 ≤ hessSize X := by unfold hessSize; positivity
  exact layer_node_census_s_cyl_3_aux_jet_collect (8 / rg.r₀ * (2 * imax + 1) * Ca) Cz _ _ _ G0
    (|Real.sin ϑ| * |g 0|) N l lam (hessSize X) rg.r₀⁻¹ ((lam / (N * l)) ^ (K + 1))
    (by positivity) hCz (one_le_pow₀ hP1) hPa hPz hG0 (by positivity) hNl1 hlam0 hh
      (inv_pos.2 hr0).le (by positivity)

/-- Past a threshold in `N`, `(log N) ^ Crad N ^ (-2 + 9β/4) ≤ N ^ (-2β) ≤ R₀ / 2` and
`4 (N ^ (2β) (log N) ^ Cg)³ / N ≤ 1`. -/
private theorem layer_node_census_s_cyl_3_xP5_radius9 (β Crad R0 Cg : ℝ) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80)
    (hR0 : 0 < R0) :
    ∃ Nthr : ℝ, ∀ N : ℝ, Nthr ≤ N →
      Real.log N ^ Crad * N ^ (-2 + 9 / 4 * β) ≤ N ^ (-(2 * β)) ∧
      N ^ (-(2 * β)) ≤ R0 / 2 ∧ 4 * (N ^ (2 * β) * Real.log N ^ Cg) ^ (3 : ℕ) / N ≤ 1 := by
  obtain ⟨N₁, h₁⟩ := Layer.polylog_absorb 1 Crad (2 - 17 * β / 4) (by linarith)
  obtain ⟨N₂, h₂⟩ := Layer.polylog_absorb (2 / R0) 0 (2 * β) (by linarith)
  obtain ⟨N₃, h₃⟩ := Layer.polylog_absorb 4 (Cg * (3 : ℕ)) (1 - 6 * β) (by linarith)
  refine ⟨max (max N₁ N₂) (max N₃ 4), fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN4 : (4 : ℝ) ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : 0 < N := by linarith
  have hNone : 1 ≤ N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hNone
  have k1 := h₁ N hN1
  rw [one_mul] at k1
  have k2 := h₂ N hN2
  rw [Real.rpow_zero, mul_one] at k2
  have k3 := h₃ N hN3
  refine ⟨?_, ?_, ?_⟩
  · calc Real.log N ^ Crad * N ^ (-2 + 9 / 4 * β) ≤ N ^ (2 - 17 * β / 4) * N ^ (-2 + 9 / 4 * β) :=
          mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-(2 * β)) := by rw [← Real.rpow_add hN0]; congr 1; ring
  · have hpos : 0 < N ^ (2 * β) := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, inv_le_comm₀ hpos (by positivity)]
    calc (R0 / 2)⁻¹ = 2 / R0 := by rw [inv_div]
      _ ≤ N ^ (2 * β) := k2
  · have hpow3 : (N ^ (2 * β) * Real.log N ^ Cg) ^ (3 : ℕ) =
        N ^ (6 * β) * Real.log N ^ (Cg * (3 : ℕ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_mul_natCast hlog0]; congr 1; congr 1;
          push_cast; ring
    rw [hpow3]
    have h6 : 0 ≤ N ^ (6 * β) := Real.rpow_nonneg hN0.le _
    have hmain : 4 * (N ^ (6 * β) * Real.log N ^ (Cg * (3 : ℕ))) ≤ N := by
      calc 4 * (N ^ (6 * β) * Real.log N ^ (Cg * (3 : ℕ))) =
            N ^ (6 * β) * (4 * Real.log N ^ (Cg * (3 : ℕ))) := by ring
        _ ≤ N ^ (6 * β) * N ^ (1 - 6 * β) := mul_le_mul_of_nonneg_left k3 h6
        _ = N := by rw [← Real.rpow_add hN0]; norm_num
    rw [div_le_one hN0]
    exact hmain

set_option maxHeartbeats 800000 in
-- 623098 heartbeats: 40 `linarith`, 9 `omega`, 7 `norm_num`; 372-line proof, 45-line statement

/-- Node census clause (i): within `N ^ (-2 + 9β/4)` of the node, the layer velocity is at most
`C (log N) ^ C σ_next N ^ (-2 + 11β/4)`. -/
private theorem layer_node_census_s_cyl_3_xP5_clause_i9 (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀)
    (Cσ : ℝ) (hCσ : 1 ≤ Cσ)
    (hinst : ∃ Nthr C₁ C₃ : ℝ, ∃ e : ℕ, 0 ≤ C₁ ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l → ∀ d : ℝ, 0 ≤ d →
        d ≤ p.gammaStar * p.ell →
        DisplacedSiteJets g Kop (B.xc t) (R.X t) p.N l (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t)
          (p.N ^ (2 * p.β) * p.gauge Cg)
          (C₁ * (p.gammaStar + K'.CX) ^ e *
            (B.nu κ p.N * l * (C₃ * Real.log p.N ^ C₃ * envScale p R j t)))
          (C₁ * (p.gammaStar + K'.CX) ^ e)
          ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1)) d
          (2 * 2 + 4) (2 * 2 + 4 - 2 * 2 - 2))
    (hdiff : ∀ {xc : R2} {X : R2 → ℝ} {N : ℝ} {l : ℕ} {ϑ : ℝ} {f : R2 → ℝ}
      {lam Bj Bθ εK d : ℝ} {nω nv : ℕ},
      DisplacedSiteJets g Kop xc X N l ϑ f lam Bj Bθ εK d nω nv → 1 ≤ nv →
      ∀ δ : R2, ‖δ‖ ≤ d →
        ‖KN Kop xc (Layer.packet N l X ϑ f) δ - KN Kop xc (Layer.packet N l X ϑ f) 0‖ ≤
          2 * (Bj * (1 + (2 * N * l) * εK) * ‖δ‖))
    (hsv : ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ → ∀ t ∈ Icc B.tIn B.τ,
        ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤ C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^
          (-2 + 3 * p.β / 2))
    (hP2 : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const)
      (Nprev T : ℝ), RecipeHyp p R K Nprev Cg → AmpBound p R → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T →
      T ≤ B.τ → ∀ t ∈ Icc B.tIn B.τ,
        B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β) ≤
          Cσ * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2)) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
        ‖vLayer Kop Pr p R Nprev χ₀ t d‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 11 / 4 * p.β) := by
  classical
  obtain ⟨Crad, hCrad⟩ : ∃ c : ℝ, c = 0 := ⟨0, rfl⟩
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hCσ0 : 0 ≤ Cσ := by linarith
  obtain ⟨Ni, C₁, C₃, e, hC₁, hI⟩ := hinst
  obtain ⟨Ns, Cs, hS⟩ := hsv
  obtain ⟨Nr, hR⟩ := layer_node_census_s_cyl_3_xP5_radius9 β Crad g.R₀ Cg hβ0 hβ1 g.R₀_pos
  obtain ⟨Cχ, hCχ0, hCχ⟩ := layer_node_census_s_cyl_3_xP5_corr_d g hK χ₀ hχ
  obtain ⟨Nc, hc⟩ := corrector_small_N g Pr β Cg hCg 3
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Tβ : ℝ := (Mβ : ℝ) * ((2 : ℝ) ^ Mβ + 1) * 2 with hTβ
  have hTβ0 : 0 ≤ Tβ := by rw [hTβ]; positivity
  set Cd : ℝ := 4 * C₁ * 2 ^ e * 2 ^ Mβ * |C₃| with hCd
  have hCd0 : 0 ≤ Cd := by rw [hCd]; positivity
  set Ed : ℝ := Cg * e + |C₃| + Crad with hEd
  set Cfin : ℝ := |Cs| + Cσ * (Tβ * Cd + 2 * Cχ) + |Ed| + 1 with hCfin
  clear_value Mβ Tβ Cd Ed Cfin
  refine ⟨max (max Ni Ns) (max Nr Nc), Cfin, ?_⟩
  intro p hpβ hN κ B R K Nprev tv T δ hH hAmp hHab hΛ hT1 hT2 t ht d hd0
  have hd : ‖d‖ ≤ Real.log p.N ^ Crad * p.N ^ (-2 + 9 / 4 * p.β) := by
    rw [hCrad, Real.rpow_zero, one_mul]; exact hd0
  clear hCrad hd0
  have hNi : Ni ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNs : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNr : Nr ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNc : Nc ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hgauge : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hxc := hH.wf.node_ok t ht
  obtain ⟨hr1, hr3, hr4⟩ := hR p.N hNr
  rw [← hpβ] at hr1 hr3 hr4
  have hγ1 : 1 ≤ p.gammaStar := (hH.phase t ht).one_le_γ
  have hdℓ : ‖d‖ ≤ p.gammaStar * p.ell := by
    have : p.N ^ (-(2 * p.β)) ≤ p.gammaStar * p.ell := by
      unfold Layer.LayerParams.ell; exact le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hγ1
    exact hd.trans (hr1.trans this)
  have hdR : ‖d‖ ≤ g.R₀ / 2 := hd.trans (hr1.trans hr3)
  set X : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) with hXdef
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hgt : 0 ≤ R.growth t * p.thetaSeed := by
    unfold Layer.LayerParams.thetaSeed; exact mul_nonneg (hAmp t ht).1 (Real.rpow_nonneg hNpos.le _)
  have hX : 0 ≤ X := by rw [hXdef]; exact mul_nonneg hν hgt
  set r : ℝ := Real.log p.N ^ Crad * p.N ^ (-2 + 9 / 4 * p.β) with hr
  have hr0 : 0 ≤ r := by
    rw [hr]; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hNpos.le _)
  set Pl : ℝ := (p.gauge Cg) ^ e * Real.log p.N ^ |C₃| with hPl
  have hPl0 : 0 ≤ Pl := by
    rw [hPl]; exact mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  set b : ℝ := Cd * Pl * X * r with hb
  clear_value X r Pl b
  have hb0 : 0 ≤ b := by rw [hb]; exact mul_nonneg (mul_nonneg (mul_nonneg hCd0 hPl0) hX) hr0
  have hterm : ∀ j ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
      ∀ q : Fin 2,
      ‖KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t)) d -
        KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖ ≤ b := by
    intro j hj l hl q
    have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.mp hj; omega
    by_cases hl0 : l = 0
    · subst hl0
      have hz : (piece Pr p R Nprev (j + 1)).om.g 0 q t = fun _ ↦ 0 :=
        (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).2.2.2.2.2.1 q t
      rw [hz, KN_packet_zero hK,
          KN_packet_zero hK,
        sub_zero, norm_zero]
      exact hb0
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hJ := hI p hpβ hNi R K Nprev hH hAmp (j + 1) (by omega) hjM t ht l q hl1 ‖d‖
          (norm_nonneg _) hdℓ
      have hD := hdiff hJ (by norm_num) d le_rfl
      refine hD.trans ?_
      have hlL : (l : ℝ) ≤ 2 ^ Mβ := by
        have hL := (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).2.1
        have h1 : l ≤ (piece Pr p R Nprev (j + 1)).om.L := by have := Finset.mem_range.mp hl; omega
        have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (by omega)
        have : ((l : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast h1.trans hL
        linarith
      have hγCX0 : 0 ≤ p.gammaStar + K.CX := by linarith [(hH.phase t ht).CX_pos]
      have hγCX : (p.gammaStar + K.CX) ^ e ≤ (2 * p.gauge Cg) ^ e :=
        pow_le_pow_left₀ hγCX0 (by linarith [hH.gauge.gammaStar, hH.gauge.CX]) e
      have hesj : envScale p R (j + 1) t ≤ R.growth t * p.thetaSeed := by
        unfold envScale
        refine mul_le_of_le_one_right hgt (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        have hprod : 0 ≤ p.β * (((j + 1 : ℕ) : ℝ) - 1) := mul_nonneg p.β_pos.le (by linarith)
        linarith
      have hesj0 : 0 ≤ envScale p R (j + 1) t := by
        unfold envScale; exact mul_nonneg hgt (Real.rpow_nonneg hNpos.le _)
      have hlam0 : 0 ≤ p.N ^ (2 * p.β) * p.gauge Cg :=
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (by linarith)
      have hl0r : (0 : ℝ) ≤ l := by linarith
      have h2Nl : 0 ≤ 2 * p.N * l := mul_nonneg (mul_nonneg (by norm_num) hNpos.le) hl0r
      have hτ0 : 0 ≤ (2 * p.N * l) *
          ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1)) :=
        mul_nonneg h2Nl (mul_nonneg h2Nl
          (pow_nonneg (div_nonneg hlam0 (mul_nonneg hNpos.le (by linarith))) _))
      have hτ : (2 * p.N * l) *
          ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1)) ≤ 1 := by
        have hN0 : p.N ≠ 0 := hNpos.ne'
        have hl0' : (l : ℝ) ≠ 0 := by linarith
        have e1 : (2 * p.N * l) *
            ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1)) =
            4 * (p.N ^ (2 * p.β) * p.gauge Cg) ^ (3 : ℕ) / (p.N * l) := by cas
        rw [e1]
        have h4 : 0 ≤ 4 * (p.N ^ (2 * p.β) * p.gauge Cg) ^ (3 : ℕ) := by positivity
        calc 4 * (p.N ^ (2 * p.β) * p.gauge Cg) ^ (3 : ℕ) / (p.N * l)
            ≤ 4 * (p.N ^ (2 * p.β) * p.gauge Cg) ^ (3 : ℕ) / p.N :=
              div_le_div_of_nonneg_left h4 hNpos (le_mul_of_one_le_right hNpos.le hl1r)
          _ ≤ 1 := hr4
      obtain ⟨Bj, hBj⟩ : ∃ Bj : ℝ, Bj = C₁ * (p.gammaStar + K.CX) ^ e *
          (B.nu κ p.N * l * (C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t)) := ⟨_, rfl⟩
      rw [← hBj]
      by_cases hm : 0 ≤ C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t
      · have hBj0 : 0 ≤ Bj := by
          rw [hBj]; exact mul_nonneg (mul_nonneg hC₁ (pow_nonneg hγCX0 _))
              (mul_nonneg (mul_nonneg hν (by linarith)) hm)
        have hC3 : C₃ * Real.log p.N ^ C₃ ≤ |C₃| * Real.log p.N ^ |C₃| :=
          BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (le_abs_self _) (abs_nonneg _)) hlog
        have hm' : C₃ * Real.log p.N ^ C₃ * envScale p R (j + 1) t ≤
            |C₃| * Real.log p.N ^ |C₃| * (R.growth t * p.thetaSeed) :=
          (mul_le_mul_of_nonneg_right hC3 hesj0).trans
            (mul_le_mul_of_nonneg_left hesj
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)))
        have hBmaj : Bj ≤ C₁ * (2 * p.gauge Cg) ^ e *
            (B.nu κ p.N * 2 ^ Mβ * (|C₃| * Real.log p.N ^ |C₃| * (R.growth t * p.thetaSeed))) := by
          rw [hBj]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hγCX hC₁) ?_
              (mul_nonneg (mul_nonneg hν (by linarith)) hm)
            (mul_nonneg hC₁ (pow_nonneg (by linarith) _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlL hν) hm' hm (mul_nonneg hν (by positivity))
        have hstep :
            2 *
            (Bj * (1 + (2 * p.N * l) *
              ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1))) * ‖d‖)
            ≤ 2 * (Bj * 2 * r) := by
          have h1 : 1 + (2 * p.N * l) *
              ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1)) ≤ 2 := by
            linarith
          have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hBj0) hd (norm_nonneg _)
              (mul_nonneg hBj0 (by norm_num))
          linarith
        refine hstep.trans ?_
        have hfin : 2 * (Bj * 2 * r) ≤ 2 * ((C₁ * (2 * p.gauge Cg) ^ e *
            (B.nu κ p.N * 2 ^ Mβ * (|C₃| * Real.log p.N ^ |C₃| * (R.growth t * p.thetaSeed)))) * 2 *
              r) := by
          have :=
            mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hBmaj (by norm_num : (0 : ℝ) ≤ 2)) hr0
          linarith
        have hkey : 2 * ((C₁ * (2 * p.gauge Cg) ^ e *
            (B.nu κ p.N * 2 ^ Mβ * (|C₃| * Real.log p.N ^ |C₃| * (R.growth t * p.thetaSeed)))) *
              2 * r) = b := by
          simp only [hb, hCd, hPl, hXdef, mul_pow]; ring
        exact hfin.trans hkey.le
      · push Not at hm
        have hBjle : Bj ≤ 0 := by
          rw [hBj]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₁ (pow_nonneg hγCX0 _))
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν (by linarith)) hm.le)
        have h1 :
            0 ≤
            (1 + (2 * p.N * l) * ((2 * p.N * l) *
              ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1))) * ‖d‖ :=
          mul_nonneg (by linarith) (norm_nonneg _)
        have h2 :
            Bj *
            ((1 + (2 * p.N * l) * ((2 * p.N * l) *
              ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1))) * ‖d‖) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hBjle h1
        have h3 :
            2 *
            (Bj * (1 + (2 * p.N * l) *
              ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1))) * ‖d‖) =
            2 *
              (Bj *
                ((1 + (2 * p.N * l) * ((2 * p.N * l) *
                  ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (2 + 1))) * ‖d‖)) := by ring
        rw [h3]
        linarith
  have hsum : ‖velUpTo Kop Pr p R Nprev p.M t d - velUpTo Kop Pr p R Nprev p.M t 0‖ ≤ Tβ * b := by
    rw [velUpTo_eq_sum_packets g Kop hK Pr p R K Nprev Cg hH t ht d,
      velUpTo_eq_sum_packets g Kop hK Pr p R K Nprev Cg hH t ht 0,
        ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ j ∈ Finset.range p.M,
        ‖(∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
            KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (j + 1)).om.g l q t)) d) -
          (∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
            KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0)‖ ≤
          ((2 : ℝ) ^ Mβ + 1) * 2 * b := by
      intro j hj
      have hjM : j + 1 ≤ Mβ := by have := Finset.mem_range.mp hj; omega
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hq : ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
          ‖(∑ q : Fin 2, KN Kop (B.xc t)
              (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                ((piece Pr p R Nprev (j + 1)).om.g l q t)) d) -
            (∑ q : Fin 2, KN Kop (B.xc t)
              (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                ((piece Pr p R Nprev (j + 1)).om.g l q t))
                0)‖ ≤ 2 * b := by
        intro l hl
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ q : Fin 2, ‖KN Kop (B.xc t)
                (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                  ((piece Pr p R Nprev (j + 1)).om.g l q t)) d -
              KN Kop (B.xc t)
                (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                  ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖
            ≤ ∑ _q : Fin 2, b := Finset.sum_le_sum fun q _ ↦ hterm j hj l hl q
          _ = 2 * b := by simp [Finset.sum_const]
      calc ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
            ‖(∑ q : Fin 2, KN Kop (B.xc t)
              (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                ((piece Pr p R Nprev (j + 1)).om.g l q t)) d) -
              (∑ q : Fin 2, KN Kop (B.xc t)
              (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0)‖
          ≤ ∑ _l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), 2 * b :=
            Finset.sum_le_sum hq
        _ = (((piece Pr p R Nprev (j + 1)).om.L + 1 : ℕ) : ℝ) * (2 * b) := by norm_num
        _ ≤ ((2 : ℝ) ^ Mβ + 1) * (2 * b) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hL := (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).2.1
            have hpow : (2 : ℝ) ^ (j + 1) ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) hjM
            have : (((piece Pr p R Nprev (j + 1)).om.L : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
              exact_mod_cast hL
            push_cast; linarith
        _ = ((2 : ℝ) ^ Mβ + 1) * 2 * b := by ring
    calc ∑ j ∈ Finset.range p.M,
          ‖(∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
            KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (j + 1)).om.g l q t)) d) -
          (∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
            KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0)‖
        ≤ ∑ _j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * b := Finset.sum_le_sum hinner
      _ = (p.M : ℝ) * (((2 : ℝ) ^ Mβ + 1) * 2 * b) := by simp [Finset.sum_const, Finset.card_range]
      _ = Tβ * b := by rw [hM, hTβ]; ring
  have hcorr : ‖corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t d - corrCoeffN Pr p R Nprev t •
      corrVelR Kop B χ₀ t 0‖
      ≤ 2 * Cχ * X * p.N ^ (-2 + 9 / 4 * p.β) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hcc := (hc p hpβ hNc R K Nprev hH hAmp t ht).1
    rw [← hXdef] at hcc
    have hv : ‖corrVelR Kop B χ₀ t d - corrVelR Kop B χ₀ t 0‖ ≤ 2 * Cχ := by
      refine (norm_sub_le _ _).trans ?_
      unfold corrVelR velFormRing
      have h1 := hCχ (B.xc t) hxc d hdR
      have h2 := hCχ (B.xc t) hxc 0 (by simp; linarith [g.R₀_pos])
      linarith
    have h3 : p.N ^ (-((3 : ℕ) : ℝ)) ≤ p.N ^ (-2 + 9 / 4 * p.β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [p.β_pos])
    calc |corrCoeffN Pr p R Nprev t| * ‖corrVelR Kop B χ₀ t d - corrVelR Kop B χ₀ t 0‖
        ≤ (X * p.N ^ (-((3 : ℕ) : ℝ))) * (2 * Cχ) := mul_le_mul hcc hv (norm_nonneg _)
            (mul_nonneg hX (Real.rpow_nonneg hNpos.le _))
      _ ≤ (X * p.N ^ (-2 + 9 / 4 * p.β)) * (2 * Cχ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hX) (by linarith)
      _ = 2 * Cχ * X * p.N ^ (-2 + 9 / 4 * p.β) := by ring
  have hsd := vLayer_eq g Kop hK Pr p R K Nprev Cg χ₀ hχ hH t ht d
  have hs0 := vLayer_eq g Kop hK Pr p R K Nprev Cg χ₀ hχ hH t ht 0
  have hv0 := hS p hpβ hNs R K Nprev tv T δ hH hAmp hHab hΛ hT1 hT2 t ht
  have htail := hP2 p R K Nprev T hH hAmp hΛ hT1 hT2 t ht
  set σ : ℝ := sigmaNext κ Pr p R Nprev T with hσdef
  clear_value σ
  have hσ0 : 0 ≤ σ := by rw [hσdef]; unfold sigmaNext; exact Real.sqrt_nonneg _
  have hNa : 0 ≤ p.N ^ (-2 + 11 / 4 * p.β) := Real.rpow_nonneg hNpos.le _
  have hXσ : X * p.N ^ (-2 + 9 / 4 * p.β) ≤ Cσ * σ * p.N ^ (-2 + 11 / 4 * p.β) := by
    have e1 : p.N ^ (-2 + 9 / 4 * p.β) = p.N ^ (-2 + p.β) * p.N ^ (5 * p.β / 4) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have e2 : p.N ^ (-2 + 11 / 4 * p.β) = p.N ^ (-2 + 3 * p.β / 2) * p.N ^ (5 * p.β / 4) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [e1, e2, ← mul_assoc, ← mul_assoc]
    rw [hXdef]
    exact mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hNpos.le _)
  have hdisp : ‖vLayer Kop Pr p R Nprev χ₀ t d - vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤
      (Tβ * Cd * Pl * Real.log p.N ^ Crad + 2 * Cχ) * (Cσ * σ * p.N ^ (-2 + 11 / 4 * p.β)) := by
    rw [hsd, hs0]
    have e : velUpTo Kop Pr p R Nprev p.M t d + corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t d -
        (velUpTo Kop Pr p R Nprev p.M t 0 + corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t 0) =
        (velUpTo Kop Pr p R Nprev p.M t d - velUpTo Kop Pr p R Nprev p.M t 0) +
        (corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t d - corrCoeffN Pr p R Nprev t •
          corrVelR Kop B χ₀ t 0) := by
      grind
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hb' : Tβ * b = Tβ * Cd * Pl * Real.log p.N ^ Crad * (X * p.N ^ (-2 + 9 / 4 * p.β)) := by
      rw [hb, hr]; ring
    have hcoef1 : 0 ≤ Tβ * Cd * Pl * Real.log p.N ^ Crad :=
      mul_nonneg (mul_nonneg (mul_nonneg hTβ0 hCd0) hPl0) (Real.rpow_nonneg (by linarith) _)
    calc ‖velUpTo Kop Pr p R Nprev p.M t d - velUpTo Kop Pr p R Nprev p.M t 0‖ +
          ‖corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t d - corrCoeffN Pr p R Nprev t •
            corrVelR Kop B χ₀ t 0‖
        ≤ Tβ * b + 2 * Cχ * X * p.N ^ (-2 + 9 / 4 * p.β) := add_le_add hsum hcorr
      _ = (Tβ * Cd * Pl * Real.log p.N ^ Crad + 2 * Cχ) * (X * p.N ^ (-2 + 9 / 4 * p.β)) := by
        rw [hb']; ring
      _ ≤ (Tβ * Cd * Pl * Real.log p.N ^ Crad + 2 * Cχ) * (Cσ * σ * p.N ^ (-2 + 11 / 4 * p.β)) :=
          mul_le_mul_of_nonneg_left hXσ (add_nonneg hcoef1 (by linarith))
  have hnode : ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤
      |Cs| * Real.log p.N ^ |Cs| * (σ * p.N ^ (-2 + 11 / 4 * p.β)) := by
    refine hv0.trans ?_
    have hmono : Cs * Real.log p.N ^ Cs ≤ |Cs| * Real.log p.N ^ |Cs| :=
      BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (le_abs_self _) (abs_nonneg _)) hlog
    have hexp : p.N ^ (-2 + 3 * p.β / 2) ≤ p.N ^ (-2 + 11 / 4 * p.β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
    calc Cs * Real.log p.N ^ Cs * σ * p.N ^ (-2 + 3 * p.β / 2)
        = Cs * Real.log p.N ^ Cs * (σ * p.N ^ (-2 + 3 * p.β / 2)) := by ring
      _ ≤ |Cs| * Real.log p.N ^ |Cs| * (σ * p.N ^ (-2 + 3 * p.β / 2)) :=
          mul_le_mul_of_nonneg_right hmono (mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _))
      _ ≤ |Cs| * Real.log p.N ^ |Cs| * (σ * p.N ^ (-2 + 11 / 4 * p.β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hσ0)
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
  have hPlE : Pl * Real.log p.N ^ Crad = Real.log p.N ^ Ed := by
    rw [hPl, hEd]; unfold Layer.LayerParams.gauge
    rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith),
        Real.rpow_mul_natCast (by linarith)]
  have hL : ∀ x : ℝ, x ≤ Cfin → Real.log p.N ^ x ≤ Real.log p.N ^ Cfin :=
    fun x hx ↦ Real.rpow_le_rpow_of_exponent_le hlog hx
  have hCfin_ge : |Cs| ≤ Cfin ∧ |Ed| ≤ Cfin ∧ (0 : ℝ) ≤ Cfin ∧
      |Cs| + Cσ * (Tβ * Cd + 2 * Cχ) ≤ Cfin := by
    have h1 : 0 ≤ Cσ * (Tβ * Cd + 2 * Cχ) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hCfin] <;> linarith [abs_nonneg Cs, abs_nonneg Ed]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hCfin_ge
  have hLCf : 0 ≤ Real.log p.N ^ Cfin := Real.rpow_nonneg (by linarith) _
  have htot : |Cs| * Real.log p.N ^ |Cs| + Cσ * (Tβ * Cd * Pl * Real.log p.N ^ Crad + 2 * Cχ) ≤
      Cfin * Real.log p.N ^ Cfin := by
    have a1 : |Cs| * Real.log p.N ^ |Cs| ≤ |Cs| * Real.log p.N ^ Cfin :=
      mul_le_mul_of_nonneg_left (hL _ hc1) (abs_nonneg _)
    have a2 : Tβ * Cd * Pl * Real.log p.N ^ Crad ≤ Tβ * Cd * Real.log p.N ^ Cfin := by
      rw [mul_assoc (Tβ * Cd), hPlE]
      exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self Ed)).trans (hL _ hc2))
        (mul_nonneg hTβ0 hCd0)
    have a3 : 2 * Cχ ≤ 2 * Cχ * Real.log p.N ^ Cfin :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hlog hc3)
    have a4 : (|Cs| + Cσ * (Tβ * Cd + 2 * Cχ)) * Real.log p.N ^ Cfin ≤ Cfin * Real.log p.N ^ Cfin :=
      mul_le_mul_of_nonneg_right hc4 hLCf
    have a2' : Cσ * (Tβ * Cd * Pl * Real.log p.N ^ Crad) ≤ Cσ * (Tβ * Cd * Real.log p.N ^ Cfin) :=
      mul_le_mul_of_nonneg_left a2 hCσ0
    have a3' : Cσ * (2 * Cχ) ≤ Cσ * (2 * Cχ * Real.log p.N ^ Cfin) :=
      mul_le_mul_of_nonneg_left a3 hCσ0
    nlinarith [a1, a2', a3', a4, hLCf, hCσ0]
  calc ‖vLayer Kop Pr p R Nprev χ₀ t d‖
      ≤ ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ + ‖vLayer Kop Pr p R Nprev χ₀ t d -
        vLayer Kop Pr p R Nprev χ₀ t 0‖ := by
        have := norm_add_le (vLayer Kop Pr p R Nprev χ₀ t 0) (vLayer Kop Pr p R Nprev χ₀ t d -
            vLayer Kop Pr p R Nprev χ₀ t 0)
        rwa [add_sub_cancel] at this
    _ ≤ |Cs| * Real.log p.N ^ |Cs| * (σ * p.N ^ (-2 + 11 / 4 * p.β)) +
          (Tβ * Cd * Pl * Real.log p.N ^ Crad + 2 * Cχ) * (Cσ * σ * p.N ^ (-2 + 11 / 4 * p.β)) :=
            add_le_add hnode hdisp
    _ = (|Cs| * Real.log p.N ^ |Cs| + Cσ * (Tβ * Cd * Pl * Real.log p.N ^ Crad + 2 * Cχ)) *
          (σ * p.N ^ (-2 + 11 / 4 * p.β)) := by ring
    _ ≤ Cfin * Real.log p.N ^ Cfin * (σ * p.N ^ (-2 + 11 / 4 * p.β)) :=
        mul_le_mul_of_nonneg_right htot (mul_nonneg hσ0 hNa)
    _ = Cfin * Real.log p.N ^ Cfin * σ * p.N ^ (-2 + 11 / 4 * p.β) := by ring

/-- Clause (i) of the node census in the form used by the stage output. -/
theorem layer_node_census_s_cyl_3_aux_glue_i9 (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
        ‖vLayer Kop Pr p R Nprev χ₀ t d‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 11 / 4 * p.β) := by
  have hP2 : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const)
      (Nprev T : ℝ), RecipeHyp p R K Nprev Cg → AmpBound p R → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T →
      T ≤ B.τ → ∀ t ∈ Icc B.tIn B.τ,
        B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β) ≤
          96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2) :=
    fun p κ B R K Nprev T hH hA hΛ hT1 hT2 ↦
      nu_growth_le_sigmaNext Pr p R K Nprev Cg T hH hA hΛ hT1 hT2
  have hsv := norm_vLayer_zero_le g Kop hK Pr β Cg hCg χ₀ hχ 96 (by norm_num)
    (fun imax ↦ by
      obtain ⟨C, hC, e', h⟩ := layer_node_census_s_cyl_3_aux_jet g Kop hK imax
      exact ⟨C, hC, e', fun xc hxc X M γ CX ℓ' hph N hN l hl f G0 lam hE K hK2 ϑ ↦
        h xc hxc X M γ CX ℓ' hph N hN l hl f G0 lam hE K (by omega) ϑ⟩)
    (norm_KN_main_packet_zero_le g Kop hK Pr β Cg hCg) hP2
    (fun p κ B R Nprev l q h t x ↦ layer_node_census_s_cyl_3_aux_off Pr p R Nprev l q h t x)
  exact layer_node_census_s_cyl_3_xP5_clause_i9 g Kop hK Pr β Cg hCg χ₀ hχ 96 (by norm_num)
    (layer_node_census_s_cyl_3_aux_inst g Kop hK Pr β Cg hCg 2)
    (fun hJ hnv δ hδ ↦ layer_node_census_s_cyl_3_aux_packet_disp_diff hJ hnv δ hδ) hsv hP2

end EulerBlowup.Ring.Layer
