/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.RecipeRegPieces
import EulerBlowup.Layer.Velocity.Node

public import EulerBlowup.Layer.Recipe.NodeColumn
import CAS.CEGA
public import EulerBlowup.Layer.Velocity.Bounds

/-!
# Row G4 at the node

Row G4 at the node is at most the background swirl gradient at the node times the beyond-frozen
velocity coefficients `wSRing`, `wCRing` (`node_column_ring_s_asm_3_aux_G4red`). These
coefficients split into the parallel parts minus their frozen value plus the perpendicular parts
(`node_column_ring_s_asm_3_aux_wsplit`), and they are at most
`C (log N) ^ C θ_seed growth N ^ (-1 + β)` for the first piece, whose envelope is flat at the node
(`node_column_ring_s_pot_1_aux_G4one`), and for the pieces `2 ≤ j ≤ M`
(`node_column_ring_s_asm_3_aux_G4ge2`). So row G4 of every piece obeys this bound at the node
(`node_column_ring_s_asm_3_aux_rowG4`).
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

/-- `requad q a b s - requad q c 0 s = requad q (a - c) b s`. -/
theorem node_column_ring_s_asm_3_aux_requad_sub (q s : Fin 2) (a b c : ℝ) :
    Layer.requad q a b s - Layer.requad q c 0 s = Layer.requad q (a - c) b s := by
  fin_cases q <;> fin_cases s <;> simp [Layer.requad]

/-- `|requad q a b s| ≤ |a| + |b|`. -/
private theorem node_column_ring_s_asm_3_aux_requad_abs (q s : Fin 2) (a b : ℝ) :
    |Layer.requad q a b s| ≤ |a| + |b| := by
  fin_cases q <;> fin_cases s <;> simp [Layer.requad, abs_nonneg]

/-- Row G4 at the node is at most the background swirl gradient at the node times the sizes of the
beyond-frozen velocity coefficients `wSRing`, `wCRing` at the node. -/
private theorem node_column_ring_s_asm_3_aux_G4red {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2) (t : ℝ) :
    |(Def46r.FtG_frozen B R N Z j).g l s t 0| ≤
        (|Layer.Background.G B.toBackground t 0| + |Layer.Background.G B.toBackground t 1|) *
      ∑ q : Fin 2, (‖wSRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0‖ +
        ‖wCRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0‖) := by
  have hxi : R.xi N t = N • Layer.gradV (R.X t) 0 := by
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt t)
    have hpd : ∀ i : Fin 2, pd i (R.X t) 0 = R.xiN t i := by
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
    have hg : Layer.gradV (R.X t) 0 = R.xiN t := by
      rw [BoussinesqBlowup.eq_smul_e_add_smul_e (R.xiN t)]
      unfold Layer.gradV
      rw [hpd 0, hpd 1]
    rw [hg]; rfl
  set S : ℝ := ∑ q : Fin 2, (‖wSRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0‖ +
        ‖wCRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0‖) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw : ∀ m : Fin 2, |(wMpres g B.xc M R.X N (R.xi N) (Z j).om m).g l s t 0| ≤ S := by
    intro m
    unfold wMpres
    simp only [Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.neg, vMpres, Layer.uFrPres]
    by_cases hl : l ≤ (Z j).om.L
    · simp only [hl, ite_true]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hS]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [← sub_eq_add_neg, node_column_ring_s_asm_3_aux_requad_sub]
      refine (node_column_ring_s_asm_3_aux_requad_abs _ _ _ _).trans (add_le_add ?_ ?_)
      · have hcomp : (vSRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0) m -
            (Z j).om.g l q t 0 * Layer.perp ((l : ℝ) • R.xi N t) m / ‖(l : ℝ) • R.xi N t‖ ^ 2 =
            (wSRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0) m := by
          unfold wSRing
          rw [hxi]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hcomp]
        exact abs_apply_le_norm _ _
      · exact abs_apply_le_norm _ _
    · simp only [hl, ite_false]
      simp [hS0]
  unfold Def46r.FtG_frozen
  simp only [Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun]
  have hL : (wMpres g B.xc M R.X N (R.xi N) (Z j).om 0).L =
      (wMpres g B.xc M R.X N (R.xi N) (Z j).om 1).L := by
    rfl
  by_cases hl' : l ≤ (wMpres g B.xc M R.X N (R.xi N) (Z j).om 0).L
  · have hl'' : l ≤ (wMpres g B.xc M R.X N (R.xi N) (Z j).om 1).L := hL ▸ hl'
    simp only [hl', hl'', ite_true]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hw 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hw 1) (abs_nonneg _))
  · have hl'' : ¬ l ≤ (wMpres g B.xc M R.X N (R.xi N) (Z j).om 1).L := hL ▸ hl'
    simp only [hl', hl'', ite_false, add_zero, abs_zero]
    positivity

/-- At the node the parallel velocity parts minus their frozen value are at most
`2 r⁻¹ N l K c 4 (2 γ + CX)`, from bounds `c` on the tail amplitude terms. -/
private theorem node_column_ring_s_asm_3_aux_wpar (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ)
    (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ)
    (hl : 1 ≤ l) (g : R2 → ℝ)
    (K : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hk : ∀ k, 1 ≤ k → k ≤ K → |(aRing rg xc N (Layer.phiL l X) g k 0).re| ≤ c ∧
      |(aRing rg xc N (Layer.phiL l X) g k 0).im| ≤ c) :
    ‖vParSRing rg xc N l X g K 0 -
        (g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) •
          Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))‖ +
      ‖vParCRing rg xc N l X g K 0‖ ≤
      2 * ((rg.radN xc 0)⁻¹ * (N * l) * (K * c) * (4 * (2 * γ + CX))) := by
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hr : 0 < rg.radN xc 0 :=
    radN_pos_of_mem_ball rg xc hxc 0 (Metric.mem_ball_self rg.R₀_pos)
  obtain ⟨-, hXb, -, hgs⟩ := phaseRegimeRing_bounds rg X M γ CX ℓ' h
  have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.mem_ball_self (by linarith [h.ℓ'_pos])
  have hgs0 : 1 / 9 ≤ Layer.gradSq X 0 := hgs 0 h0ball
  have hpd : ∀ i : Fin 2, |pd i X 0| ≤ 2 * γ + CX := fun i ↦ hXb [i] (by simp) 0 h0ball
  have hPG : ‖perpGrad X 0‖ ≤ 4 * (2 * γ + CX) := by
    refine (BoussinesqBlowup.norm_le_abs_add_abs _).trans ?_
    have h0 := node_column_ring_s_cyl_1_aux_perp X 0
    have h1 := node_column_ring_s_cyl_1_aux_perp X 1
    linarith [hpd 0, hpd 1, abs_nonneg (pd 0 X 0), abs_nonneg (pd 1 X 0)]
  set Tre : ℝ := ∑ k ∈ Finset.range K, (aRing rg xc N (Layer.phiL l X) g (k + 1) 0).re with hTre
  set Tim : ℝ := ∑ k ∈ Finset.range K, (aRing rg xc N (Layer.phiL l X) g (k + 1) 0).im with hTim
  have hTre_le : |Tre| ≤ K * c := by
    rw [hTre]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range K, |(aRing rg xc N (Layer.phiL l X) g (k + 1) 0).re| ≤
          ∑ _ ∈ Finset.range K, c :=
          Finset.sum_le_sum fun k hkm ↦
            (hk (k + 1) (by omega) (by have := Finset.mem_range.1 hkm; omega)).1
      _ = K * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hTim_le : |Tim| ≤ K * c := by
    rw [hTim]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range K, |(aRing rg xc N (Layer.phiL l X) g (k + 1) 0).im| ≤
          ∑ _ ∈ Finset.range K, c :=
          Finset.sum_le_sum fun k hkm ↦
            (hk (k + 1) (by omega) (by have := Finset.mem_range.1 hkm; omega)).2
      _ = K * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hφl : Layer.gradSq (Layer.phiL l X) 0 = (l : ℝ) ^ 2 * Layer.gradSq X 0 := by
    have hXd : Differentiable ℝ X :=
      (contDiff_of_phaseHypRing _ _ _ _ _ h.hx).differentiable (by simp)
    have hpdφ : ∀ i, pd i (Layer.phiL l X) 0 = (l : ℝ) * pd i X 0 := by
      intro i
      change fderiv ℝ (fun y ↦ (l : ℝ) * X y) 0 (e i) = _
      rw [fderiv_const_mul (hXd 0)]; rfl
    unfold Layer.gradSq; rw [hpdφ 0, hpdφ 1]; ring
  have ha0 : aRing rg xc N (Layer.phiL l X) g 0 0 =
      (((rg.radN xc 0 * g 0) / (N ^ 2 * ((l : ℝ) ^ 2 * Layer.gradSq X 0)) : ℝ) : ℂ) := by
    change ((rg.radN xc 0 * g 0 : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ) = _
    rw [hφl, ← Complex.ofReal_div]
  have hAre : (ARing rg xc N (Layer.phiL l X) g K 0).re =
      rg.radN xc 0 * g 0 / (N ^ 2 * ((l : ℝ) ^ 2 * Layer.gradSq X 0)) + Tre := by
    unfold ARing
    rw [Finset.sum_range_succ', Complex.add_re, ha0, Complex.ofReal_re,
        Complex.re_sum, hTre, add_comm]
  have hAim : (ARing rg xc N (Layer.phiL l X) g K 0).im = Tim := by
    unfold ARing
    rw [Finset.sum_range_succ', Complex.add_im, ha0, Complex.ofReal_im,
        Complex.im_sum, hTim, add_zero]
  have hnormη : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 = (l : ℝ) ^ 2 * N ^ 2 * Layer.gradSq X 0 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0]
    have hgv : ‖Layer.gradV X 0‖ ^ 2 = Layer.gradSq X 0 := by
      unfold Layer.gradV Layer.gradSq
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [Fin.sum_univ_two, e]
    rw [mul_pow, mul_pow, hgv]; ring
  have hperpη : Layer.perp ((l : ℝ) • (N • Layer.gradV X 0)) = ((l : ℝ) * N) • perpGrad X 0 := by
    unfold Layer.perp perpGrad Layer.gradV
    ext i
    fin_cases i <;> simp [e] <;> ring
  have hdiff : vParSRing rg xc N l X g K 0 -
      (g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) • Layer.perp ((l : ℝ) • (N • Layer.gradV X 0)) =
      ((rg.radN xc 0)⁻¹ * (N * l * Tre)) • perpGrad X 0 := by
    rw [node_column_ring_s_cyl_1_aux_parS0, hAre, hnormη, hperpη, smul_smul, ← sub_smul]
    congr 1
    field_simp
    ring
  have hC : vParCRing rg xc N l X g K 0 = ((rg.radN xc 0)⁻¹ * (N * l * Tim)) • perpGrad X 0 := by
    rw [node_column_ring_s_cyl_1_aux_parC0, hAim]
  rw [hdiff, hC, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hrinv : 0 < (rg.radN xc 0)⁻¹ := inv_pos.2 hr
  have habs1 : |(rg.radN xc 0)⁻¹ * (N * l * Tre)| ≤ (rg.radN xc 0)⁻¹ * (N * l) * (K * c) := by
    rw [abs_mul, abs_of_pos hrinv, abs_mul, abs_of_pos (mul_pos hN0 hl0), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hTre_le (by positivity)
  have habs2 : |(rg.radN xc 0)⁻¹ * (N * l * Tim)| ≤ (rg.radN xc 0)⁻¹ * (N * l) * (K * c) := by
    rw [abs_mul, abs_of_pos hrinv, abs_mul, abs_of_pos (mul_pos hN0 hl0), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hTim_le (by positivity)
  have hQ0 : 0 ≤ (rg.radN xc 0)⁻¹ * (N * l) * (K * c) := by positivity
  calc |(rg.radN xc 0)⁻¹ * (N * l * Tre)| * ‖perpGrad X 0‖ + |(rg.radN xc 0)⁻¹ *
        (N * l * Tim)| * ‖perpGrad X 0‖
      ≤ (rg.radN xc 0)⁻¹ * (N * l) * (K * c) * (4 * (2 * γ + CX)) +
        (rg.radN xc 0)⁻¹ * (N * l) * (K * c) * (4 * (2 * γ + CX)) :=
        add_le_add (mul_le_mul habs1 hPG (norm_nonneg _) hQ0)
          (mul_le_mul habs2 hPG (norm_nonneg _) hQ0)
    _ = 2 * ((rg.radN xc 0)⁻¹ * (N * l) * (K * c) * (4 * (2 * γ + CX))) := by ring

/-- The beyond-frozen velocity coefficients at the node split into the parallel parts minus the
frozen value plus the perpendicular parts. -/
private theorem node_column_ring_s_asm_3_aux_wsplit (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (g : R2 → ℝ)
    (K : ℕ) :
    ‖wSRing rg xc N l X g K 0‖ + ‖wCRing rg xc N l X g K 0‖ ≤
      (‖vParSRing rg xc N l X g K 0 -
          (g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) •
            Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))‖ +
        ‖vParCRing rg xc N l X g K 0‖) +
      ∑ m : Fin 2, (|vPerpSRing rg xc N l X g K 0 m| + |vPerpCRing rg xc N l X g K 0 m|) := by
  have hS : wSRing rg xc N l X g K 0 = (vParSRing rg xc N l X g K 0 -
      (g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) •
        Layer.perp ((l : ℝ) • (N • Layer.gradV X 0))) +
      vPerpSRing rg xc N l X g K 0 := by
    unfold wSRing vSRing; abel
  have hCq : wCRing rg xc N l X g K 0 = vParCRing rg xc N l X g K 0 +
      vPerpCRing rg xc N l X g K 0 := rfl
  rw [hS, hCq]
  have h1 := norm_add_le (vParSRing rg xc N l X g K 0 -
      (g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) • Layer.perp ((l : ℝ) • (N • Layer.gradV X 0)))
        (vPerpSRing rg xc N l X g K 0)
  have h2 := norm_add_le (vParCRing rg xc N l X g K 0) (vPerpCRing rg xc N l X g K 0)
  have h3 := BoussinesqBlowup.norm_le_abs_add_abs (vPerpSRing rg xc N l X g K 0)
  have h4 := BoussinesqBlowup.norm_le_abs_add_abs (vPerpCRing rg xc N l X g K 0)
  simp only [Fin.sum_univ_two]
  linarith

/-- For `j ≥ 2`, `envScale j = envScale (j - 1) N ^ (-β)`. -/
private theorem node_column_ring_s_asm_3_aux_envScale_succ (p : Layer.LayerParams) {κ : ℝ} {M : ℕ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ M B) (j : ℕ) (hj : 2 ≤ j) (t : ℝ) :
    envScale p R j t = envScale p R (j - 1) t * p.N ^ (-p.β) := by
  have hNpos : 0 < p.N := p.N_pos
  unfold envScale
  have hcast : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast]
  have hmul : p.N ^ (-(p.β * ((j : ℝ) - 1 - 1))) * p.N ^ (-p.β) =
      p.N ^ (-(p.β * ((j : ℝ) - 1))) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  rw [mul_assoc (R.growth t * p.thetaSeed), hmul]

/-- Pieces `j ≥ 2` and their first derivatives are at most
`ν l Cw (log N) ^ Cw envScale (j - 1) N ^ (-2β)`, with an extra `N ^ (2β)` for the derivatives. -/
private theorem node_column_ring_s_asm_3_aux_env2 (rg : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (hβ : 0 < β) (imax : ℕ) :
    ∃ Nthr Cw : ℝ, 0 ≤ Cw ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        EnvHypRing rg ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
          (B.nu κ p.N * l * (Cw * Real.log p.N ^ Cw * envScale p R (j - 1) t * p.N ^ (-(2 * p.β))))
          (p.N ^ (5 / 2 * p.β)) (p.N * l) imax ∧
        (∀ x, |(piece Pr p R Nprev j).om.g l q t x| ≤
          B.nu κ p.N * l * (Cw * Real.log p.N ^ Cw * envScale p R (j - 1) t * p.N ^ (-(2 * p.β)))) ∧
        (∀ x (i : Fin 2), |pd i ((piece Pr p R Nprev j).om.g l q t) x| ≤
          B.nu κ p.N * l * (Cw * Real.log p.N ^ Cw * envScale p R (j - 1) t * p.N ^ (-(2 * p.β))) *
            p.N ^ (2 * p.β)) := by
  classical
  obtain ⟨Nenv, henv⟩ := envBound_recipe_ring rg Pr β Cg hCg
  choose C hC using henv
  obtain ⟨N470, h470⟩ := cnorm_recipe_piece_le_prev_envScale_ring rg Pr β Cg hCg
  have h0 : ∀ j, 2 ≤ j → ∃ C0 : ℝ, _ := fun j hj ↦ h470 0 j zero_le_one hj
  have h1 : ∀ j, 2 ≤ j → ∃ C1 : ℝ, _ := fun j hj ↦ h470 1 j le_rfl hj
  choose D0 hD0 using h0
  choose D1 hD1 using h1
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb 1 Cg (5 / 2 * β) (by linarith)
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cu : ℝ := ∑ j ∈ Finset.range (Mβ + 2), ∑ m ∈ Finset.range (imax + 1),
    (if h : 1 ≤ j then max (C m j h) 0 else 0) with hCu
  set Cv : ℝ := ∑ j ∈ Finset.range (Mβ + 2),
      (if h : 2 ≤ j then max (D0 j h) 0 + max (D1 j h) 0 else 0) with hCv
  have hterm0 : ∀ j m, 0 ≤ (if h : 1 ≤ j then max (C m j h) 0 else 0) := fun j m ↦ by grind
  have htermv : ∀ j, 0 ≤ (if h : 2 ≤ j then max (D0 j h) 0 + max (D1 j h) 0 else 0) := fun j ↦ by
    grind
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hterm0 j m
  have hCv0 : 0 ≤ Cv := Finset.sum_nonneg fun j _ ↦ htermv j
  have hCjm : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 2) → ∀ m ∈ Finset.range (imax + 1),
      max (C m j h) 0 ≤ Cu := by
    intro j h hj m hm
    have h1 := Finset.single_le_sum (f := fun m' ↦ if h : 1 ≤ j then max (C m' j h) 0 else 0)
      (fun m' _ ↦ hterm0 j m') hm
    have h2 := Finset.single_le_sum
      (f := fun j' ↦ ∑ m' ∈ Finset.range (imax + 1), (if h : 1 ≤ j' then max (C m' j' h) 0 else 0))
      (fun j' _ ↦ Finset.sum_nonneg fun m' _ ↦ hterm0 j' m') hj
    simp only [h, ↓reduceDIte] at h1 h2
    exact h1.trans h2
  have hDj : ∀ j (h : 2 ≤ j), j ∈ Finset.range (Mβ + 2) → max (D0 j h) 0 ≤ Cv ∧
      max (D1 j h) 0 ≤ Cv := by
    intro j h hj
    have h2 := Finset.single_le_sum (f := fun j' ↦
        (if h : 2 ≤ j' then max (D0 j' h) 0 + max (D1 j' h) 0 else 0))
      (fun j' _ ↦ htermv j') hj
    simp only [h, ↓reduceDIte] at h2
    exact ⟨le_trans (le_add_of_nonneg_right (le_max_right _ _)) h2,
        le_trans (le_add_of_nonneg_left (le_max_right _ _)) h2⟩
  clear_value Cu Cv
  set Cw : ℝ := Cu + Cv with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  refine ⟨max (max Nenv N470) NA, Cw, hCw0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht j hj hjM l hl q
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hNenv, hN470⟩, hNA'⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hph := hH.phase t ht
  obtain ⟨-, ⟨hs, -⟩, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j (by omega) t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hes0 : ∀ i, 0 ≤ envScale p R i t := fun i ↦ mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hmemj : j ∈ Finset.range (Mβ + 2) := Finset.mem_range.2 (by omega)
  have hN2β0 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  set A : ℝ := Cw * Real.log p.N ^ Cw * envScale p R (j - 1) t * p.N ^ (-(2 * p.β)) with hAdef
  have hA0 : 0 ≤ A := by
    rw [hAdef]; exact mul_nonneg
        (mul_nonneg (mul_nonneg hCw0 (Real.rpow_nonneg hlog0 _)) (hes0 _)) hN2β0
  have hCuw : Cu * Real.log p.N ^ Cu ≤ Cw * Real.log p.N ^ Cw :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (by rw [max_eq_left hCu0, hCw]; linarith) hlog
  have hCvw : Cv * Real.log p.N ^ Cv ≤ Cw * Real.log p.N ^ Cw :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (by rw [max_eq_left hCv0, hCw]; linarith) hlog
  have h470_0 := (hD0 j hj p hpβ hN470 R K Nprev hH hA (by omega) t ht l q).2
  have h470_1 := (hD1 j hj p hpβ hN470 R K Nprev hH hA (by omega) t ht l q).2
  have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; simp
  have hlam1 : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; simp
  rw [hlam0, mul_one] at h470_0
  rw [hlam1] at h470_1
  have hD0le : D0 j hj * Real.log p.N ^ D0 j hj ≤ Cw * Real.log p.N ^ Cw :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (hDj j hj hmemj).1 hlog).trans hCvw
  have hD1le : D1 j hj * Real.log p.N ^ D1 j hj ≤ Cw * Real.log p.N ^ Cw :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (hDj j hj hmemj).2 hlog).trans hCvw
  have hb0 : Analysis.cnorm 0 ((piece Pr p R Nprev j).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l * A) := by
    refine h470_0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hAdef]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hnu hl0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD0le (hes0 _)) hN2β0
  have hb1 : Analysis.cnorm 1 ((piece Pr p R Nprev j).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l * A * p.N ^ (2 * p.β)) := by
    refine h470_1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hAdef]
    have : D1 j hj * Real.log p.N ^ D1 j hj * envScale p R (j - 1) t * p.N ^ (2 * p.β) *
        p.N ^ (-(2 * p.β)) ≤
        Cw * Real.log p.N ^ Cw * envScale p R (j - 1) t * p.N ^ (-(2 * p.β)) * p.N ^ (2 * p.β) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD1le (hes0 (j - 1)))
          (mul_nonneg hN2β0 (Real.rpow_nonneg hNpos.le (2 * p.β)))
      linarith [this]
    calc B.nu κ p.N * l * (D1 j hj * Real.log p.N ^ D1 j hj * envScale p R (j - 1) t * p.N ^
        (2 * p.β) * p.N ^ (-(2 * p.β)))
        ≤ B.nu κ p.N * l * (Cw * Real.log p.N ^ Cw * envScale p R (j - 1) t * p.N ^
          (-(2 * p.β)) * p.N ^ (2 * p.β)) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hnu hl0)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact {
      smooth := hs
      supp := ((hsp j (by omega) l q).2.1).trans hball
      G0_nonneg := mul_nonneg (mul_nonneg hnu hl0) hA0
      r0inv_le_lam := by
        have h1 := hH.r0_gauge.2
        have h2 := hNA p.N hNA'
        rw [one_mul, ← hpβ] at h2
        unfold Layer.LayerParams.gauge at h1
        exact h1.trans h2
      lam_le := by
        have h1 : p.N ^ (5 / 2 * p.β) ≤ p.N := by
          conv_rhs => rw [← Real.rpow_one p.N]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
        exact h1.trans (le_mul_of_one_le_right hNpos.le (by exact_mod_cast hl))
      lam_ell := by
        unfold Layer.LayerParams.ell
        rw [show p.N ^ (5 / 2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
          p.gammaStar * (p.N ^ (5 / 2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
        have : 1 ≤ p.N ^ (5 / 2 * p.β + -(2 * p.β)) :=
          Real.one_le_rpow hN1 (by linarith only [p.β_pos])
        nlinarith
      bound := fun i hi ↦ by
        rcases Nat.lt_or_ge i 2 with hi2 | hi2
        · interval_cases i
          · rw [pow_zero, mul_one]; exact hb0
          · rw [pow_one]
            refine hb1.trans (ENNReal.ofReal_le_ofReal ?_)
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hnu hl0) hA0)
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_pos])
        · have him : i ∈ Finset.range (imax + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
          have hjm : j ∈ Finset.range (Mβ + 2) := hmemj
          have hj1 : 1 ≤ j := by omega
          have hE := (hC i j hj1 p hpβ hNenv R K Nprev hH hA (by omega) t ht l q).2
          refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
          have hkey : C i j hj1 * Real.log p.N ^ C i j hj1 ≤ Cw * Real.log p.N ^ Cw :=
            (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
              (hCjm j hj1 hjm i him) hlog).trans hCuw
          have hlam : Layer.lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
            unfold Layer.lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          rw [hlam, node_column_ring_s_asm_3_aux_envScale_succ p R j hj t, hAdef]
          have hpow : p.N ^ (-p.β) * (p.N ^ (2 * p.β)) ^ i ≤
              p.N ^ (-(2 * p.β)) * (p.N ^ (5 / 2 * p.β)) ^ i := by
            rw [← Real.rpow_natCast (p.N ^ (2 * p.β)), ← Real.rpow_mul hNpos.le,
                ← Real.rpow_add hNpos,
              ← Real.rpow_natCast (p.N ^ (5 / 2 * p.β)), ← Real.rpow_mul hNpos.le,
                ← Real.rpow_add hNpos]
            refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
            have hi2' : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
            nlinarith [p.β_pos, hi2']
          have hW0 : 0 ≤ Cw * Real.log p.N ^ Cw := mul_nonneg hCw0 (Real.rpow_nonneg hlog0 _)
          calc B.nu κ p.N * l * (C i j hj1 * Real.log p.N ^ C i j hj1 *
              (envScale p R (j - 1) t * p.N ^ (-p.β)) *
                (p.N ^ (2 * p.β)) ^ i)
              = B.nu κ p.N * l * ((C i j hj1 * Real.log p.N ^ C i j hj1) * envScale p R (j - 1) t *
                  (p.N ^ (-p.β) * (p.N ^ (2 * p.β)) ^ i)) := by ring
            _ ≤ B.nu κ p.N * l * ((Cw * Real.log p.N ^ Cw) * envScale p R (j - 1) t *
                  (p.N ^ (-(2 * p.β)) * (p.N ^ (5 / 2 * p.β)) ^ i)) := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hnu hl0)
                exact mul_le_mul (mul_le_mul_of_nonneg_right hkey (hes0 _)) hpow (by positivity)
                    (mul_nonneg hW0 (hes0 _))
            _ = B.nu κ p.N * l * (Cw * Real.log p.N ^ Cw * envScale p R (j - 1)
                t * p.N ^ (-(2 * p.β))) *
                  (p.N ^ (5 / 2 * p.β)) ^ i := by ring }
  · intro x
    exact Evolution.reg_corrCoeff_aux3 (mul_nonneg (mul_nonneg hnu hl0) hA0) hb0 x
  · intro x i
    have hfin : Analysis.cnorm 1 ((piece Pr p R Nprev j).om.g l q t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb1
    have h1 := Analysis.abs_iterPartial_le_cn hfin [i] (by simp) x
    have h2 : Analysis.cn 1 ((piece Pr p R Nprev j).om.g l q t) ≤
        B.nu κ p.N * l * A * p.N ^ (2 * p.β) :=
      (Analysis.cnorm_le_ofReal_iff hfin (by positivity)).1 hb1
    exact h1.trans h2

/-- Under the recipe hypotheses `0 ≤ ν ≤ 2 N gauge`. -/
private theorem node_column_ring_s_asm_3_aux_nu_le {p : Layer.LayerParams} {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    {R : NodeRecipeKin κ p.M B} {K : Layer.S4Const} {Nprev Cg : ℝ} (hCg : 0 ≤ Cg)
    (hH : RecipeHyp p R K Nprev Cg) :
    0 ≤ B.nu κ p.N ∧ B.nu κ p.N ≤ p.N * (2 * p.gauge Cg) := by
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hk0, hkle, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hg1 : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  unfold Layer.Background.nu
  refine ⟨mul_nonneg hNpos.le (Real.sqrt_nonneg _), mul_le_mul_of_nonneg_left ?_ hNpos.le⟩
  have h1 : Real.sqrt (κ / B.Aflat) ≤ Real.sqrt κ :=
    Real.sqrt_le_sqrt (div_le_self hk0.le hA1)
  have h2 : Real.sqrt κ ≤ 1 + κ := by
    nlinarith [Real.sq_sqrt hk0.le, Real.sqrt_nonneg κ]
  linarith

/-- Arithmetic of the G4 bound for pieces `j ≥ 2`, ending in
`(96 2 ^ ea Mr Ca + 32 2 ^ en Cn) L ^ (ea + en + 3) U N ^ (-1 + β)`. -/
private theorem node_column_ring_s_asm_3_aux_ge2_arith
    {ν N l L ri Mr Ca Cn P hess g0a dg A U γ2 β : ℝ}
    {ea en : ℕ}
    (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hl : 1 ≤ l) (hL : 1 ≤ L) (hri : ri ≤ 2 * L)
    (hMr : 0 ≤ Mr) (hCa : 0 ≤ Ca) (hCn : 0 ≤ Cn) (hP1 : 1 ≤ P) (hP : P ≤ 2 * L) (hh0 : 0 ≤ hess)
    (hh : hess ≤ 4 * L)
    (hν0 : 0 ≤ ν) (hν : ν ≤ N * (2 * L)) (hA0 : 0 ≤ A) (hg0 : g0a ≤ ν * l * A) (hg00 : 0 ≤ g0a)
    (hdg0 : 0 ≤ dg) (hdg : dg ≤ 2 * (ν * l * A * N ^ (2 * β))) (hU0 : 0 ≤ U)
    (hA : A ≤ U * N ^ (-(2 * β)))
    (hγ0 : 0 ≤ γ2) (hγ2 : γ2 ≤ 3 * L) :
    2 *
      (ri * (N * l) *
        (Mr * (Ca * P ^ ea * ((ν * l * A) / (N * l) ^ 2 * (N ^ (5 / 2 * β) / (N * l))))) *
        (4 * γ2)) +
      2 * (Cn * P ^ en * ((g0a * (1 + hess) + dg) / (N * l) ^ 2 +
        (ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3)) ≤
      (96 * 2 ^ ea * Mr * Ca + 32 * 2 ^ en * Cn) * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by
  have hN0 : 0 < N := by linarith
  have hQ : ν * l * A / (N * l) ^ 2 ≤ 2 * L * U * N ^ (-(2 * β)) / N := by
    rw [div_le_div_iff₀ (by positivity) hN0]
    have h1 : ν * l * A * N ≤ N * (2 * L) * l * (U * N ^ (-(2 * β))) * N := by
      have := mul_le_mul hν (mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ l))
          (by positivity) (by positivity)
      calc ν * l * A * N = (ν * (l * A)) * N := by ring
        _ ≤ (N * (2 * L) * (l * (U * N ^ (-(2 * β))))) * N := mul_le_mul_of_nonneg_right this hN0.le
        _ = _ := by ring
    calc ν * l * A * N ≤ N * (2 * L) * l * (U * N ^ (-(2 * β))) * N := h1
      _ = 2 * L * U * N ^ (-(2 * β)) * (N * l) * N := by ring
      _ ≤ 2 * L * U * N ^ (-(2 * β)) * (N * l) * (N * l) := by
          refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hN0.le hl) (by positivity)
      _ = 2 * L * U * N ^ (-(2 * β)) * (N * l) ^ 2 := by ring
  have hpow1 : N ^ (-(2 * β)) / N * N ^ (5 / 2 * β) ≤ N ^ (-1 + β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hpow2 : N ^ (-(2 * β)) / N ≤ N ^ (-1 + β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hpow3 : N ^ (-(2 * β)) / N * N ^ (2 * β) ≤ N ^ (-1 + β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hpow4 : N * N ^ (-(2 * β)) * (N ^ (5 / 2 * β)) ^ 2 / N ^ 3 ≤ N ^ (-1 + β) := by
    rw [← Real.rpow_natCast (N ^ (5 / 2 * β)), ← Real.rpow_mul hN0.le, ← Real.rpow_natCast N 3,
      show N * N ^ (-(2 * β)) = N ^ (1 : ℝ) * N ^ (-(2 * β)) by rw [Real.rpow_one],
        ← Real.rpow_add hN0,
      ← Real.rpow_add hN0, div_eq_mul_inv, ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  have hLk : ∀ k : ℕ, k ≤ ea + en + 3 → L ^ k ≤ L ^ (ea + en + 3) :=
    fun k hk ↦ pow_le_pow_right₀ hL hk
  have hPea : P ^ ea ≤ 2 ^ ea * L ^ ea := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hP ea
  have hPen : P ^ en ≤ 2 ^ en * L ^ en := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hP en
  have hT1 :
      2 *
      (ri * (N * l) *
        (Mr * (Ca * P ^ ea * ((ν * l * A) / (N * l) ^ 2 * (N ^ (5 / 2 * β) / (N * l))))) *
        (4 * γ2)) ≤
      96 * 2 ^ ea * Mr * Ca * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by
    have e1 :
        2 *
        (ri * (N * l) *
          (Mr * (Ca * P ^ ea * ((ν * l * A) / (N * l) ^ 2 * (N ^ (5 / 2 * β) / (N * l))))) *
          (4 * γ2)) =
        8 * ri * γ2 * Mr * Ca * P ^ ea * ((ν * l * A) / (N * l) ^ 2 * N ^ (5 / 2 * β)) := by grind
    rw [e1]
    have h1 : (ν * l * A) / (N * l) ^ 2 * N ^ (5 / 2 * β) ≤ 2 * L * U * N ^ (-1 + β) := by
      calc (ν * l * A) / (N * l) ^ 2 * N ^ (5 / 2 * β) ≤
            2 * L * U * N ^ (-(2 * β)) / N * N ^ (5 / 2 * β) :=
            mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hN0.le _)
        _ = 2 * L * U * (N ^ (-(2 * β)) / N * N ^ (5 / 2 * β)) := by ring
        _ ≤ 2 * L * U * N ^ (-1 + β) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
    have h2 : 8 * ri * γ2 * Mr * Ca * P ^ ea ≤
        8 * (2 * L) * (3 * L) * Mr * Ca * (2 ^ ea * L ^ ea) := by
      have hx : ri * γ2 ≤ 2 * L * (3 * L) := mul_le_mul hri hγ2 hγ0 (by positivity)
      calc 8 * ri * γ2 * Mr * Ca * P ^ ea = (8 * Mr * Ca) * (ri * γ2) * P ^ ea := by ring
        _ ≤ (8 * Mr * Ca) * (2 * L * (3 * L)) * (2 ^ ea * L ^ ea) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) hPea
              (pow_nonneg (by linarith) _) (by positivity)
        _ = 8 * (2 * L) * (3 * L) * Mr * Ca * (2 ^ ea * L ^ ea) := by ring
    calc 8 * ri * γ2 * Mr * Ca * P ^ ea * ((ν * l * A) / (N * l) ^ 2 * N ^ (5 / 2 * β))
        ≤ (8 * (2 * L) * (3 * L) * Mr * Ca * (2 ^ ea * L ^ ea)) * (2 * L * U * N ^ (-1 + β)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 96 * 2 ^ ea * Mr * Ca * (L ^ (ea + 3)) * U * N ^ (-1 + β) := by ring
      _ ≤ 96 * 2 ^ ea * Mr * Ca * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by
          have := hLk (ea + 3) (by omega)
          have hc0 : 0 ≤ 96 * 2 ^ ea * Mr * Ca := by positivity
          have hu : 0 ≤ U * N ^ (-1 + β) := mul_nonneg hU0 (Real.rpow_nonneg hN0.le _)
          calc 96 * 2 ^ ea * Mr * Ca * L ^ (ea + 3) * U * N ^ (-1 + β)
              = (96 * 2 ^ ea * Mr * Ca) * L ^ (ea + 3) * (U * N ^ (-1 + β)) := by ring
            _ ≤ (96 * 2 ^ ea * Mr * Ca) * L ^ (ea + en + 3) * (U * N ^ (-1 + β)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc0) hu
            _ = _ := by ring
  have hT2 : Cn * P ^ en * ((g0a * (1 + hess) + dg) / (N * l) ^ 2) ≤
      14 * 2 ^ en * Cn * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by
    have hg' : g0a * (1 + hess) ≤ (ν * l * A) * (5 * L) :=
      mul_le_mul hg0 (by linarith) (by linarith) (by positivity)
    have hsum : (g0a * (1 + hess) + dg) / (N * l) ^ 2 ≤
        (ν * l * A) / (N * l) ^ 2 * (5 * L + 2 * N ^ (2 * β)) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc g0a * (1 + hess) + dg ≤ ν * l * A * (5 * L) +
            2 * (ν * l * A * N ^ (2 * β)) := add_le_add hg' hdg
        _ = ν * l * A * (5 * L + 2 * N ^ (2 * β)) := by ring
    have hb : (ν * l * A) / (N * l) ^ 2 * (5 * L + 2 * N ^ (2 * β)) ≤
        14 * (L * (L * U * N ^ (-1 + β))) := by
      have h5 : (ν * l * A) / (N * l) ^ 2 * (5 * L) ≤ 5 * L * (2 * L * U * N ^ (-1 + β)) := by
        calc (ν * l * A) / (N * l) ^ 2 * (5 * L) ≤ (2 * L * U * N ^ (-(2 * β)) / N) * (5 * L) :=
              mul_le_mul_of_nonneg_right hQ (by positivity)
          _ = 5 * L * (2 * L * U * (N ^ (-(2 * β)) / N)) := by ring
          _ ≤ 5 * L * (2 * L * U * N ^ (-1 + β)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (by positivity))
                  (by positivity)
      have h2' : (ν * l * A) / (N * l) ^ 2 * (2 * N ^ (2 * β)) ≤
          2 * (2 * L * U * N ^ (-1 + β)) := by
        calc (ν * l * A) / (N * l) ^ 2 * (2 * N ^ (2 * β)) ≤
              (2 * L * U * N ^ (-(2 * β)) / N) * (2 * N ^ (2 * β)) :=
              mul_le_mul_of_nonneg_right hQ (by positivity)
          _ = 2 * (2 * L * U * (N ^ (-(2 * β)) / N * N ^ (2 * β))) := by ring
          _ ≤ 2 * (2 * L * U * N ^ (-1 + β)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow3 (by positivity))
                  (by positivity)
      have hu : 0 ≤ L * U * N ^ (-1 + β) := by positivity
      have hL2 : L * U * N ^ (-1 + β) ≤ L * (L * U * N ^ (-1 + β)) := le_mul_of_one_le_left hu hL
      calc (ν * l * A) / (N * l) ^ 2 * (5 * L + 2 * N ^ (2 * β))
          = (ν * l * A) / (N * l) ^ 2 * (5 * L) + (ν * l * A) / (N * l) ^ 2 *
            (2 * N ^ (2 * β)) := by ring
        _ ≤ 5 * L * (2 * L * U * N ^ (-1 + β)) + 2 * (2 * L * U * N ^ (-1 + β)) := add_le_add h5 h2'
        _ = 10 * (L * (L * U * N ^ (-1 + β))) + 4 * (L * U * N ^ (-1 + β)) := by ring
        _ ≤ 10 * (L * (L * U * N ^ (-1 + β))) + 4 * (L * (L * U * N ^ (-1 + β))) := by
          linarith [hL2]
        _ = 14 * (L * (L * U * N ^ (-1 + β))) := by ring
    calc Cn * P ^ en * ((g0a * (1 + hess) + dg) / (N * l) ^ 2) ≤
          Cn * (2 ^ en * L ^ en) * (14 * (L * (L * U * N ^ (-1 + β)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPen hCn) (hsum.trans hb) (by positivity)
            (by positivity)
      _ = (14 * 2 ^ en * Cn) * L ^ (en + 2) * (U * N ^ (-1 + β)) := by ring
      _ ≤ (14 * 2 ^ en * Cn) * L ^ (ea + en + 3) * (U * N ^ (-1 + β)) := by
          have := hLk (en + 2) (by omega)
          have hc0 : 0 ≤ 14 * 2 ^ en * Cn := by positivity
          have hu' : 0 ≤ U * N ^ (-1 + β) := mul_nonneg hU0 (Real.rpow_nonneg hN0.le _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc0) hu'
      _ = 14 * 2 ^ en * Cn * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by ring
  have hT4 : Cn * P ^ en * ((ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3) ≤
      2 * 2 ^ en * Cn * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by
    have h1 : (ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3 ≤ 2 * L * U * N ^ (-1 + β) := by
      have hl3 : (N * l) ^ 3 ≥ N ^ 3 * l := by
        have : l ≤ l ^ 3 := le_self_pow₀ hl (by norm_num)
        calc (N * l) ^ 3 = N ^ 3 * l ^ 3 := by ring
          _ ≥ N ^ 3 * l := mul_le_mul_of_nonneg_left this (by positivity)
      calc (ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3 ≤
            (ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N ^ 3 * l) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hl3
        _ = ν * A * (N ^ (5 / 2 * β)) ^ 2 / N ^ 3 := by field_simp
        _ ≤ (N * (2 * L)) * (U * N ^ (-(2 * β))) * (N ^ (5 / 2 * β)) ^ 2 / N ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul hν hA hA0 (by positivity)) (by positivity)
        _ = 2 * L * U * (N * N ^ (-(2 * β)) * (N ^ (5 / 2 * β)) ^ 2 / N ^ 3) := by ring
        _ ≤ 2 * L * U * N ^ (-1 + β) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
    calc Cn * P ^ en * ((ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3) ≤
          Cn * (2 ^ en * L ^ en) * (2 * L * U * N ^ (-1 + β)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPen hCn) h1 (by positivity) (by positivity)
      _ = (2 * 2 ^ en * Cn) * L ^ (en + 1) * (U * N ^ (-1 + β)) := by ring
      _ ≤ (2 * 2 ^ en * Cn) * L ^ (ea + en + 3) * (U * N ^ (-1 + β)) := by
          have := hLk (en + 1) (by omega)
          have hc0 : 0 ≤ 2 * 2 ^ en * Cn := by positivity
          have hu : 0 ≤ U * N ^ (-1 + β) := mul_nonneg hU0 (Real.rpow_nonneg hN0.le _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc0) hu
      _ = 2 * 2 ^ en * Cn * L ^ (ea + en + 3) * U * N ^ (-1 + β) := by ring
  have hsplit :
      2 * (Cn * P ^ en * ((g0a * (1 + hess) + dg) / (N * l) ^ 2 +
        (ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3)) =
      2 * (Cn * P ^ en * ((g0a * (1 + hess) + dg) / (N * l) ^ 2)) +
        2 * (Cn * P ^ en * ((ν * l * A) * (N ^ (5 / 2 * β)) ^ 2 / (N * l) ^ 3)) := by
    linarith
  rw [hsplit, ← add_assoc]
  have hsum3 :=
    add_le_add (add_le_add hT1 (mul_le_mul_of_nonneg_left hT2 (by norm_num : (0 : ℝ) ≤ 2)))
    (mul_le_mul_of_nonneg_left hT4 (by norm_num : (0 : ℝ) ≤ 2))
  refine hsum3.trans (le_of_eq ?_)
  ring

/-- In the ring phase regime the Hessian size of the phase at the node is at most `4 CX`. -/
theorem node_column_ring_s_asm_3_aux_hess (g : RingGeom) {X : R2 → ℝ} {M : ℕ} {γ CX ℓ' : ℝ}
    (h : PhaseRegimeRing g X M γ CX ℓ') : hessSize X ≤ 4 * CX :=
  node_column_ring_s_cyl_2_aux_hess X M γ CX ℓ' h.hx h.ℓ'_pos h.CX_pos.le

/-- For pieces `2 ≤ j ≤ M` the beyond-frozen velocity coefficients at the node are at most
`C (log N) ^ C θ_seed growth N ^ (-1 + β)`. -/
private theorem node_column_ring_s_asm_3_aux_G4ge2 (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 2 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ‖wSRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q s) p.M 0‖ +
        ‖wCRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q s) p.M 0‖ ≤
          C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Nenv, Cw, hCw0, henv2⟩ :=
    node_column_ring_s_asm_3_aux_env2 rg Pr β Cg hCg hβ0 (2 * Mβ + 2)
  obtain ⟨Cn, hCn0, en, hN2⟩ := node_column_ring_s_cyl_1_aux_N2 rg (2 * Mβ + 2)
  obtain ⟨Ca, hCa0, ea, hak⟩ := exists_cnormOnC_aRing_le rg (2 * Mβ + 2)
  set Kc : ℝ := 96 * 2 ^ ea * (Mβ : ℝ) * Ca + 32 * 2 ^ en * Cn with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Cf : ℝ := max (Kc * Cw) (((ea + en + 3 : ℕ) : ℝ) * |Cg| + Cw)
  refine ⟨Nenv, Cf, (mul_nonneg hKc0 hCw0).trans (le_max_left _ _), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs l hl q
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  set xc : R2 := B.xc s
  have hxc : rg.NodeOK xc := hH.wf.node_ok s hs
  have hph := hH.phase s hs
  have hℓ := hph.ℓ'_pos
  obtain ⟨hE, hsup, hgrad⟩ := henv2 p hpβ hpN R K Nprev hH hA s hs j hj hjM l hl q
  set gq : R2 → ℝ := (piece Pr p R Nprev j).om.g l q s
  set A : ℝ := Cw * Real.log p.N ^ Cw * envScale p R (j - 1) s * p.N ^ (-(2 * p.β)) with hAdef
  have hnu0 := (node_column_ring_s_asm_3_aux_nu_le hCg hH).1
  have hnu := (node_column_ring_s_asm_3_aux_nu_le hCg hH).2
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < p.N * l := mul_pos hNpos hl0
  have hGT0 : 0 ≤ R.growth s * p.thetaSeed :=
    mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hNpos _).le
  have hA0 : 0 ≤ A := by
    rw [hAdef]; exact mul_nonneg (mul_nonneg (mul_nonneg hCw0 (Real.rpow_nonneg hlog0 _))
      (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _))) (Real.rpow_nonneg hNpos.le _)
  have hG00 : 0 ≤ B.nu κ p.N * l * A := mul_nonneg (mul_nonneg hnu0 hl0.le) hA0
  have hK2 : 2 * p.M + 2 ≤ 2 * Mβ + 2 := by rw [hM]
  have hPC1 : 1 ≤ p.gammaStar + K.CX := by linarith only [hph.one_le_γ, hph.CX_pos]
  have hperp : ∀ m : Fin 2, |vPerpSRing rg xc p.N l (R.X s) gq p.M 0 m| +
      |vPerpCRing rg xc p.N l (R.X s) gq p.M 0 m| ≤
      Cn * (p.gammaStar + K.CX) ^ en *
        ((|gq 0| * (1 + hessSize (R.X s)) + (|pd 0 gq 0| + |pd 1 gq 0|)) / (p.N * l) ^ 2 +
        B.nu κ p.N * l * A * (p.N ^ (5 / 2 * p.β)) ^ 2 / (p.N * l) ^ 3) :=
    fun m ↦
      (hN2 xc hxc (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1 l
        hl gq _ _ hE p.M hK2 m).1
  set c : ℝ := Ca * (p.gammaStar + K.CX) ^ ea *
      (B.nu κ p.N * l * A / (p.N * l) ^ 2 * (p.N ^ (5 / 2 * p.β) / (p.N * l))) with hc
  have hq0 : 0 ≤ p.N ^ (5 / 2 * p.β) / (p.N * l) := div_nonneg (Real.rpow_nonneg hNpos.le _) hNl.le
  have hq1 : p.N ^ (5 / 2 * p.β) / (p.N * l) ≤ 1 := (div_le_one hNl).2 hE.lam_le
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hkc : ∀ k, 1 ≤ k → k ≤ p.M →
      |(aRing rg xc p.N (Layer.phiL l (R.X s)) gq k 0).re| ≤ c ∧
          |(aRing rg xc p.N (Layer.phiL l (R.X s)) gq k 0).im| ≤ c := by
    intro k hk1 hkM
    have hb := hak xc hxc (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1 l hl gq _ _
        hE 0 k (by omega)
    rw [pow_zero, mul_one] at hb
    have hB0 : 0 ≤ Ca * (p.gammaStar + K.CX) ^ ea *
        (B.nu κ p.N * l * A / (p.N * l) ^ 2 * (p.N ^ (5 / 2 * p.β) / (p.N * l)) ^ k) := by
      positivity
    obtain ⟨hre, him⟩ := node_column_ring_s_cyl_1_aux_pt0 (p.gammaStar * p.ell) _ hℓ hB0 _ 0 hb
    have hmono : Ca * (p.gammaStar + K.CX) ^ ea *
        (B.nu κ p.N * l * A / (p.N * l) ^ 2 * (p.N ^ (5 / 2 * p.β) / (p.N * l)) ^ k) ≤ c := by
      rw [hc]
      refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (div_nonneg hG00 (by positivity))) (by positivity)
      exact pow_le_of_le_one hq0 hq1 (by omega)
    exact ⟨hre.trans hmono, him.trans hmono⟩
  have hpar := node_column_ring_s_asm_3_aux_wpar rg xc hxc (R.X s) p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) hph
    p.N hN1 l hl gq p.M c hc0 hkc
  have hsplit := node_column_ring_s_asm_3_aux_wsplit rg xc p.N l (R.X s) gq p.M
  have hgauge1 : 1 ≤ p.gauge Cg := by
    unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  obtain ⟨_, hrinv⟩ := radN_zero_pos_inv_le rg xc hxc
  have hri : (rg.radN xc 0)⁻¹ ≤ 2 * p.gauge Cg := hrinv.trans (by linarith [hH.r0_gauge.2])
  have hP : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith [hG.gammaStar, hG.CX]
  have hhess := node_column_ring_s_asm_3_aux_hess rg hph
  have hhess0 : 0 ≤ hessSize (R.X s) := by
    unfold hessSize; exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
  have hγ2 : 2 * p.gammaStar + K.CX ≤ 3 * p.gauge Cg := by linarith [hG.gammaStar, hG.CX]
  have hγ20 : 0 ≤ 2 * p.gammaStar + K.CX := by linarith [hph.one_le_γ, hph.CX_pos]
  have hes : envScale p R (j - 1) s ≤ R.growth s * p.thetaSeed := by
    unfold envScale
    refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
    have : (0 : ℝ) ≤ (((j - 1 : ℕ) : ℝ) - 1) := by
      have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      linarith
    nlinarith [p.β_pos]
  have hAU : A ≤ Cw * Real.log p.N ^ Cw * (R.growth s * p.thetaSeed) * p.N ^ (-(2 * p.β)) := by
    rw [hAdef]
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hes (mul_nonneg hCw0 (Real.rpow_nonneg hlog0 _)))
      (Real.rpow_nonneg hNpos.le _)
  have hdg : |pd 0 gq 0| + |pd 1 gq 0| ≤ 2 * (B.nu κ p.N * l * A * p.N ^ (2 * p.β)) := by
    have h0 := hgrad 0 0
    have h1 := hgrad 0 1
    linarith
  have harith := node_column_ring_s_asm_3_aux_ge2_arith (ea := ea) (en := en)
      (Mr := (p.M : ℝ)) hN1 p.β_pos p.β_le hl1 hgauge1
    hri (Nat.cast_nonneg _) hCa0 hCn0 hPC1 hP hhess0
      (hhess.trans (by linarith [hG.CX])) hnu0 hnu hA0
    (hsup 0) (abs_nonneg _) (by positivity) hdg
      (by positivity : (0 : ℝ) ≤ Cw * Real.log p.N ^ Cw * (R.growth s * p.thetaSeed))
    hAU hγ20 hγ2
  have hsum_perp : ∑ m : Fin 2,
      (|vPerpSRing rg xc p.N l (R.X s) gq p.M 0 m| +
        |vPerpCRing rg xc p.N l (R.X s) gq p.M 0 m|) ≤
      2 * (Cn * (p.gammaStar + K.CX) ^ en *
        ((|gq 0| * (1 + hessSize (R.X s)) + (|pd 0 gq 0| + |pd 1 gq 0|)) / (p.N * l) ^ 2 +
        B.nu κ p.N * l * A * (p.N ^ (5 / 2 * p.β)) ^ 2 / (p.N * l) ^ 3)) := by
    simp only [Fin.sum_univ_two]; linarith [hperp 0, hperp 1]
  have hmain := (hsplit.trans (add_le_add hpar hsum_perp)).trans harith
  refine hmain.trans ?_
  have hgpow : p.gauge Cg ^ (ea + en + 3) = Real.log p.N ^ (((ea + en + 3 : ℕ) : ℝ) * Cg) := by
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
  have hMr : (p.M : ℝ) = (Mβ : ℝ) := by rw [hM]
  rw [hMr, hgpow]
  have hlgmul : Real.log p.N ^ (((ea + en + 3 : ℕ) : ℝ) * Cg) *
      (Cw * Real.log p.N ^ Cw * (R.growth s * p.thetaSeed)) =
      Cw * Real.log p.N ^ (((ea + en + 3 : ℕ) : ℝ) * Cg + Cw) * (R.growth s * p.thetaSeed) := by
    rw [Real.rpow_add (by linarith)]; ring
  have hkey : (Kc * Cw) * Real.log p.N ^ (((ea + en + 3 : ℕ) : ℝ) * Cg + Cw) ≤
      Cf * Real.log p.N ^ Cf := by
    refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hlog ?_)
        (Real.rpow_nonneg hlog0 _)
      ((mul_nonneg hKc0 hCw0).trans (le_max_left _ _))
    calc (((ea + en + 3 : ℕ) : ℝ)) * Cg + Cw ≤ (((ea + en + 3 : ℕ) : ℝ)) * |Cg| + Cw := by
          have h1 := mul_le_mul_of_nonneg_left (le_abs_self Cg)
              (Nat.cast_nonneg (α := ℝ) (ea + en + 3))
          linarith
      _ ≤ Cf := le_max_right _ _
  calc (96 * 2 ^ ea * (Mβ : ℝ) * Ca + 32 * 2 ^ en * Cn) * Real.log p.N ^
        (((ea + en + 3 : ℕ) : ℝ) * Cg) *
        (Cw * Real.log p.N ^ Cw * (R.growth s * p.thetaSeed)) * p.N ^ (-1 + p.β)
      = ((Kc * Cw) * Real.log p.N ^ (((ea + en + 3 : ℕ) : ℝ) * Cg + Cw)) *
        ((R.growth s * p.thetaSeed) * p.N ^ (-1 + p.β)) := by
        rw [hKc, mul_assoc (96 * 2 ^ ea * (Mβ : ℝ) * Ca + 32 * 2 ^ en * Cn), hlgmul]; ring
    _ ≤ (Cf * Real.log p.N ^ Cf) * ((R.growth s * p.thetaSeed) * p.N ^ (-1 + p.β)) :=
        mul_le_mul_of_nonneg_right hkey (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _))
    _ = Cf * Real.log p.N ^ Cf * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by ring

/-- The background swirl gradient at the node is at most `2 P²` in the sum of its components. -/
private theorem node_column_ring_s_asm_3_aux_c5_Gbound (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    ∀ s ∈ Icc B.tIn B.τ,
      |Layer.Background.G B.toBackground s 0| + |Layer.Background.G B.toBackground s 1| ≤
          2 * K.P ^ 2 := by
  intro s hs
  have hk : (1 : ℕ) ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M]
  have hT := hH.taylorTh s hs 1 hk
  have hP2 : (0 : ℝ) ≤ K.P ^ 2 := sq_nonneg _
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
  have hpd : ∀ m : Fin 2, |pd m (B.Th s) 0| ≤ K.P ^ 2 := by
    intro m
    have hT' : Analysis.cnormOn (Metric.ball (0 : R2) 2) 1 (B.Th s) ≤ ENNReal.ofReal (K.P ^ 2) := by
      omega
    have hle : (‖iteratedPartialDeriv [m] (B.Th s) 0‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (K.P ^ 2) := by
      refine le_trans ?_ hT'
      unfold Analysis.cnormOn
      exact le_iSup_of_le [m] (le_iSup_of_le (by simp) (le_iSup_of_le 0 (le_iSup_of_le h0 le_rfl)))
    have h2 : ‖iteratedPartialDeriv [m] (B.Th s) 0‖ ≤ K.P ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff hP2).1 ((ofReal_norm _).trans_le hle)
    rw [Real.norm_eq_abs] at h2
    exact h2
  have hG : ∀ m : Fin 2, Layer.Background.G B.toBackground s m = pd m (B.Th s) 0 := by
    intro m; fin_cases m <;> simp [Layer.Background.G, e, PiLp.add_apply, PiLp.smul_apply]
  rw [hG 0, hG 1]
  linarith [hpd 0, hpd 1]

/-- The vorticity envelope of the first piece: a single mode `(1, 0)` equal to minus the ramp times
`ν θ_seed f(ℓ⁻¹ backLabel) ŵ`. -/
theorem node_column_ring_s_pot_1_aux_mainPiece (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).om.L = 1 ∧
    (piece Pr p R Nprev 1).om.g 1 0 t x =
        -(ramp Pr B Nprev t *
          (B.nu κ p.N * 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (piece Pr p R Nprev 1).om.g l q t x = 0) := by
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  rw [hp]
  obtain ⟨-, h2, h3, -, h5⟩ := R.layerKin.smulTime_solOp_seedMode_coef Pr p (ramp Pr B Nprev)
      (P := mainPiece Pr p R Nprev) rfl t x
  exact ⟨h5, h2, fun l q hne ↦ (h3 l q hne).2⟩

/-- The vorticity envelopes of pieces `1 ≤ j ≤ M` satisfy `EnvHypRing` with radius `γ* ℓ`, frequency
`N ^ (2β)` and size `ν l Cu (log N) ^ Cu envScale j`. -/
theorem node_column_ring_s_pot_1_aux_env (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (hβ : 0 < β) (imax : ℕ) :
    ∃ Nthr Cu : ℝ, 0 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 1 ≤ j → j ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
          (B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R j t)) (p.N ^ (2 * p.β))
            (p.N * l) imax := by
  classical
  obtain ⟨Nenv, henv⟩ := envBound_recipe_ring g Pr β Cg hCg
  choose C hC using henv
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cu : ℝ := ∑ j ∈ Finset.range (Mβ + 1), ∑ m ∈ Finset.range (imax + 1),
    (if h : 1 ≤ j then max (C m j h) 0 else 0) with hCu
  have hterm0 : ∀ j m, 0 ≤ (if h : 1 ≤ j then max (C m j h) 0 else 0) := fun j m ↦ by grind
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
  refine ⟨max Nenv NA, Cu, hCu0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht j hj hjM l hl q
  have hNenv : Nenv ≤ p.N := (le_max_left _ _).trans hpN
  have hNA' : NA ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  obtain ⟨-, ⟨hs, -⟩, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hγ1 : 1 ≤ p.gammaStar := (hH.phase t ht).one_le_γ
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
    r0inv_le_lam := by
      have h1 := hH.r0_gauge.2
      have h2 := hNA p.N hNA'
      rw [one_mul, ← hpβ] at h2
      unfold Layer.LayerParams.gauge at h1
      exact h1.trans h2
    lam_le := by
      have h1 : p.N ^ (2 * p.β) ≤ p.N := by
        conv_rhs => rw [← Real.rpow_one p.N]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
      exact h1.trans (le_mul_of_one_le_right hNpos.le (by exact_mod_cast hl))
    lam_ell := by
      unfold Layer.LayerParams.ell
      rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
        p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
      simp only [add_neg_cancel, Real.rpow_zero, mul_one]
      exact hγ1
    bound := fun i hi ↦ by
      have hmem : j ∈ Finset.range (Mβ + 1) := Finset.mem_range.2 (by omega)
      have him : i ∈ Finset.range (imax + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
      have hE := (hC i j hj p hpβ hNenv R K Nprev hH hA (by omega) t ht l q).2
      refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
      have hlam : Layer.lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
        unfold Layer.lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      rw [hlam]
      have hkey : C i j hj * Real.log p.N ^ C i j hj ≤ Cu * Real.log p.N ^ Cu :=
        BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (hCjm j hj hmem i him) hlog
      calc B.nu κ p.N * l * (C i j hj * Real.log p.N ^ C i j hj * envScale p R j t *
          (p.N ^ (2 * p.β)) ^ i)
          ≤ B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R j t * (p.N ^ (2 * p.β)) ^ i) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hes0)
              (pow_nonneg (Real.rpow_nonneg hNpos.le _) _)) (mul_nonneg hnu hl0)
        _ = B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R j t) *
            (p.N ^ (2 * p.β)) ^ i := by ring }

/-- The beyond-frozen velocity coefficients of the zero envelope vanish at the node. -/
private theorem node_column_ring_s_pot_1_aux_w_zero (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (K : ℕ) :
    wSRing rg xc N l X (fun _ ↦ (0 : ℝ)) K 0 = 0 ∧
    wCRing rg xc N l X (fun _ ↦ (0 : ℝ)) K 0 = 0 := by
  have hA : ARing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
    funext x
    unfold ARing
    exact Finset.sum_eq_zero fun k _ ↦ by rw [srcBound_of_rows_ring_s_unq_1_aux_aRingZero]
  have hpg : ∀ x, perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by
    intro x; simp [perpGrad, pd]
  have hA0 : ∀ y, ARing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) K y = 0 := fun y ↦ by rw [hA]
  constructor
  · simp [wSRing, vSRing, vParSRing, vPerpSRing, hA0, hpg]
  · simp [wCRing, vCRing, vParCRing, vPerpCRing, hA0, hpg]

/-- A function locally constant near the node has zero derivatives of positive order there. -/
private theorem node_column_ring_s_pot_1_aux_flat {f : R2 → ℝ} {c : ℝ}
    (h : f =ᶠ[𝓝 (0 : R2)] fun _ ↦ c) :
    (∀ w : List (Fin 2), 1 ≤ w.length → iteratedPartialDeriv w f 0 = 0) ∧
    (∀ i : Fin 2, pd i f 0 = 0) := by
  obtain ⟨U, hUsub, hUo, h0U⟩ := mem_nhds_iff.mp h
  have hEq : EqOn f (fun _ ↦ c) U := fun y hy ↦ hUsub hy
  have key : ∀ w : List (Fin 2), 1 ≤ w.length → iteratedPartialDeriv w f 0 = 0 := by
    intro w hw
    have hne : w ≠ [] := by intro h'; subst h'; simp at hw
    rw [Evolution.iterPartial_congr hUo hEq w h0U, Analysis.iterPartial_const c w hne]
  exact ⟨key, fun i ↦ key [i] (by simp)⟩

/-- `sqrt(κ / A) ≤ 2 P` for `0 < κ ≤ P`, `A ≥ 1` and `P ≥ 1`. -/
private theorem node_column_ring_s_pot_1_aux_nu {κ A P : ℝ} (hk0 : 0 < κ)
    (hkP : κ ≤ P) (hA1 : 1 ≤ A)
    (hP1 : 1 ≤ P) :
    Real.sqrt (κ / A) ≤ 2 * P := by
  have h1 : κ / A ≤ κ := div_le_self hk0.le hA1
  have h2 : Real.sqrt (κ / A) ≤ Real.sqrt κ := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt κ ≤ 1 + κ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- For the first piece the beyond-frozen velocity coefficients at the node are at most
`C (log N) ^ C θ_seed growth N ^ (-1 + β)`, using that its envelope is flat at the node. -/
private theorem node_column_ring_s_pot_1_aux_G4one (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ‖wSRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev 1).om.g l q s) p.M 0‖ +
        ‖wCRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev 1).om.g l q s) p.M 0‖ ≤
          C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, Cu, hCu0, hEnv⟩ := node_column_ring_s_pot_1_aux_env rg Pr β Cg hCg hβ (2 * Mβ + 2)
  obtain ⟨C2, hC20, e2, hN2⟩ := node_column_ring_s_cyl_1_aux_N2 rg (2 * Mβ + 2)
  have hfi := fun k ↦ aRing_deriv_zero_le_of_flat rg (2 * Mβ) k
  choose Cf hCf0 ef hflat using hfi
  obtain ⟨CF, hCFdef⟩ : ∃ CF : ℝ, CF = ∑ k ∈ Finset.range (Mβ + 1), Cf k := ⟨_, rfl⟩
  obtain ⟨EF, hEFdef⟩ : ∃ EF : ℕ, EF = ∑ k ∈ Finset.range (Mβ + 1), ef k := ⟨_, rfl⟩
  have hCF0 : 0 ≤ CF := by rw [hCFdef]; exact Finset.sum_nonneg fun k _ ↦ hCf0 k
  have hCfle : ∀ k ≤ Mβ, Cf k ≤ CF := fun k hk ↦ by
    rw [hCFdef]
    exact Finset.single_le_sum (f := Cf) (fun i _ ↦ hCf0 i) (Finset.mem_range.mpr (by omega))
  have hefle : ∀ k ≤ Mβ, ef k ≤ EF := fun k hk ↦ by
    rw [hEFdef]
    exact Finset.single_le_sum (f := ef) (fun i _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  set A₀ : ℝ := 96 * ((Mβ : ℝ) + 1) * CF * 2 ^ EF * Cu + 24 * C2 * 2 ^ e2 * Cu with hA₀
  set a₀ : ℝ := Cg * ((EF : ℝ) + e2 + 3) + Cu with ha₀
  clear_value A₀ a₀
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨N1, max A₀ a₀, le_max_of_le_left hA00, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA s hs l hl q
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hM1 : 1 ≤ p.M := by
    rw [hpM, hMβ]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hG := hH.gauge
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  obtain ⟨hk0, hkP, hPk⟩ := hG.kappa
  obtain ⟨hAf1, hAfP⟩ := hG.Aflat
  have hg1 : 1 ≤ p.gauge Cg := by linarith
  set P := p.gauge Cg with hPdef
  have hP0 : 0 ≤ P := by linarith
  have hγP : p.gammaStar ≤ P := hG.gammaStar
  have hCXP : K.CX ≤ P := hG.CX
  have hph : PhaseRegimeRing rg (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase s hs
  have hγ1 := hph.one_le_γ
  have hCX0 := hph.CX_pos
  have hxc : rg.NodeOK (B.xc s) := hwf.node_ok s hs
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hNl1 : 1 ≤ p.N * l := one_le_mul_of_one_le_of_one_le hN1 hl1
  have hNl0 : 0 < p.N * l := by linarith
  have hgr0 : 0 ≤ R.growth s := (hA s hs).1
  have hθ0 : 0 < p.thetaSeed := p.thetaSeed_pos
  have hν : B.nu κ p.N ≤ p.N * (2 * P) := by
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * (2 * P)
    exact mul_le_mul_of_nonneg_left (node_column_ring_s_pot_1_aux_nu hk0 hkP hAf1 hg1) hNpos.le
  have hrad : 5 * rg.r₀ / 8 ≤ rg.radN (B.xc s) 0 :=
    five_mul_r0_div_eight_le_radN rg (B.xc s) hxc 0 (Metric.mem_ball_self rg.R₀_pos)
  have hr0 : 0 < rg.r₀ := rg.r₀_pos
  have hrad0 : 0 < rg.radN (B.xc s) 0 := by linarith
  have hradinv : (rg.radN (B.xc s) 0)⁻¹ ≤ 2 * P := by
    have h1 : (rg.radN (B.xc s) 0)⁻¹ ≤ (5 * rg.r₀ / 8)⁻¹ := by
      rw [inv_le_inv₀ hrad0 (by positivity)]; exact hrad
    have h2 : (5 * rg.r₀ / 8)⁻¹ = (8 / 5) * rg.r₀⁻¹ := by field_simp
    have h3 : rg.r₀⁻¹ ≤ P := hH.r0_gauge.2
    rw [h2] at h1
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 8 / 5)]
  have hhess : hessSize (R.X s) ≤ 4 * K.CX := node_column_ring_s_asm_3_aux_hess rg hph
  set g : R2 → ℝ := (piece Pr p R Nprev 1).om.g l q s with hgdef
  have hEg := hEnv p hpβ hpN R K Nprev hH hA s hs 1 le_rfl hM1 l hl q
  set G0 : ℝ := B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * envScale p R 1 s) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  have hEg' : EnvHypRing rg g (p.gammaStar * p.ell) G0 lam (p.N * l) (2 * Mβ + 2) := hEg
  have hgs : ContDiff ℝ ∞ g := hEg'.smooth
  have hgsupp : tsupport g ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := hEg'.supp
  have hG00 : 0 ≤ G0 := hEg'.G0_nonneg
  have hg0 : |g 0| ≤ G0 := by
    have h := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) (hEg'.bound 0 (Nat.zero_le _))
        [] (by simp) 0
    rw [pow_zero, mul_one] at h
    exact h
  have henv1 : envScale p R 1 s = R.growth s * p.thetaSeed := by
    unfold envScale; simp
  set Y : ℝ := p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hNm1 : p.N ^ (-(1 : ℝ)) ≤ p.N ^ (-1 + p.β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
  have hGA : G0 / (p.N * l) ≤ 2 * P * (Cu * Real.log p.N ^ Cu) * (R.growth s * p.thetaSeed) := by
    rw [hG0, henv1, div_le_iff₀ hNl0]
    calc B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * (R.growth s * p.thetaSeed))
        ≤ p.N * (2 * P) * l * (Cu * Real.log p.N ^ Cu * (R.growth s * p.thetaSeed)) := by gcongr
      _ = 2 * P * (Cu * Real.log p.N ^ Cu) * (R.growth s * p.thetaSeed) * (p.N * l) := by ring
  have hGA0 : 0 ≤ 2 * P * (Cu * Real.log p.N ^ Cu) * (R.growth s * p.thetaSeed) := by positivity
  have hinvNl : (p.N * l)⁻¹ ≤ p.N ^ (-1 + p.β) := by
    have h1 : (p.N * l)⁻¹ ≤ p.N ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, inv_le_inv₀ hNl0 hNpos]; exact le_mul_of_one_le_right hNpos.le hl1
    exact h1.trans hNm1
  have hG0b : G0 / (p.N * l) ^ 2 ≤ 2 * P * (Cu * Real.log p.N ^ Cu) * Y := by
    have e : G0 / (p.N * l) ^ 2 = G0 / (p.N * l) * (p.N * l)⁻¹ := by ring
    rw [e]
    calc G0 / (p.N * l) * (p.N * l)⁻¹
        ≤ (2 * P * (Cu * Real.log p.N ^ Cu) * (R.growth s * p.thetaSeed)) * p.N ^ (-1 + p.β) :=
          mul_le_mul hGA hinvNl (by positivity) hGA0
      _ = 2 * P * (Cu * Real.log p.N ^ Cu) * Y := by rw [hY]; ring
  have hlamN : lam ^ 2 / p.N ^ 2 ≤ p.N ^ (-1 + p.β) := by
    rw [hlam, ← Real.rpow_natCast (p.N ^ (2 * p.β)) 2, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast p.N 2,
      div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [p.β_le])
  have hlamNl : lam ^ 2 / (p.N * l) ^ 2 ≤ p.N ^ (-1 + p.β) := by
    have h1 : lam ^ 2 / (p.N * l) ^ 2 ≤ lam ^ 2 / p.N ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr; exact le_mul_of_one_le_right hNpos.le hl1
    exact h1.trans hlamN
  have hG0c : G0 * lam ^ 2 / (p.N * l) ^ 3 ≤ 2 * P * (Cu * Real.log p.N ^ Cu) * Y := by
    have e : G0 * lam ^ 2 / (p.N * l) ^ 3 = G0 / (p.N * l) * (lam ^ 2 / (p.N * l) ^ 2) := by ring
    rw [e]
    calc G0 / (p.N * l) * (lam ^ 2 / (p.N * l) ^ 2)
        ≤ (2 * P * (Cu * Real.log p.N ^ Cu) * (R.growth s * p.thetaSeed)) * p.N ^ (-1 + p.β) :=
          mul_le_mul hGA hlamNl (by positivity) hGA0
      _ = 2 * P * (Cu * Real.log p.N ^ Cu) * Y := by rw [hY]; ring
  by_cases hlq : (l, q) = (1, (0 : Fin 2))
  swap
  · have hz : g = fun _ ↦ 0 := by
      funext x; exact (node_column_ring_s_pot_1_aux_mainPiece Pr p R Nprev s x).2.2 l q hlq
    obtain ⟨h1, h2⟩ := node_column_ring_s_pot_1_aux_w_zero rg (B.xc s) p.N l (R.X s) p.M
    rw [hz, h1, h2, norm_zero, add_zero]
    have : 0 ≤ max A₀ a₀ := le_max_of_le_left hA00
    positivity
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hlq
  have hflat1 := Layer.seed_eq_one_near Pr (p.ell⁻¹) (R.Phi B.tIn s) 0 (by simp)
  have hev : g =ᶠ[𝓝 (0 : R2)] fun _ ↦
      -(ramp Pr B Nprev s * (B.nu κ p.N * 1 * (p.thetaSeed * 1 * R.whatD s))) := by
    filter_upwards [hflat1.2] with y hy
    rw [hgdef, (node_column_ring_s_pot_1_aux_mainPiece Pr p R Nprev s y).2.1]
    change -(ramp Pr B Nprev s *
        (B.nu κ p.N * 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.Phi B.tIn s y) * R.whatD s))) = _
    rw [hy]
  obtain ⟨hflatw, hflatpd⟩ := node_column_ring_s_pot_1_aux_flat hev
  set cpar : ℝ := CF * (p.gammaStar + K.CX) ^ EF * (|g 0| / (p.N * (1 : ℕ)) ^ 3) with hcpar
  have hγCX1 : 1 ≤ p.gammaStar + K.CX := by linarith
  have hcpar0 : 0 ≤ cpar := by rw [hcpar]; positivity
  have hak : ∀ k, 1 ≤ k → k ≤ p.M →
      |(aRing rg (B.xc s) p.N (Layer.phiL 1 (R.X s)) g k 0).re| ≤ cpar ∧
      |(aRing rg (B.xc s) p.N (Layer.phiL 1 (R.X s)) g k 0).im| ≤ cpar := by
    intro k hk1 hkM
    have hkMβ : k ≤ Mβ := hpM ▸ hkM
    have h := hflat k (B.xc s) hxc (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph
        p.N hN1 1 le_rfl g
      hgs hgsupp (fun w hw1 _ ↦ hflatw w hw1) [] (by simp; omega)
    have hbd : Cf k * (p.gammaStar + K.CX) ^ ef k *
        (|g 0| / (p.N * (1 : ℕ)) ^ 2 * (1 / (p.N * (1 : ℕ))) ^ k) ≤
        cpar := by
      rw [hcpar]
      have h1 : Cf k ≤ CF := hCfle k hkMβ
      have h2 : (p.gammaStar + K.CX) ^ ef k ≤ (p.gammaStar + K.CX) ^ EF :=
        pow_le_pow_right₀ hγCX1 (hefle k hkMβ)
      have hN1' : 1 ≤ p.N * (1 : ℕ) := by simpa using hN1
      have h3 : (1 / (p.N * (1 : ℕ))) ^ k ≤ 1 / (p.N * (1 : ℕ)) := by
        calc (1 / (p.N * (1 : ℕ))) ^ k ≤ (1 / (p.N * (1 : ℕ))) ^ 1 :=
              pow_le_pow_of_le_one (by positivity)
                (by rw [div_le_one (by positivity)]; exact hN1') hk1
          _ = _ := pow_one _
      have h4 : |g 0| / (p.N * (1 : ℕ)) ^ 2 * (1 / (p.N * (1 : ℕ))) ^ k ≤
          |g 0| / (p.N * (1 : ℕ)) ^ 3 := by
        calc |g 0| / (p.N * (1 : ℕ)) ^ 2 * (1 / (p.N * (1 : ℕ))) ^ k
            ≤ |g 0| / (p.N * (1 : ℕ)) ^ 2 * (1 / (p.N * (1 : ℕ))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = |g 0| / (p.N * (1 : ℕ)) ^ 3 := by ring
      exact mul_le_mul (mul_le_mul h1 h2 (by positivity) hCF0) h4 (by positivity) (by positivity)
    exact ⟨h.1.trans hbd, h.2.trans hbd⟩
  have hpar := node_column_ring_s_asm_3_aux_wpar rg (B.xc s) hxc (R.X s) p.M p.gammaStar K.CX
      (p.gammaStar * p.ell)
    hph p.N hN1 1 le_rfl g p.M cpar hcpar0 hak
  have hperp : ∀ m : Fin 2,
      |vPerpSRing rg (B.xc s) p.N 1 (R.X s) g p.M 0 m| +
          |vPerpCRing rg (B.xc s) p.N 1 (R.X s) g p.M 0 m| ≤
        C2 * (p.gammaStar + K.CX) ^ e2 *
          ((|g 0| * (1 + hessSize (R.X s)) + (|pd 0 g 0| + |pd 1 g 0|)) /
          (p.N * (1 : ℕ)) ^ 2 + G0 * lam ^ 2 / (p.N * (1 : ℕ)) ^ 3) := fun m ↦
    (hN2 (B.xc s) hxc (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1 1
          le_rfl g G0 lam
      hEg' p.M (by rw [hpM]) m).1
  have hsplit := node_column_ring_s_asm_3_aux_wsplit rg (B.xc s) p.N 1 (R.X s) g p.M
  have hγCX : p.gammaStar + K.CX ≤ 2 * P := by linarith
  have h2γCX : 2 * p.gammaStar + K.CX ≤ 3 * P := by linarith
  have hpowF : (p.gammaStar + K.CX) ^ EF ≤ 2 ^ EF * P ^ EF := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hγCX _
  have hpow2 : (p.gammaStar + K.CX) ^ e2 ≤ 2 ^ e2 * P ^ e2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hγCX _
  have hg0Y : |g 0| / (p.N * (1 : ℕ)) ^ 2 ≤ 2 * P * (Cu * Real.log p.N ^ Cu) * Y :=
    (div_le_div_of_nonneg_right hg0 (by positivity)).trans hG0b
  have hP1 : 2 * ((rg.radN (B.xc s) 0)⁻¹ * (p.N * (1 : ℕ)) * (p.M * cpar) *
      (4 * (2 * p.gammaStar + K.CX))) ≤
      (96 * ((Mβ : ℝ) + 1) * CF * 2 ^ EF * Cu) * P ^ (EF + 3) * Real.log p.N ^ Cu * Y := by
    have hM' : (p.M : ℝ) ≤ (Mβ : ℝ) + 1 := by rw [hpM]; linarith
    have hc1 : (p.N * (1 : ℕ)) * cpar =
        CF * (p.gammaStar + K.CX) ^ EF * (|g 0| / (p.N * (1 : ℕ)) ^ 2) := by
      rw [hcpar]; field_simp
    calc 2 * ((rg.radN (B.xc s) 0)⁻¹ * (p.N * (1 : ℕ)) * (p.M * cpar) *
        (4 * (2 * p.gammaStar + K.CX)))
        = 8 * (rg.radN (B.xc s) 0)⁻¹ * p.M * ((p.N * (1 : ℕ)) * cpar) *
          (2 * p.gammaStar + K.CX) := by ring
      _ = 8 * (rg.radN (B.xc s) 0)⁻¹ * p.M *
          (CF * (p.gammaStar + K.CX) ^ EF * (|g 0| / (p.N * (1 : ℕ)) ^ 2)) *
            (2 * p.gammaStar + K.CX) := by rw [hc1]
      _ ≤ 8 * (2 * P) * ((Mβ : ℝ) + 1) *
          (CF * (2 ^ EF * P ^ EF) * (2 * P * (Cu * Real.log p.N ^ Cu) * Y)) *
            (3 * P) := by
          gcongr
      _ = (96 * ((Mβ : ℝ) + 1) * CF * 2 ^ EF * Cu) * P ^ (EF + 3) * Real.log p.N ^ Cu * Y := by ring
  have hP2 : ∑ m : Fin 2, (|vPerpSRing rg (B.xc s) p.N 1 (R.X s) g p.M 0 m| +
      |vPerpCRing rg (B.xc s) p.N 1 (R.X s) g p.M 0 m|) ≤
      (24 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * Real.log p.N ^ Cu * Y := by
    have hterm : C2 * (p.gammaStar + K.CX) ^ e2 *
        ((|g 0| * (1 + hessSize (R.X s)) + (|pd 0 g 0| + |pd 1 g 0|)) /
          (p.N * (1 : ℕ)) ^ 2 + G0 * lam ^ 2 / (p.N * (1 : ℕ)) ^ 3) ≤
        (12 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * Real.log p.N ^ Cu * Y := by
      rw [hflatpd 0, hflatpd 1, abs_zero, add_zero, add_zero]
      have hh : 1 + hessSize (R.X s) ≤ 5 * P := by linarith
      have hh0 : 0 ≤ hessSize (R.X s) := by
        unfold hessSize; exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
      have h1 : |g 0| * (1 + hessSize (R.X s)) / (p.N * (1 : ℕ)) ^ 2 ≤
          (2 * P * (Cu * Real.log p.N ^ Cu) * Y) * (5 * P) := by
        rw [mul_div_right_comm]
        exact mul_le_mul hg0Y hh (by positivity) (by positivity)
      have hX0 : 0 ≤ Cu * Real.log p.N ^ Cu * Y := by positivity
      have hPP : P * (Cu * Real.log p.N ^ Cu * Y) ≤ P ^ 2 * (Cu * Real.log p.N ^ Cu * Y) :=
        mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left hP0 hg1) hX0
      calc C2 * (p.gammaStar + K.CX) ^ e2 * (|g 0| * (1 + hessSize (R.X s)) / (p.N * (1 : ℕ)) ^ 2 +
            G0 * lam ^ 2 / (p.N * (1 : ℕ)) ^ 3)
          ≤ C2 * (2 ^ e2 * P ^ e2) * ((2 * P * (Cu * Real.log p.N ^ Cu) * Y) * (5 * P) +
              2 * P * (Cu * Real.log p.N ^ Cu) * Y) := by gcongr
        _ = C2 * (2 ^ e2 * P ^ e2) * (10 * (P ^ 2 * (Cu * Real.log p.N ^ Cu * Y)) +
              2 * (P * (Cu * Real.log p.N ^ Cu * Y))) := by ring
        _ ≤ C2 * (2 ^ e2 * P ^ e2) * (10 * (P ^ 2 * (Cu * Real.log p.N ^ Cu * Y)) +
              2 * (P ^ 2 * (Cu * Real.log p.N ^ Cu * Y))) := by gcongr
        _ = (12 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * Real.log p.N ^ Cu * Y := by ring
    calc ∑ m : Fin 2, (|vPerpSRing rg (B.xc s) p.N 1 (R.X s) g p.M 0 m| +
        |vPerpCRing rg (B.xc s) p.N 1 (R.X s) g p.M 0 m|)
        ≤ ∑ m : Fin 2, (12 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * Real.log p.N ^ Cu * Y :=
          Finset.sum_le_sum fun m _ ↦ (hperp m).trans hterm
      _ = (24 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * Real.log p.N ^ Cu * Y := by cas
  have hE1 : P ^ (EF + 3) ≤ P ^ (EF + e2 + 3) := pow_le_pow_right₀ hg1 (by omega)
  have hE2 : P ^ (e2 + 2) ≤ P ^ (EF + e2 + 3) := pow_le_pow_right₀ hg1 (by omega)
  have htot : ‖wSRing rg (B.xc s) p.N 1 (R.X s) g p.M 0‖ +
      ‖wCRing rg (B.xc s) p.N 1 (R.X s) g p.M 0‖ ≤
      A₀ * P ^ (EF + e2 + 3) * Real.log p.N ^ Cu * Y := by
    calc ‖wSRing rg (B.xc s) p.N 1 (R.X s) g p.M 0‖ + ‖wCRing rg (B.xc s) p.N 1 (R.X s) g p.M 0‖
        ≤ _ := hsplit
      _ ≤ (96 * ((Mβ : ℝ) + 1) * CF * 2 ^ EF * Cu) * P ^ (EF + 3) * Real.log p.N ^ Cu * Y +
            (24 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * Real.log p.N ^ Cu * Y :=
              add_le_add (hpar.trans hP1) hP2
      _ = (96 * ((Mβ : ℝ) + 1) * CF * 2 ^ EF * Cu) * P ^ (EF + 3) * (Real.log p.N ^ Cu * Y) +
            (24 * C2 * 2 ^ e2 * Cu) * P ^ (e2 + 2) * (Real.log p.N ^ Cu * Y) := by ring
      _ ≤ (96 * ((Mβ : ℝ) + 1) * CF * 2 ^ EF * Cu) * P ^ (EF + e2 + 3) * (Real.log p.N ^ Cu * Y) +
            (24 * C2 * 2 ^ e2 * Cu) * P ^ (EF + e2 + 3) * (Real.log p.N ^ Cu * Y) := by gcongr
      _ = A₀ * P ^ (EF + e2 + 3) * Real.log p.N ^ Cu * Y := by rw [hA₀]; ring
  have hPE : P ^ (EF + e2 + 3) * Real.log p.N ^ Cu = Real.log p.N ^ a₀ := by
    rw [hPdef]
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, ← Real.rpow_add (by linarith), ha₀]
    congr 1; push_cast; ring
  refine htot.trans ?_
  have hmax0 : 0 ≤ max A₀ a₀ := le_max_of_le_left hA00
  calc A₀ * P ^ (EF + e2 + 3) * Real.log p.N ^ Cu * Y
      = A₀ * (P ^ (EF + e2 + 3) * Real.log p.N ^ Cu) * Y := by ring
    _ = A₀ * Real.log p.N ^ a₀ * Y := by rw [hPE]
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * Y := by
        apply mul_le_mul_of_nonneg_right _ hY0
        exact mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _))
          (Real.rpow_nonneg hlog0 _) hmax0
    _ = _ := by rw [hY]; ring

/-- The beyond-frozen velocity coefficients of the zeroth harmonic vanish at the node. -/
theorem node_column_ring_s_asm_3_aux_w_l0 (rg : RingGeom) (xc : R2) (N : ℝ) (X : R2 → ℝ)
    (g : R2 → ℝ) (K : ℕ) :
    wSRing rg xc N 0 X g K 0 = 0 ∧ wCRing rg xc N 0 X g K 0 = 0 := by
  have hφ : Layer.phiL 0 X = fun _ ↦ 0 := by funext y; simp [Layer.phiL]
  have hgs : ∀ y, Layer.gradSq (Layer.phiL 0 X) y = 0 := by
    intro y; rw [hφ]; simp [Layer.gradSq, pd]
  have ha : ∀ k y, aRing rg xc N (Layer.phiL 0 X) g k y = 0 := by
    intro k y
    cases k with
    | zero => simp [aRing, hgs]
    | succ k => simp [aRing, hgs]
  have hAy : ∀ y, ARing rg xc N (Layer.phiL 0 X) g K y = 0 := fun y ↦ by
    unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ ha k y
  have hre : (fun y ↦ (ARing rg xc N (Layer.phiL 0 X) g K y).re) = fun _ ↦ 0 := by
    funext y; rw [hAy y]; simp
  have him : (fun y ↦ (ARing rg xc N (Layer.phiL 0 X) g K y).im) = fun _ ↦ 0 := by
    funext y; rw [hAy y]; simp
  have hpg : ∀ x, perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by
    intro x; unfold perpGrad pd; simp
  constructor
  · unfold wSRing vSRing vParSRing vPerpSRing
    rw [him, hpg, hAy 0]
    simp [Layer.perp]
  · unfold wCRing vCRing vParCRing vPerpCRing
    rw [hre, hpg, hAy 0]
    simp

/-- Row G4 of piece `j` is at most `C (log N) ^ C θ_seed growth N ^ (-1 + β)` at the node. -/
theorem node_column_ring_s_asm_3_aux_rowG4 (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by
  obtain ⟨N1, C1, hC1, h1⟩ := node_column_ring_s_pot_1_aux_G4one rg Pr β Cg hCg
  obtain ⟨N2, C2, hC2, h2⟩ := node_column_ring_s_asm_3_aux_G4ge2 rg Pr β Cg hCg
  set Cc : ℝ := C1 + C2 with hCc
  set Cf : ℝ := max (8 * Cc) (2 * |Cg| + Cc)
  refine ⟨max N1 N2, Cf, (by positivity : (0 : ℝ) ≤ 8 * Cc).trans (le_max_left _ _), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs l q
  have hN1' : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2' : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hGT0 : 0 ≤ R.growth s * p.thetaSeed :=
    mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hNpos _).le
  set T : ℝ := p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) with hT
  have hT0 : 0 ≤ T := by
    rw [hT]; exact mul_nonneg (by linarith [mul_comm (R.growth s) p.thetaSeed])
        (Real.rpow_nonneg hNpos.le _)
  have hred := node_column_ring_s_asm_3_aux_G4red R p.N (pieceFam Pr p R Nprev j) j l q s
  have hZ : (pieceFam Pr p R Nprev j j).om = (piece Pr p R Nprev j).om := rfl
  rw [hZ] at hred
  have hcell : ∀ q' : Fin 2,
      ‖wSRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0‖ +
      ‖wCRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0‖ ≤
        Cc * Real.log p.N ^ Cc * T := by
    intro q'
    have hC1le : C1 * Real.log p.N ^ C1 ≤ Cc * Real.log p.N ^ Cc :=
      BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
        (by rw [max_eq_left hC1, hCc]; linarith) hlog
    have hC2le : C2 * Real.log p.N ^ C2 ≤ Cc * Real.log p.N ^ Cc :=
      BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
        (by rw [max_eq_left hC2, hCc]; linarith) hlog
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · rw [hl0]
      obtain ⟨hS, hC⟩ := node_column_ring_s_asm_3_aux_w_l0 rg (B.xc s) p.N (R.X s)
          ((piece Pr p R Nprev j).om.g 0 q' s) p.M
      rw [hS, hC, norm_zero, add_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hlog0 _)) hT0
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have hj1' : j = 1 := by omega
      subst hj1'
      have h := h1 p hpβ hN1' R K Nprev hH hA s hs l hlpos q'
      refine h.trans ?_
      rw [hT]
      have := mul_le_mul_of_nonneg_right hC1le hT0
      calc C1 * Real.log p.N ^ C1 * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)
          = C1 * Real.log p.N ^ C1 * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by ring
        _ ≤ Cc * Real.log p.N ^ Cc * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := this
    · have h := h2 p hpβ hN2' R K Nprev hH hA j hj2 hjM s hs l hlpos q'
      refine h.trans ?_
      rw [hT]
      have := mul_le_mul_of_nonneg_right hC2le hT0
      calc C2 * Real.log p.N ^ C2 * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)
          = C2 * Real.log p.N ^ C2 * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by ring
        _ ≤ Cc * Real.log p.N ^ Cc * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := this
  have hGb := node_column_ring_s_asm_3_aux_c5_Gbound p R K Nprev Cg hH s hs
  have hP2 : K.P ^ 2 ≤ p.gauge Cg ^ 2 := pow_le_pow_left₀ (by linarith [K.P_one]) hG.P 2
  have hg2 : p.gauge Cg ^ 2 = Real.log p.N ^ (2 * Cg) := by
    unfold Layer.LayerParams.gauge; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
  have hsumq : ∑ q' : Fin 2,
      (‖wSRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0‖ +
      ‖wCRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0‖) ≤
        2 * (Cc * Real.log p.N ^ Cc * T) := by
    simp only [Fin.sum_univ_two]; linarith [hcell 0, hcell 1]
  refine hred.trans ?_
  calc (|Layer.Background.G B.toBackground s 0| + |Layer.Background.G B.toBackground s 1|) *
        ∑ q' : Fin 2,
          (‖wSRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0‖ +
          ‖wCRing rg (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0‖)
      ≤ (2 * Real.log p.N ^ (2 * Cg)) * (2 * (Cc * Real.log p.N ^ Cc * T)) := by
        refine mul_le_mul ?_ hsumq (Finset.sum_nonneg fun _ _ ↦
            add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        rw [← hg2]; linarith [hGb, hP2]
    _ = (4 * Cc) * (Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cc) * T := by ring
    _ = (4 * Cc) * Real.log p.N ^ (2 * Cg + Cc) * T := by rw [← Real.rpow_add (by linarith)]
    _ ≤ Cf * Real.log p.N ^ Cf * T := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        refine mul_le_mul ((by linarith : 4 * Cc ≤ 8 * Cc).trans (le_max_left _ _))
          (Real.rpow_le_rpow_of_exponent_le hlog ?_) (Real.rpow_nonneg hlog0 _)
          ((by positivity : (0 : ℝ) ≤ 8 * Cc).trans (le_max_left _ _))
        calc 2 * Cg + Cc ≤ 2 * |Cg| + Cc := by linarith [le_abs_self Cg]
          _ ≤ Cf := le_max_right _ _
    _ = Cf * Real.log p.N ^ Cf * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by rw [hT]; ring

end Layer
end Ring
end EulerBlowup
