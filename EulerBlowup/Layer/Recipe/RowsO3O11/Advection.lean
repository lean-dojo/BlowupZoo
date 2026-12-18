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
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.Layer.Recipe.QuadPres

/-!
# Rows O3, O4 and O5 of the source table

The rows O3, O4 and O5 of the table of source bounds, the frozen line, advection and stretching
terms of the vorticity force (`row_O3`, `row_O4`, `row_O5`). Under the recipe hypotheses and
envelope bounds on the pieces up to `j`, past a threshold in `N`, each is bounded in `C^m` by the
vorticity row right side. Row O3 pairs `H` and the curvature correction with `perp(l ξ) / |l ξ|²`
(`row_O3_s_unq_1_aux_Hline`), row O4 uses the jets of the background vorticity and of `Ω / r` at
the node, and row O5 the smoothness of the stretching coefficient.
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

/-- Size facts for row O3 under the recipe hypotheses: the gauge is at least 1, `H` at the node is
at most `gauge²`, `|Ω_c| / r_c ≤ 2 gauge²`, `σ ≥ 1 / gauge` and the wave vector has size at least
`N / 2`. -/
private theorem row_O3_s_unq_1_aux1 (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (s : ℝ) (hs : s ∈ Icc B.tIn B.τ) :
    1 ≤ p.gauge Cg ∧ 0 < p.N ∧ 1 ≤ Real.log p.N ∧
    |B.H s 0| ≤ p.gauge Cg ^ 2 ∧ |B.H s 1| ≤ p.gauge Cg ^ 2 ∧ |B.OmC s| / B.rc s ≤
        2 * p.gauge Cg ^ 2 ∧
    0 < B.rc s ∧ 0 ≤ B.nu κ p.N ∧ 0 ≤ B.sigma κ ∧ (p.gauge Cg)⁻¹ ≤ B.sigma κ ∧
    p.N / 2 ≤ ‖R.xi p.N s‖ := by
  have hG := hH.gauge
  set P := p.gauge Cg
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hN : 0 < p.N := p.N_pos
  have hP1 : 1 ≤ P := by
    have := hG.Aflat; linarith [this.1, this.2]
  have hP0 : 0 < P := by linarith
  obtain ⟨hk0, _, hPk⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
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
  have hKP1 : 1 ≤ K.P := K.P_one
  have hKP : K.P ≤ P := hG.P
  have hHi : ∀ i : Fin 2, |B.H s i| ≤ P ^ 2 := by
    intro i
    have hKP2 : K.P ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) hKP 2
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
        (hH.taylorOm s hs 1 (by nlinarith))
      [i] (by simp) 0 (Metric.mem_ball_self (by norm_num))
    have hHi' : B.H s i = pd i (B.Om s) 0 := by
      fin_cases i <;> simp [NodeBackground.H, e]
    rw [hHi']
    exact hpt.trans hKP2
  have hOm : |B.OmC s| ≤ P := by
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
        (hH.taylorOm s hs 0 (by omega))
      [] (by simp) 0 (Metric.mem_ball_self (by norm_num))
    change |iteratedPartialDeriv [] (B.Om s) 0| ≤ P
    refine hpt.trans ?_
    have : K.P ^ (0 + 1) = K.P := by simp
    rw [this]; exact hKP
  have hOmrc : |B.OmC s| / B.rc s ≤ 2 * P ^ 2 := by
    rw [div_le_iff₀ hrc0]
    have h1 : (1 : ℝ) ≤ P * g.r₀ := by
      have : g.r₀⁻¹ * g.r₀ = 1 := inv_mul_cancel₀ hr0.ne'
      nlinarith [hr0P, hr0]
    nlinarith [hOm, hrc, hP0, hr0, h1]
  have hνdef : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσdef : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hA0 : 0 < B.Aflat := by linarith
  have hPinv : 0 < P⁻¹ := inv_pos.mpr hP0
  have hσ : P⁻¹ ≤ B.sigma κ := by
    rw [hσdef, Real.le_sqrt hPinv.le (mul_nonneg hk0.le hA0.le)]
    calc P⁻¹ ^ 2 = P⁻¹ * P⁻¹ := sq _
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hP1) hPinv.le
      _ ≤ κ * B.Aflat := by rw [mul_one]; exact hPk.trans (le_mul_of_one_le_right hk0.le hA1)
  have hξ : p.N / 2 ≤ ‖R.xi p.N s‖ := by
    have hst := (hH.stretch s hs).1
    have h22 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    change p.N / 2 ≤ ‖p.N • R.xiN s‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    have : p.N / 2 = p.N * (1 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (h22.trans hst) hN.le
  exact ⟨hP1, hN, hlog, hHi 0, hHi 1, hOmrc, hrc0, by rw [hνdef]; positivity,
    by rw [hσdef]; exact Real.sqrt_nonneg _, hσ, hξ⟩

/-- `‖c f‖_{C^m} ≤ |c| max r 0` from `‖f‖_{C^m} ≤ r`. -/
theorem row_O3_s_unq_1_aux2 {m : ℕ} {f : R2 → ℝ} {c r : ℝ}
    (h : Analysis.cnorm m f ≤ ENNReal.ofReal r) :
    Analysis.cnorm m (fun x ↦ c * f x) ≤ ENNReal.ofReal (|c| * max r 0) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
      (Layer.abs_iteratedPartialDeriv_le_of_cnorm_le h w hw x) (abs_nonneg _)

/-- Each component of `perp v` is at most `|v|`. -/
theorem row_O3_s_unq_1_aux_perp (v : R2) (mcomp : Fin 2) : |Layer.perp v mcomp| ≤ ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by have := PiLp.norm_apply_le v 0; rwa [Real.norm_eq_abs] at this
  have h1 : |v 1| ≤ ‖v‖ := by have := PiLp.norm_apply_le v 1; rwa [Real.norm_eq_abs] at this
  fin_cases mcomp
  · simp [Layer.perp, e, abs_neg, h1]
  · simp [Layer.perp, e, h0]

/-- For a wave vector of size at least `N / 2`, `|perp(l ξ)_m / |l ξ|²| ≤ 2 / N`. -/
private theorem row_O3_s_unq_1_aux_coef (ξ : R2) (N : ℝ) (hN : 0 < N) (hξ : N / 2 ≤ ‖ξ‖)
    (l : ℕ) (hl : 1 ≤ l)
    (mcomp : Fin 2) : |Layer.perp ((l : ℝ) • ξ) mcomp / ‖(l : ℝ) • ξ‖ ^ 2| ≤ 2 / N := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hv : N / 2 ≤ ‖(l : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc N / 2 ≤ 1 * ‖ξ‖ := by rw [one_mul]; exact hξ
      _ ≤ (l : ℝ) * ‖ξ‖ := mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)
  have hv0 : 0 < ‖(l : ℝ) • ξ‖ := lt_of_lt_of_le (by positivity) hv
  rw [abs_div, abs_of_pos (pow_pos hv0 2), div_le_div_iff₀ (pow_pos hv0 2) hN]
  have hp := row_O3_s_unq_1_aux_perp ((l : ℝ) • ξ) mcomp
  calc |Layer.perp ((l : ℝ) • ξ) mcomp| * N ≤
        ‖(l : ℝ) • ξ‖ * N := mul_le_mul_of_nonneg_right hp hN.le
    _ ≤ ‖(l : ℝ) • ξ‖ * (2 * ‖(l : ℝ) • ξ‖) := mul_le_mul_of_nonneg_left (by linarith) hv0.le
    _ = 2 * ‖(l : ℝ) • ξ‖ ^ 2 := by ring

/-- The envelope of row O3 in each mode: `H` and the curvature correction `-Ω_c / r_c` paired with
`perp(l ξ) / |l ξ|²`, times the vorticity envelope of piece `j`. -/
theorem row_O3_s_unq_1_aux_Hline {κ : ℝ} {M : ℕ} {g : RingGeom} (B : NodeBackground g)
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2) (t : ℝ) (x : R2) :
    (Def46r.FtO_Hline B R N Z j).g l s t x =
      if l ≤ (Z j).om.L then
        (B.H t 0 * (Layer.perp ((l : ℝ) • R.xi N t) 0 / ‖(l : ℝ) • R.xi N t‖ ^ 2) +
          B.H t 1 * (Layer.perp ((l : ℝ) • R.xi N t) 1 / ‖(l : ℝ) • R.xi N t‖ ^ 2) +
          -(B.OmC t / B.rc t) * (Layer.perp ((l : ℝ) • R.xi N t) 1 / ‖(l : ℝ) • R.xi N t‖ ^ 2)) *
            (Z j).om.g l s t x
      else 0 := by
  by_cases hl : l ≤ (Z j).om.L
  · simp only [Def46r.FtO_Hline, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        Layer.uFrPres, hl, ite_true,
      max_self, Fin.sum_univ_two, Layer.requad]
    fin_cases s <;> simp <;> ring
  · simp only [Def46r.FtO_Hline, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        Layer.uFrPres, hl, ite_false,
      max_self, add_zero]

/-- Row O3 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the frozen line source of piece `j` is
smooth and row O3 holds with exponent `-1`. -/
theorem row_O3 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O3).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m
          s .O3 (-1) := by
  refine ⟨Real.exp 1, fun m j hj C₀ ↦ ⟨8 * |C₀| + 3 * |Cg| + 8, ?_⟩⟩
  intro p hβ _ κ B R K Nprev hH hA hjM hE s hs
  obtain ⟨hP1, hN, hlog, hH0, hH1, hOmrc, hrc0, hν0, hσ0, hσP, hξ⟩ :=
    row_O3_s_unq_1_aux1 p R K Nprev Cg hH s hs
  set P := p.gauge Cg
  set L := Real.log p.N
  have hPL : P = L ^ Cg := rfl
  have hrow : ∀ (l : ℕ) (q : Fin 2), ∃ Kc : ℝ, |Kc| ≤ 8 * P ^ 2 / p.N ∧
      (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O3).g l q s =
        fun x ↦ Kc * (piece Pr p R Nprev j).om.g l q s x := by
    intro l q
    by_cases hl : l ≤ (piece Pr p R Nprev j).om.L
    · rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
        subst hl0
        have hb0 := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q s
        funext x
        have hg0 : (pieceFam Pr p R Nprev j j).om.g 0 q s x = 0 := congrFun hb0 x
        change (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s x = _
        rw [row_O3_s_unq_1_aux_Hline]
        split_ifs <;> simp [hg0]
      · set c0 := Layer.perp ((l : ℝ) • R.xi p.N s) 0 / ‖(l : ℝ) • R.xi p.N s‖ ^ 2
        set c1 := Layer.perp ((l : ℝ) • R.xi p.N s) 1 / ‖(l : ℝ) • R.xi p.N s‖ ^ 2
        refine ⟨B.H s 0 * c0 + B.H s 1 * c1 + -(B.OmC s / B.rc s) * c1, ?_, ?_⟩
        · have hc0b : |c0| ≤ 2 / p.N := row_O3_s_unq_1_aux_coef _ _ hN hξ l hlpos 0
          have hc1b : |c1| ≤ 2 / p.N := row_O3_s_unq_1_aux_coef _ _ hN hξ l hlpos 1
          have hOr : |-(B.OmC s / B.rc s)| ≤ 2 * P ^ 2 := by
            rw [abs_neg, abs_div, abs_of_pos hrc0]; exact hOmrc
          calc |B.H s 0 * c0 + B.H s 1 * c1 + -(B.OmC s / B.rc s) * c1|
              ≤ |B.H s 0 * c0| + |B.H s 1 * c1| + |-(B.OmC s / B.rc s) * c1| := abs_add_three _ _ _
            _ = |B.H s 0| * |c0| + |B.H s 1| * |c1| + |-(B.OmC s / B.rc s)| * |c1| := by norm_num
            _ ≤ P ^ 2 * (2 / p.N) + P ^ 2 * (2 / p.N) + 2 * P ^ 2 * (2 / p.N) := by
                gcongr
            _ = 8 * P ^ 2 / p.N := by ring
        · funext x
          have hl' : l ≤ (pieceFam Pr p R Nprev j j).om.L := hl
          change (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s x = _
          rw [row_O3_s_unq_1_aux_Hline, ite_eq_left hl']
          rfl
    · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
      funext x
      have hl' : ¬ l ≤ (pieceFam Pr p R Nprev j j).om.L := hl
      change (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s x = _
      rw [row_O3_s_unq_1_aux_Hline, ite_eq_right hl']
      simp
  have hsm := piece_smooth_ring Pr β Cg p hβ R K Nprev hH j hj s hs
  constructor
  · intro l q
    obtain ⟨Kc, -, hK⟩ := hrow l q
    rw [hK]
    exact contDiff_const.mul (hsm l q).2.1.1
  intro l q
  obtain ⟨Kc, hKc, hK⟩ := hrow l q
  rw [hK]
  show Analysis.cnorm m (fun x ↦ Kc * (piece Pr p R Nprev j).om.g l q s x) ≤
    rowRhsOm p κ B R (8 * |C₀| + 3 * |Cg| + 8) j m s l (-1)
  have henv := (hE j hj le_rfl m (by omega) s hs l q).2
  have henv' : Analysis.cnorm m ((piece Pr p R Nprev j).om.g l q s) ≤
      ENNReal.ofReal (B.nu κ p.N * l * (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p m)) := henv
  have hE0 : 0 ≤ envScale p R j s := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hN _).le)
        (Real.rpow_pos_of_pos hN _).le
  have hlam : 0 ≤ Layer.lamPow p m := (Real.rpow_pos_of_pos hN _).le
  set E := envScale p R j s * Layer.lamPow p m with hEdef
  have hL0 : 0 < L := by linarith
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
  have hmax : max (B.nu κ p.N * l * (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p m)) 0 ≤
      B.nu κ p.N * l * (|C₀| * L ^ |C₀| * E) := by
    refine max_le ?_ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hνl
    rw [hEdef, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hlam
    apply mul_le_mul_of_nonneg_right _ hE0
    calc C₀ * L ^ C₀ ≤ |C₀| * L ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hL0.le _)
      _ ≤ |C₀| * L ^ |C₀| :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (abs_nonneg _)
  have hpow : P ^ 3 * L ^ |C₀| ≤ L ^ (8 * |C₀| + 3 * |Cg| + 8) := by
    rw [hPL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    push_cast
    nlinarith [le_abs_self Cg, abs_nonneg Cg, abs_nonneg C₀]
  have hCpos : 0 < 8 * |C₀| + 3 * |Cg| + 8 := by positivity
  have hP2σ : P ^ 2 ≤ P ^ 3 * B.sigma κ := by
    calc P ^ 2 = P ^ 3 * P⁻¹ := by field_simp
      _ ≤ P ^ 3 * B.sigma κ := mul_le_mul_of_nonneg_left hσP (by positivity)
  refine (row_O3_s_unq_1_aux2 henv').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.rpow_neg_one]
  calc |Kc| * max (B.nu κ p.N * l * (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p m)) 0
      ≤ (8 * P ^ 2 / p.N) * (B.nu κ p.N * l * (|C₀| * L ^ |C₀| * E)) :=
        mul_le_mul hKc hmax (le_max_right _ _) (by positivity)
    _ = B.nu κ p.N * l * ((8 * |C₀|) * (P ^ 2 * L ^ |C₀|) * E * p.N⁻¹) := by ring
    _ ≤ B.nu κ p.N * l * ((8 * |C₀|) * (P ^ 3 * B.sigma κ * L ^ |C₀|) * E * p.N⁻¹) := by
        have : P ^ 2 * L ^ |C₀| ≤ P ^ 3 * B.sigma κ * L ^ |C₀| :=
          mul_le_mul_of_nonneg_right hP2σ (Real.rpow_nonneg hL0.le _)
        gcongr
    _ = B.nu κ p.N * l * ((8 * |C₀|) * (P ^ 3 * L ^ |C₀|) * B.sigma κ * E * p.N⁻¹) := by ring
    _ ≤ B.nu κ p.N * l * ((8 * |C₀| + 3 * |Cg| + 8) * L ^ (8 * |C₀| + 3 * |Cg| + 8) *
        B.sigma κ * E * p.N⁻¹) := by
        have h3 : (8 * |C₀|) * (P ^ 3 * L ^ |C₀|) ≤
            (8 * |C₀| + 3 * |Cg| + 8) * L ^ (8 * |C₀| + 3 * |Cg| + 8) :=
          mul_le_mul (by linarith [abs_nonneg Cg]) hpow (by positivity) hCpos.le
        gcongr
    _ = B.nu κ p.N * l * ((8 * |C₀| + 3 * |Cg| + 8) * L ^ (8 * |C₀| + 3 * |Cg| + 8) * B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N⁻¹) := by linarith

/-- Near an admissible node the background swirl and the pumping field are smooth on the ball of
radius `min 1 (r₀ / 16)`, with `C^M` norm of the pumping field at most `J₀ P ^ (M + 2)`. -/
theorem row_O4_s_asm_4_aux_p6Jet (g : RingGeom) (M : ℕ) :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ,
        ContDiffOn ℝ ∞ (B.Th s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        ContDiffOn ℝ ∞ (B.gzField s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) M (B.gzField s) ≤
          ENNReal.ofReal (J₀ * K.P ^ (M + 2)) := by
  obtain ⟨Bq, hBq, hq⟩ := rad_pow_inv_contDiffOn_and_cnormOn_le g 3 M
  refine ⟨2 ^ M * 2 * Bq, by positivity, fun p κ B R K Nprev Cg hH hM s hs ↦ ?_⟩
  set S := Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) with hS
  have hSo : IsOpen S := Metric.isOpen_ball
  obtain ⟨hqs, -, hqb⟩ := hq B s (hH.wf.node_ok s hs)
  have hSN : S ⊆ halfPlaneN g (B.xc s) := by
    intro x hx
    change 0 < g.radN (B.xc s) x
    rw [(contDiff_radN_affine g (B.xc s)).2 x]
    have hxc : ‖B.xc s‖ ≤ g.R₀ / 2 := hH.wf.node_ok s hs
    have h1 : |(B.xc s) 1| ≤ ‖B.xc s‖ := by
      have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have h3 : ‖x‖ < g.r₀ / 16 := by
      rw [hS, Metric.mem_ball, dist_zero_right] at hx; exact lt_of_lt_of_le hx (min_le_right _ _)
    have h4 := g.R₀_le
    have h5 := g.r₀_pos
    have h6 := abs_le.mp (h1.trans hxc)
    have h7 := abs_le.mp (h2.trans h3.le)
    linarith [h6.1, h7.1]
  have hTh : ContDiffOn ℝ ∞ (B.Th s) S := by
    have hsl : ContDiffOn ℝ ∞ (fun x : R2 ↦ ((s, x) : ℝ × R2)) S :=
      contDiffOn_const.prodMk contDiffOn_id
    exact hH.wf.smoothTh.comp hsl (fun x hx ↦ ⟨hs, hSN hx⟩)
  have hpd : ContDiffOn ℝ ∞ (pd 0 (B.Th s)) S := Evolution.cnormOn_add_le_aux_smooth hSo hTh [0]
  have hpd' : pd 0 (B.Th s) = ∂[0] (B.Th s) := rfl
  have hP1 : 1 ≤ K.P := K.P_one
  have hS2 : S ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (by norm_num))
  have hb1 : Analysis.cnormOn S M (pd 0 (B.Th s)) ≤ ENNReal.ofReal (K.P ^ (M + 2)) := by
    rw [hpd']
    calc Analysis.cnormOn S M (∂[0] (B.Th s)) ≤ Analysis.cnormOn S (M + 1) (B.Th s) :=
          Evolution.cnormOn_partialDeriv_le M _ 0
      _ ≤ Analysis.cnormOn (Metric.ball (0 : R2) 2) (M + 1) (B.Th s) :=
        Analysis.cnormOn_mono_set hS2 _ _
      _ ≤ ENNReal.ofReal (K.P ^ (M + 1 + 1)) := hH.taylorTh s hs (M + 1) hM
      _ = ENNReal.ofReal (K.P ^ (M + 2)) := by rw [show M + 1 + 1 = M + 2 by omega]
  have hb2 : Analysis.cnormOn S M (fun x ↦ 2 * pd 0 (B.Th s) x) ≤
      ENNReal.ofReal (2 * K.P ^ (M + 2)) := by
    have := Evolution.cnormOn_const_mul_le (S := S) 2 hb1
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have hfun : B.gzField s = fun x ↦ (2 * pd 0 (B.Th s) x) * (B.rad s x ^ 3)⁻¹ := by rfl
  have hmul := Evolution.cnormOn_mul_le hSo (contDiffOn_const.mul hpd) hqs
      (by positivity) hBq hb2 hqb
  refine ⟨hTh, ?_, ?_⟩
  · rw [hfun]; exact (contDiffOn_const.mul hpd).mul hqs
  · rw [hfun]; refine hmul.trans (le_of_eq ?_); ring_nf

/-- The norm of a linear functional on the plane is at most the sum of its values on the basis. -/
theorem row_O4_s_asm_4_aux_p6Op (L : R2 →L[ℝ] ℝ) : ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ :=
  L.norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)

/-- Derivatives on the ball of radius 2 of a Taylor polynomial whose coefficients are at most `A`,
and of its partial derivatives, are at most an explicit constant in `M` times `A`. -/
private theorem row_O4_s_pot_1_aux_poly (M : ℕ) (f : R2 → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hjet : ∀ ij : Analysis.Idx M, |Analysis.mixedPartial ij.val.1 ij.val.2 f 0| ≤ A) :
    ContDiff ℝ (⊤ : ℕ∞) (Analysis.taylorTrunc M f) ∧
    (∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i (Analysis.taylorTrunc M f))) ∧
    (∀ (v : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
      |iteratedPartialDeriv v (Analysis.taylorTrunc M f) x| ≤
        ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)) ∧
    (∀ (i : Fin 2) (v : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
      |iteratedPartialDeriv v (pd i (Analysis.taylorTrunc M f)) x| ≤
        ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)) := by
  have hrepr : Analysis.taylorTrunc M f = Analysis.Poly.eval (Analysis.jet M f) :=
    (Analysis.D3_1_eval_jet M f).symm
  obtain ⟨hs, -⟩ := Layer.poly_eval_high_deriv_eq_zero (Analysis.jet M f)
  rw [hrepr]
  have hj : ∀ ij : Analysis.Idx M, |Analysis.jet M f ij| ≤ A := fun ij ↦ hjet ij
  refine ⟨hs, fun i ↦ contDiff_top_iteratedPartialDeriv hs [i],
    fun v x hx ↦ Layer.abs_deriv_poly_le _ A hA hj v x hx, fun i v x hx ↦ ?_⟩
  rw [Layer.iteratedPartialDeriv_pd i _ v]
  exact Layer.abs_deriv_poly_le _ A hA hj (v ++ [i]) x hx

/-- Under the recipe hypotheses the jets of the background vorticity at the node of order up to `M`
are at most `P ^ (M + 1)`. -/
private theorem row_O4_s_pot_1_aux_omJet {p : Layer.LayerParams} {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    {R : NodeRecipeKin κ p.M B} {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (M : ℕ) (hM : M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ∀ ij : Analysis.Idx M, |Analysis.mixedPartial ij.val.1 ij.val.2 (B.Om t) 0| ≤ K.P ^ (M +
        1) := by
  intro ij
  unfold Analysis.mixedPartial
  have h1 := hH.taylorOm t ht ((ij.val.1 : ℕ) + ij.val.2) (by omega)
  have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by have := K.P_one; positivity) h1
    (List.replicate (ij.val.1 : ℕ) (0 : Fin 2) ++ List.replicate (ij.val.2 : ℕ) 1) (by simp) 0
    (Metric.mem_ball_self (by norm_num))
  exact h2.trans (pow_le_pow_right₀ K.P_one (by omega))

/-- The jets of `Ω / r` at the node of order up to `M` are at most `J₁ P ^ (M + 1)`. -/
private theorem row_O4_s_pot_1_aux_omR (g : RingGeom) (M : ℕ) :
    ∃ J₁ : ℝ, 0 ≤ J₁ ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ,
        ContDiffOn ℝ ∞ (B.Om s) (Metric.ball (0 : R2) (min 1 (g.r₀ / 16))) ∧
        (∀ ij : Analysis.Idx M, |Analysis.mixedPartial ij.val.1 ij.val.2 (fun x ↦ B.Om s x / B.rad
            s x)
          0| ≤ J₁ * K.P ^ (M + 1)) := by
  obtain ⟨Bq, hBq, hq⟩ := row_O4_s_pot_1_aux_radInv g M
  refine ⟨2 ^ M * Bq, by positivity, fun p κ B R K Nprev Cg hH hM s hs ↦ ?_⟩
  set S := Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) with hS
  have hSo : IsOpen S := Metric.isOpen_ball
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have h0S : (0 : R2) ∈ S := Metric.mem_ball_self (by positivity)
  obtain ⟨hqs, -, hqb⟩ := hq B s (hH.wf.node_ok s hs)
  have hSN : S ⊆ halfPlaneN g (B.xc s) := by
    intro x hx
    change 0 < g.radN (B.xc s) x
    rw [(contDiff_radN_affine g (B.xc s)).2 x]
    have hxc : ‖B.xc s‖ ≤ g.R₀ / 2 := hH.wf.node_ok s hs
    have h1 : |(B.xc s) 1| ≤ ‖B.xc s‖ := by
      have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have h3 : ‖x‖ < g.r₀ / 16 := by
      rw [hS, Metric.mem_ball, dist_zero_right] at hx; exact lt_of_lt_of_le hx (min_le_right _ _)
    have h4 := g.R₀_le
    have h6 := abs_le.mp (h1.trans hxc)
    have h7 := abs_le.mp (h2.trans h3.le)
    linarith [h6.1, h7.1]
  have hsl : ContDiffOn ℝ ∞ (fun x : R2 ↦ ((s, x) : ℝ × R2)) S :=
    contDiffOn_const.prodMk contDiffOn_id
  have hUk : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ B.U s x k) S := by
    intro k
    have hj : ContDiffOn ℝ ∞ (fun x ↦ B.U s x) S := by
      exact hH.wf.smoothU.comp hsl (fun x hx ↦ ⟨hs, hSN hx⟩)
    exact ((EuclideanSpace.proj k : R2 →L[ℝ] ℝ).contDiff).comp_contDiffOn hj
  have hOm : ContDiffOn ℝ ∞ (B.Om s) S := by
    have e : ∀ x ∈ S, (fun x ↦ pd 0 (fun y ↦ B.U s y 1) x - pd 1 (fun y ↦ B.U s y 0) x) x =
        B.Om s x := by
      intro x hx
      have hOx : B.Om s x = curl2 (B.U s) x := by
        exact hH.wf.Om_eq s hs x (hSN hx)
      rw [hOx]; rfl
    exact ((Evolution.cnormOn_add_le_aux_smooth hSo (hUk 1) [0]).sub
        (Evolution.cnormOn_add_le_aux_smooth hSo (hUk 0) [1])).congr
      (fun x hx ↦ (e x hx).symm)
  have hP1 : 1 ≤ K.P := K.P_one
  have hS2 : S ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (by norm_num))
  have hb1 : Analysis.cnormOn S M (B.Om s) ≤ ENNReal.ofReal (K.P ^ (M + 1)) :=
    (Analysis.cnormOn_mono_set hS2 _ _).trans (hH.taylorOm s hs M hM)
  have hfun : (fun x ↦ B.Om s x / B.rad s x) = fun x ↦ B.Om s x * (B.rad s x)⁻¹ := by rfl
  have hmul := Evolution.cnormOn_mul_le hSo hOm hqs (by positivity) hBq hb1 hqb
  refine ⟨hOm, fun ij ↦ ?_⟩
  have hab : (ij.val.1 : ℕ) + ij.val.2 ≤ M := ij.property
  rw [hfun]
  unfold Analysis.mixedPartial
  have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) hmul
    (List.replicate (ij.val.1 : ℕ) (0 : Fin 2) ++ List.replicate (ij.val.2 : ℕ) 1)
      (by simp; omega) 0 h0S
  refine h2.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 400000 in
-- 273069 heartbeats: 29 `positivity`, 4 `nlinarith`; 327-line proof, 10-line statement
/-- The background advection source `FtO_advectBg` of piece `j` is smooth with `C^m` envelopes at
most the vorticity row right side with exponent `-1`. -/
private theorem row_O4_s_pot_1_auxAdv (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞ ((Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l s t) ∧
        Analysis.cnorm m ((Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          rowRhsOm p κ B R C j m t l (-1) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, le_rfl, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N2, hN2⟩ := row_G3_aux_envHyp g Pr β Cg
  obtain ⟨J₁, hJ₁0, hJ₁⟩ := row_O4_s_pot_1_aux_omR g Mβ
  refine ⟨N2, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := row_G3_aux_vMpres g (m + 2 * Mβ + 3)
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set A₀ : ℝ := 3 * (2 ^ m * ((m : ℝ) + 1)) * KT * (1 + J₁) * C4 * 2 ^ e4 * |C₀| with hA₀
  set a₀ : ℝ := |C₀| + |Cg| * ((Mβ : ℝ) + e4 + 2) with ha₀
  clear_value KT A₀ a₀
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨max A₀ a₀, le_max_of_le_left hA00, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hjM hE t ht l s
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hG := hH.gauge
  obtain ⟨hg1, hNpos, hlog1, -, -, -, _, hν0, hσ0, hσP, -⟩ :=
    row_O3_s_unq_1_aux1 p R K Nprev Cg hH t ht
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hr : 0 < p.gammaStar * p.ell := hP.ℓ'_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hP.ℓ'_le.trans (min_le_left _ _)
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (1 + J₁) * K.P ^ (p.M + 1) := ⟨_, rfl⟩
  have hA0' : 0 ≤ A := by rw [hAdef]; positivity
  have hA1 : K.P ^ (p.M + 1) ≤ A := by
    rw [hAdef]; nlinarith [pow_nonneg hP0 (p.M + 1)]
  have hA2 : J₁ * K.P ^ (p.M + 1) ≤ A := by
    rw [hAdef]; nlinarith [pow_nonneg hP0 (p.M + 1)]
  have hT1 := row_O4_s_pot_1_aux_poly p.M (B.Om t) A hA0'
    (fun ij ↦ (row_O4_s_pot_1_aux_omJet hH p.M (by nlinarith) t ht ij).trans hA1)
  have hjets2 : ∀ ij : Analysis.Idx p.M,
      |Analysis.mixedPartial ij.val.1 ij.val.2 (fun x ↦ B.Om t x / B.rad t x) 0| ≤
          J₁ * K.P ^ (p.M + 1) := by
    rw [hpM]
    exact (hJ₁ p R K Nprev Cg hH (by rw [← hpM]; nlinarith) t ht).2
  have hT2 := row_O4_s_pot_1_aux_poly p.M (fun x ↦ B.Om t x / B.rad t x) A hA0'
    (fun ij ↦ (hjets2 ij).trans hA2)
  obtain ⟨Kc, hKc'⟩ : ∃ Kc : ℝ, Kc = ((p.M : ℝ) + 1) ^ 2 *
      (A * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc']; positivity
  set T : Fin 2 → R2 → ℝ := fun i ↦ pd i (B.PMOm p.M t) with hT
  set T2 : R2 → ℝ := fun x ↦ (-1 : ℝ) * B.PMOmOverR p.M t x with hT2'
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i ↦ hT1.2.1 i
  have hT2s : ContDiff ℝ ∞ T2 := contDiff_const.mul hT2.1
  have hLc1 : 1 ≤ (p.gammaStar * p.ell)⁻¹ := (one_le_inv₀ hr).mpr hℓ1
  have hball2 : ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)), ‖y‖ ≤ 2 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    linarith
  have hTb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ m →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v (T i) y| ≤ Kc * (p.gammaStar * p.ell)⁻¹ ^ v.length := by
    intro i v _ y hy
    have h1 := hT1.2.2.2 i v y (hball2 y hy)
    rw [← hKc'] at h1
    exact h1.trans (le_mul_of_one_le_right hKc0 (one_le_pow₀ hLc1))
  have hT2b : ∀ (v : List (Fin 2)), v.length ≤ m →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v T2 y| ≤ Kc * (p.gammaStar * p.ell)⁻¹ ^ v.length := by
    intro v _ y hy
    have h1 := hT2.2.2.1 v y (hball2 y hy)
    rw [← hKc'] at h1
    rw [hT2', Analysis.iterPartial_const_mul, abs_mul, abs_neg, abs_one, one_mul]
    exact h1.trans (le_mul_of_one_le_right hKc0 (one_le_pow₀ hLc1))
  have hU0 : ∀ (i : Fin 2), (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_bands_ring_s_cyl_8_aux_vM0 g B.xc p.M R.X p.N _ i s t
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g 0 s t = fun _ ↦ 0 := by
      funext x
      change (if 0 ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
          ((if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
            pd 0 (B.PMOm p.M t) x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g 0
                s t x else 0) +
          (if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
            pd 1 (B.PMOm p.M t) x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g
                0 s t x else 0))
          else 0) +
        (if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
          -B.PMOmOverR p.M t x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g 0 s
              t x else 0) = 0
      rw [hU0 0, hU0 1]; simp
    rw [e]
    exact ⟨contDiff_const, Layer.cnorm_zero_fun_le m _⟩
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · have e : (Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun _ ↦ 0 := by
      funext x
      change (if l ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
          ((if l ≤ (pieceFam Pr p R Nprev j j).om.L then
            pd 0 (B.PMOm p.M t) x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g l
                s t x else 0) +
          (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
            pd 1 (B.PMOm p.M t) x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g
                l s t x else 0))
          else 0) +
        (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          -B.PMOmOverR p.M t x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g l s
              t x else 0) = 0
      rw [max_self, ite_eq_right hlL, ite_eq_right hlL, zero_add]
    rw [e]
    exact ⟨contDiff_const, Layer.cnorm_zero_fun_le m _⟩
  set U : Fin 2 → R2 → ℝ :=
    fun i ↦ (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t with hU
  have e : (Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ U 0 x * T 0 x + U 1 x * T 1 x + U 1 x * T2 x := by
    funext x
    change (if l ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        ((if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          pd 0 (B.PMOm p.M t) x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g l
              s t x else 0) +
        (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          pd 1 (B.PMOm p.M t) x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g
              l s t x else 0))
        else 0) +
      (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
        -B.PMOmOverR p.M t x * (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g l s
            t x else 0) = _
    rw [max_self, ite_eq_left hlL, ite_eq_left hlL, ite_eq_left hlL, ite_eq_left hlL]
    simp only [hU, hT, hT2']
    ring
  set G0 : ℝ := max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  clear_value G0 lam
  have hEnv : ∀ q : Fin 2, EnvHypRing g ((pieceFam Pr p R Nprev j j).om.g l q t)
      (p.gammaStar * p.ell) G0 lam (p.N * l)
      (m + 2 * Mβ + 3) := by
    intro q
    rw [← hpM, hG0, hlam]
    exact (hN2 p hpβ hpN R K Nprev hH C₀ j (m + 2 * p.M + 3) hj t ht
      (fun m' hm' ↦ hE j hj le_rfl m' hm' t ht) l hl1 q).2
  have hG00 : 0 ≤ G0 := by rw [hG0]; exact le_max_left _ _
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hUb : ∀ (i : Fin 2) (k : ℕ), k ≤ m →
      ContDiff ℝ ∞ (U i) ∧
      Analysis.cnorm k (U i) ≤ ENNReal.ofReal
        (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) :=
    fun i k hk ↦ h4 B.xc t hxc R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' _ l
      hl1 G0 lam hEnv k
      (by rw [hpM]; omega) i s
  have hUs : ∀ i, ContDiff ℝ ∞ (U i) := fun i ↦ (hUb i 0 (Nat.zero_le _)).1
  have hKcl : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hVan : ∀ (l' : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (pieceFam Pr p R Nprev j j).om.g l' sl t x = 0 := by
    intro l' sl x hx
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (((layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht).1 j hj l' sl).2.1 hm)
  have hUsupp : ∀ i, tsupport (U i) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro i
    have hv := vMpres_eq_zero_off g B.xc (X := R.X) (N := p.N) hKcl p.M hVan i l s
    exact (closure_minimal (fun x hx ↦ by_contra fun hx' ↦
        (Function.mem_support.mp hx) (hv x hx')) hKcl).trans
      (layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht).2
  have hLclam : (p.gammaStar * p.ell)⁻¹ ≤ lam := by
    rw [mul_inv, hlam]
    have h1 : p.ell⁻¹ = p.N ^ (2 * p.β) := by
      unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
    rw [h1]
    have h2 : p.gammaStar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
    calc p.gammaStar⁻¹ * p.N ^ (2 * p.β) ≤ 1 * p.N ^ (2 * p.β) := by gcongr
      _ = _ := one_mul _
  set Bsum : ℝ := C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ m) with hBsum
  clear_value Bsum
  have hBsum0 : 0 ≤ Bsum := by rw [hBsum]; positivity
  have hsum : ∀ i, ∑ k ∈ Finset.range (m + 1),
      Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k) ≤
      ((m : ℝ) + 1) * Bsum := by
    intro i
    have hterm : ∀ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^
        (m - k) ≤ Bsum := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : Analysis.cn k (U i) ≤ C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hUb i k hk').2
      have h2 : (p.gammaStar * p.ell)⁻¹ ^ (m - k) ≤ lam ^ (m - k) :=
        pow_le_pow_left₀ (by positivity) hLclam _
      calc Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k)
          ≤ (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) * lam ^ (m - k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Bsum := by
            rw [hBsum]
            have : lam ^ k * lam ^ (m - k) = lam ^ m := by rw [← pow_add, Nat.add_sub_cancel' hk']
            rw [← this]; ring
    calc ∑ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k)
        ≤ ∑ _ ∈ Finset.range (m + 1), Bsum := Finset.sum_le_sum hterm
      _ = ((m : ℝ) + 1) * Bsum := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hprod : ∀ i, Analysis.cnorm m (fun x ↦ U i x * T i x) ≤
      ENNReal.ofReal (2 ^ m * Kc * (((m : ℝ) + 1) * Bsum)) := by
    intro i
    have h := Layer.cnorm_mul_le_of_deriv_bound m (U i) (T i) (p.gammaStar * p.ell) Kc
        (p.gammaStar * p.ell)⁻¹
        (hUs i) (hUsupp i)
      (hTs i) hKc0 hLc1 (hTb i)
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum i) (by positivity)))
  have hprod2 : Analysis.cnorm m (fun x ↦ U 1 x * T2 x) ≤
      ENNReal.ofReal (2 ^ m * Kc * (((m : ℝ) + 1) * Bsum)) := by
    have h := Layer.cnorm_mul_le_of_deriv_bound m (U 1) T2 (p.gammaStar * p.ell) Kc
        (p.gammaStar * p.ell)⁻¹
        (hUs 1) (hUsupp 1)
      hT2s hKc0 hLc1 hT2b
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum 1) (by positivity)))
  have hsmooth : ContDiff ℝ ∞ (fun x ↦ U 0 x * T 0 x + U 1 x * T 1 x + U 1 x * T2 x) :=
    (((hUs 0).mul (hTs 0)).add ((hUs 1).mul (hTs 1))).add ((hUs 1).mul hT2s)
  rw [e]
  refine ⟨hsmooth, ?_⟩
  have h12 := Layer.cnorm_add_le_ofReal ((hUs 0).mul (hTs 0)) ((hUs 1).mul (hTs 1))
      (by positivity) (by positivity)
    (hprod 0) (hprod 1)
  refine (Layer.cnorm_add_le_ofReal (((hUs 0).mul (hTs 0)).add ((hUs 1).mul (hTs 1)))
      ((hUs 1).mul hT2s)
    (by positivity) (by positivity) h12 hprod2).trans (ENNReal.ofReal_le_ofReal ?_)
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hG0le : G0 / (p.N * l) ≤
      B.nu κ p.N * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) * p.N⁻¹ := by
    have hC : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
      rcases le_or_gt 0 C₀ with hc | hc
      · rw [abs_of_nonneg hc]
      · have h1 : C₀ * Real.log p.N ^ C₀ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
        have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
        linarith
    have h1 : G0 ≤ B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
      rw [hG0]
      refine max_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC henv0) (by positivity)
    calc G0 / (p.N * l) ≤ B.nu κ p.N * l *
          (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) / (p.N * l) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = B.nu κ p.N * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) * p.N⁻¹ := by
          field_simp
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hF2 : (p.gammaStar + K.CX) ^ e4 ≤ 2 ^ e4 * p.gauge Cg ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hF1 : Kc ≤ KT * (1 + J₁) * p.gauge Cg ^ (Mβ + 1) := by
    rw [hKc', hAdef, hpM]
    have h1 : K.P ^ (Mβ + 1) ≤ p.gauge Cg ^ (Mβ + 1) := pow_le_pow_left₀ hP0 hPg _
    calc ((Mβ : ℝ) + 1) ^ 2 * ((1 + J₁) * K.P ^ (Mβ + 1) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) *
          ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ)
        = KT * (1 + J₁) * K.P ^ (Mβ + 1) := by rw [hKT]; ring
      _ ≤ KT * (1 + J₁) * p.gauge Cg ^ (Mβ + 1) := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hσg : 1 ≤ p.gauge Cg * B.sigma κ := by
    have h := mul_le_mul_of_nonneg_left hσP hg0
    rwa [mul_inv_cancel₀ (by linarith : p.gauge Cg ≠ 0)] at h
  have hlamPow : lam ^ m = Layer.lamPow p m := by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hlp : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
  have hNinv : p.N ^ (-(1 : ℝ)) = p.N⁻¹ := Real.rpow_neg_one p.N
  have hX0 : 0 ≤ B.nu κ p.N * (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N⁻¹) := by
    positivity
  have step1 : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) +
      2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) ≤
      A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
        (B.nu κ p.N * (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N⁻¹)) := by
    have eq : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) +
        2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) =
        (3 * (2 ^ m * ((m : ℝ) + 1)) * C4) * Kc * (p.gammaStar + K.CX) ^ e4 *
          (G0 / (p.N * l)) * lam ^ m := by
      grind
    rw [eq, hlamPow]
    have ha0 : 0 ≤ 3 * (2 ^ m * ((m : ℝ) + 1)) * C4 := by positivity
    calc (3 * (2 ^ m * ((m : ℝ) + 1)) * C4) * Kc * (p.gammaStar + K.CX) ^ e4 *
          (G0 / (p.N * l)) * Layer.lamPow p m
        ≤ (3 * (2 ^ m * ((m : ℝ) + 1)) * C4) * (KT * (1 + J₁) * p.gauge Cg ^ (Mβ + 1)) *
            (2 ^ e4 * p.gauge Cg ^ e4) *
            (B.nu κ p.N * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) * p.N⁻¹) *
              Layer.lamPow p m := by
          apply mul_le_mul_of_nonneg_right _ hlp
          apply mul_le_mul _ hG0le (by positivity) (by positivity)
          apply mul_le_mul _ hF2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hF1 ha0
      _ = A₀ * p.gauge Cg ^ (Mβ + e4 + 1) * Real.log p.N ^ |C₀| *
            (B.nu κ p.N * (1 * envScale p R j t * Layer.lamPow p m * p.N⁻¹)) := by grind
      _ ≤ A₀ * p.gauge Cg ^ (Mβ + e4 + 1) * Real.log p.N ^ |C₀| *
            (B.nu κ p.N * ((p.gauge Cg * B.sigma κ) * envScale p R j t *
              Layer.lamPow p m * p.N⁻¹)) := by
          gcongr
      _ = A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
            (B.nu κ p.N * (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N⁻¹)) := by ring
  refine step1.trans ?_
  have hgp := hgpow (Mβ + e4 + 2)
  have hLa : p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀|
        ≤ Real.log p.N ^ (|Cg| * ((Mβ + e4 + 2 : ℕ) : ℝ)) * Real.log p.N ^ |C₀| :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; push_cast; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  rw [hNinv]
  calc A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
        (B.nu κ p.N * (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N⁻¹))
      = A₀ * (p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀|) *
          (B.nu κ p.N * (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N⁻¹)) := by linarith
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
          (B.nu κ p.N * (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N⁻¹)) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)
    _ = B.nu κ p.N * 1 * ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * B.sigma κ * envScale p R j t *
          Layer.lamPow p m * p.N⁻¹) := by ring
    _ ≤ B.nu κ p.N * l * ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * B.sigma κ * envScale p R j t *
          Layer.lamPow p m * p.N⁻¹) := by
        gcongr

/-- Row O4 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the advection Taylor source of piece `j` is
smooth and row O4 holds with exponent `-1`. -/
theorem row_O4 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O4).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m
          s .O4 (-1) := by
  obtain ⟨N1, h1⟩ := row_O4_s_pot_1_auxAdv g Pr β Cg
  obtain ⟨N3, h3⟩ := row_O3 g Pr β Cg
  refine ⟨max N1 N3, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C1, _, hC1⟩ := h1 m j hj C₀
  obtain ⟨C3, hC3⟩ := h3 m j hj C₀
  refine ⟨|C1| + |C3|, fun p hp hN κ B R K Nprev hH hA hjM hE s hs ↦ ?_⟩
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hN
  have hN3 : N3 ≤ p.N := (le_max_right _ _).trans hN
  have hAdv := hC1 p hp hN1 R K Nprev hH hA hjM hE s hs
  obtain ⟨hHs, hHb⟩ := hC3 p hp hN3 R K Nprev hH hA hjM hE s hs
  obtain ⟨_, hNpos, hlog1, -, -, -, -, hν0, hσ0, -, -⟩ := row_O3_s_unq_1_aux1 p R K Nprev Cg hH s hs
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  refine ⟨fun l q ↦ (src_rows_smooth_ring Pr β Cg p hp R K Nprev hH j hj s hs).2 .O4 l q, ?_⟩
  intro l q
  have henv0 : 0 ≤ envScale p R j s := by
    unfold envScale
    have := (hA s hs).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hY : 0 ≤ B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(1 : ℝ)) := by
    have : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ p.N ^ (-(1 : ℝ)) := Real.rpow_nonneg hNpos.le _
    positivity
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
  have key : ∀ Ci : ℝ, |Ci| ≤ |C1| + |C3| →
      B.nu κ p.N * l * (Ci * Real.log p.N ^ Ci * B.sigma κ * envScale p R j s *
        Layer.lamPow p m * p.N ^ (-(1 : ℝ))) ≤
      B.nu κ p.N * l * (|Ci| * Real.log p.N ^ (|C1| + |C3|) * B.sigma κ * envScale p R j s *
        Layer.lamPow p m *
        p.N ^ (-(1 : ℝ))) := by
    intro Ci hCi
    have h1 : Ci * Real.log p.N ^ Ci ≤ |Ci| * Real.log p.N ^ (|C1| + |C3|) :=
      calc Ci * Real.log p.N ^ Ci ≤ |Ci| * Real.log p.N ^ Ci :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hlog0 _)
        _ ≤ |Ci| * Real.log p.N ^ (|C1| + |C3|) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hlog1 ((le_abs_self _).trans hCi))
              (abs_nonneg _)
    calc B.nu κ p.N * l * (Ci * Real.log p.N ^ Ci * B.sigma κ * envScale p R j s *
        Layer.lamPow p m * p.N ^ (-(1 : ℝ)))
        = B.nu κ p.N * l * ((Ci * Real.log p.N ^ Ci) *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(1 : ℝ)))) := by ring
      _ ≤ B.nu κ p.N * l * ((|Ci| * Real.log p.N ^ (|C1| + |C3|)) *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hY) hνl
      _ = _ := by ring
  have hpos : ∀ Ci : ℝ, 0 ≤
      B.nu κ p.N * l * (|Ci| * Real.log p.N ^ (|C1| + |C3|) * B.sigma κ * envScale p R j s *
      Layer.lamPow p m * p.N ^ (-(1 : ℝ))) := by
    intro Ci
    have : 0 ≤ |Ci| * Real.log p.N ^ (|C1| + |C3|) := by positivity
    calc (0 : ℝ) = B.nu κ p.N * l *
          (0 * (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(1 : ℝ)))) := by ring
      _ ≤ B.nu κ p.N * l * ((|Ci| * Real.log p.N ^ (|C1| + |C3|)) *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hY) hνl
      _ = _ := by ring
  have hb1 : Analysis.cnorm m ((Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l q s) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (|C1| * Real.log p.N ^ (|C1| + |C3|) * B.sigma κ * envScale p R j s *
        Layer.lamPow p m * p.N ^ (-(1 : ℝ)))) :=
    (hAdv l q).2.trans (ENNReal.ofReal_le_ofReal (key C1 (by linarith [abs_nonneg C3])))
  have hb3 : Analysis.cnorm m ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O3).g l q s) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (|C3| * Real.log p.N ^ (|C1| + |C3|) * B.sigma κ * envScale p R j s *
        Layer.lamPow p m * p.N ^ (-(1 : ℝ)))) :=
    (hHb l q).trans (ENNReal.ofReal_le_ofReal (key C3 (by linarith [abs_nonneg C1])))
  have hsum := Layer.cnorm_add_le_ofReal (hAdv l q).1 ((hHs l q).neg) (hpos C1) (hpos C3) hb1
    (Layer.cnorm_neg_le (hpos C3) hb3)
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  · have e : (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O4).g l q s = fun x ↦
        (Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l q s x +
          -((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O3).g l q s x) := by
      funext x
      change (if l ≤ max (max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L)
            (pieceFam Pr p R Nprev j j).om.L then
          (Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l q s x else 0) +
        (if l ≤ max (max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L)
            (pieceFam Pr p R Nprev j j).om.L then
          -((Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s x) else 0) = _
      rw [max_self, max_self, ite_eq_left hlL, ite_eq_left hlL]
      rfl
    change Analysis.cnorm m _ ≤ _
    rw [e]
    refine hsum.trans (le_of_eq ?_)
    unfold rowRhsOm
    congr 1
    ring
  · have e : (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O4).g l q s = fun _ ↦ 0 := by
      funext x
      change (if l ≤ max (max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L)
            (pieceFam Pr p R Nprev j j).om.L then
          (Def46r.FtO_advectBg B R p.N (pieceFam Pr p R Nprev j) j).g l q s x else 0) +
        (if l ≤ max (max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L)
            (pieceFam Pr p R Nprev j j).om.L then
          -((Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s x) else 0) = 0
      rw [max_self, max_self, ite_eq_right hlL, ite_eq_right hlL, add_zero]
    change Analysis.cnorm m _ ≤ _
    rw [e]
    exact Layer.cnorm_zero_fun_le m _

/-- Mixed partial derivatives pull out constant factors. -/
private theorem row_O5_s_unq_1_aux_mixedConstMul (a b : ℕ) (c : ℝ) (f : R2 → ℝ) (x : R2) :
    Analysis.mixedPartial a b (fun y ↦ c * f y) x = c * Analysis.mixedPartial a b f x := by
  simp only [Analysis.mixedPartial, Analysis.iterPartial_const_mul]

/-- Core bound of the stretching coefficient: `-(TU TR) - μ (TC - 1)` is smooth with `C^i` norm on
the ball of radius `ℓ'` at most an explicit constant times `P ^ (M + 2) ℓ' λ ^ i`, given that it
vanishes at the node. -/
private theorem row_O5_s_unq_1_auxHcore (m M : ℕ) (TU TR TC : R2 → ℝ) (μ JU JR JC CT C1 P r0 Bq : ℝ)
    (hTUs : ContDiff ℝ ∞ TU) (hTRs : ContDiff ℝ ∞ TR) (hTCs : ContDiff ℝ ∞ TC) (hTU0 : TU 0 = 0)
    (hTC0 : TC 0 = 1)
    (hmu : |μ| ≤ P) (hCT : 0 ≤ CT) (hC1 : 0 ≤ C1) (hBq : 0 ≤ Bq) (hr0 : 0 < r0) (hP1 : 1 ≤ P)
    (hJU0 : 0 ≤ JU) (hJUP : JU ≤ P ^ (M + 1)) (hJR : JR = Bq) (hJC : JC = 2 * r0 * Bq)
    (hTUm : Analysis.cnormOn (Metric.ball (0 : R2) 1) m TU ≤ ENNReal.ofReal (CT * JU))
    (hTRm : Analysis.cnormOn (Metric.ball (0 : R2) 1) m TR ≤ ENNReal.ofReal (CT * JR))
    (hTCm : Analysis.cnormOn (Metric.ball (0 : R2) 1) m TC ≤ ENNReal.ofReal (CT * JC))
    (hTU1 : Analysis.cnormOn (Metric.ball (0 : R2) 1) 1 TU ≤ ENNReal.ofReal (C1 * JU))
    (hTR1 : Analysis.cnormOn (Metric.ball (0 : R2) 1) 1 TR ≤ ENNReal.ofReal (C1 * JR))
    (hTC1 : Analysis.cnormOn (Metric.ball (0 : R2) 1) 1 TC ≤ ENNReal.ofReal (C1 * JC))
    (ℓ' lam : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) (hlam : 1 ≤ lam) (hlamℓ : 1 ≤ lam * ℓ') :
    ContDiff ℝ ∞ (fun x ↦ -(TU x * TR x) - μ * (TC x - 1)) ∧
      ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i (fun x ↦
        -(TU x * TR x) - μ * (TC x - 1)) ≤
        ENNReal.ofReal (((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) * P ^
          (M + 2) * ℓ' * lam ^ i) := by
  have hB1o : IsOpen (Metric.ball (0 : R2) 1) := Metric.isOpen_ball
  have hJC0 : 0 ≤ JC := by rw [hJC]; positivity
  have hJR0 : 0 ≤ JR := by rw [hJR]; exact hBq
  have hhs : ContDiff ℝ ∞ (fun x ↦ -(TU x * TR x) - μ * (TC x - 1)) :=
    ((hTUs.mul hTRs).neg).sub (contDiff_const.mul (hTCs.sub contDiff_const))
  have hbound : ∀ (n : ℕ) (C : ℝ), 0 ≤ C →
      Analysis.cnormOn (Metric.ball (0 : R2) 1) n TU ≤ ENNReal.ofReal (C * JU) →
      Analysis.cnormOn (Metric.ball (0 : R2) 1) n TR ≤ ENNReal.ofReal (C * JR) →
      Analysis.cnormOn (Metric.ball (0 : R2) 1) n TC ≤ ENNReal.ofReal (C * JC) →
      Analysis.cnormOn (Metric.ball (0 : R2) 1) n (fun x ↦ -(TU x * TR x) - μ * (TC x - 1)) ≤
        ENNReal.ofReal (2 ^ n * (C * JU) * (C * JR) + P * (C * JC + 1)) := by
    intro n C hC hU hR hCC
    have hprod := Evolution.cnormOn_mul_le hB1o hTUs.contDiffOn hTRs.contDiffOn (by positivity)
        (by positivity) hU hR
    have hneg : Analysis.cnormOn (Metric.ball (0 : R2) 1) n (fun x ↦ -(TU x * TR x)) ≤
        ENNReal.ofReal (2 ^ n * (C * JU) * (C * JR)) := by
      have := Evolution.cnormOn_const_mul_le (S := Metric.ball (0 : R2) 1) (-1) hprod
      rw [abs_neg, abs_one, one_mul] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; funext x; ring
    have hone : Analysis.cnormOn (Metric.ball (0 : R2) 1) n (fun _ ↦ (1 : ℝ)) ≤
        ENNReal.ofReal 1 := by
      have := Evolution.cnormOn_const_le (Metric.ball (0 : R2) 1) n (1 : ℝ); rwa [abs_one] at this
    have hsub : Analysis.cnormOn (Metric.ball (0 : R2) 1) n (fun x ↦ TC x - 1) ≤
        ENNReal.ofReal (C * JC + 1) :=
      Evolution.cnormOn_sub_le hB1o hTCs.contDiffOn contDiffOn_const (by positivity)
        zero_le_one hCC hone
    have hmuT : Analysis.cnormOn (Metric.ball (0 : R2) 1) n (fun x ↦ μ * (TC x - 1)) ≤
        ENNReal.ofReal (P * (C * JC + 1)) :=
      (Evolution.cnormOn_const_mul_le (S := Metric.ball (0 : R2) 1) μ hsub).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmu (by positivity)))
    exact Evolution.cnormOn_sub_le hB1o ((hTUs.mul hTRs).neg).contDiffOn
      (contDiff_const.mul (hTCs.sub contDiff_const)).contDiffOn (by positivity)
        (by positivity) hneg hmuT
  have hKm := hbound m CT hCT hTUm hTRm hTCm
  have hK1 := hbound 1 C1 hC1 hTU1 hTR1 hTC1
  have hPM1 : P ^ (M + 1) ≤ P ^ (M + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hPM0 : P ≤ P ^ (M + 2) := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ (M + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hA : (2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) ≤
      ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) / 4 := by
    have hpos : 0 ≤ (2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) := by positivity
    have h21 : (1 : ℝ) ≤ 2 * r0 + 1 := by linarith
    calc (2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1)
        ≤ (2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) * (2 * r0 + 1) :=
          le_mul_of_one_le_right hpos h21
      _ = _ := by ring
  have hBc : (CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1) ≤
      ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) / 4 := by
    have hc1 : (1 : ℝ) ≤ CT + C1 + 1 := by linarith
    have h2m : (1 : ℝ) ≤ 2 ^ m + 4 := by linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
    have hcc : CT + C1 + 1 ≤ (2 ^ m + 4) * (CT + C1 + 1) ^ 2 := by
      calc CT + C1 + 1 = 1 * ((CT + C1 + 1) * 1) := by ring
        _ ≤ (2 ^ m + 4) * ((CT + C1 + 1) * (CT + C1 + 1)) := by gcongr
        _ = (2 ^ m + 4) * (CT + C1 + 1) ^ 2 := by ring
    calc (CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1) ≤
          ((2 ^ m + 4) * (CT + C1 + 1) ^ 2) * (2 * r0 + 1) * (Bq + 1) := by
          gcongr
      _ = _ := by ring
  have hdom : ∀ (n : ℕ) (C : ℝ), 0 ≤ C → C ≤ CT + C1 + 1 → (2 : ℝ) ^ n ≤ 2 ^ m + 4 →
      2 * (2 ^ n * (C * JU) * (C * JR) + P * (C * JC + 1)) ≤
        ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) * P ^ (M + 2) := by
    intro n C hC hCle h2n
    have h1 : 2 ^ n * (C * JU) * (C * JR) ≤ (2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) *
        P ^ (M + 2) := by
      have hu : C * JU ≤ (CT + C1 + 1) * P ^ (M + 2) :=
        mul_le_mul hCle (hJUP.trans hPM1) hJU0 (by positivity)
      have hr : C * JR ≤ (CT + C1 + 1) * (Bq + 1) :=
        mul_le_mul hCle (by rw [hJR]; linarith) hJR0 (by positivity)
      calc 2 ^ n * (C * JU) * (C * JR) ≤ (2 ^ m + 4) * ((CT + C1 + 1) * P ^ (M + 2)) *
            ((CT + C1 + 1) * (Bq + 1)) := by
            gcongr
        _ = (2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) * P ^ (M + 2) := by ring
    have h2 : P * (C * JC + 1) ≤ P ^ (M + 2) * ((CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1)) := by
      have e1 : 2 * r0 * Bq + 1 ≤ (2 * r0 + 1) * (Bq + 1) := by nlinarith [hr0, hBq]
      have e2 : C * (2 * r0 * Bq) ≤ (CT + C1 + 1) * (2 * r0 * Bq) :=
        mul_le_mul_of_nonneg_right hCle (by positivity)
      have h3 : C * JC + 1 ≤ (CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1) := by
        rw [hJC]
        calc C * (2 * r0 * Bq) + 1 ≤ (CT + C1 + 1) * (2 * r0 * Bq) +
              (CT + C1 + 1) * 1 := by linarith
          _ = (CT + C1 + 1) * (2 * r0 * Bq + 1) := by ring
          _ ≤ (CT + C1 + 1) * ((2 * r0 + 1) * (Bq + 1)) :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
          _ = (CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1) := by ring
      exact mul_le_mul hPM0 h3 (by positivity) (by positivity)
    have hPp : 0 ≤ P ^ (M + 2) := by positivity
    calc 2 * (2 ^ n * (C * JU) * (C * JR) + P * (C * JC + 1))
        ≤ 2 * ((2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) * P ^ (M + 2) +
            P ^ (M + 2) * ((CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
      _ = 2 * ((2 ^ m + 4) * ((CT + C1 + 1) ^ 2) * (Bq + 1) +
          (CT + C1 + 1) * (2 * r0 + 1) * (Bq + 1)) *
            P ^ (M + 2) := by ring
      _ ≤ 2 * (((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) / 4 +
            ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) / 4) * P ^ (M + 2) := by
          apply mul_le_mul_of_nonneg_right _ hPp
          linarith
      _ = _ := by ring
  have hKh0 : 0 ≤ ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) * P ^
      (M + 2) := by positivity
  have hKm' : Analysis.cnormOn (Metric.ball (0 : R2) 1) m (fun x ↦
      -(TU x * TR x) - μ * (TC x - 1)) ≤
      ENNReal.ofReal (((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) *
        P ^ (M + 2)) :=
    hKm.trans (ENNReal.ofReal_le_ofReal (by
      have := hdom m CT hCT (by linarith) (by linarith)
      linarith))
  have hK1' : 2 * (2 ^ 1 * (C1 * JU) * (C1 * JR) + P * (C1 * JC + 1)) ≤
      ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) * P ^ (M + 2) :=
    hdom 1 C1 hC1 (by linarith) (by linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := m)])
  have hgrad : ∀ x ∈ Metric.ball (0 : R2) 1,
      ‖fderiv ℝ (fun x ↦ -(TU x * TR x) - μ * (TC x - 1)) x‖ ≤
      ((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) * P ^ (M + 2) := by
    intro x hx
    refine (row_O4_s_asm_4_aux_p6Op _).trans ?_
    have hi : ∀ i : Fin 2, ‖fderiv ℝ (fun x ↦ -(TU x * TR x) - μ * (TC x - 1)) x (e i)‖ ≤
        2 ^ 1 * (C1 * JU) * (C1 * JR) + P * (C1 * JC + 1) := by
      intro i
      rw [Real.norm_eq_abs]
      have := Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hK1 [i] (by simp) x hx
      simpa [iteratedPartialDeriv_word, PDE.partialDeriv, e] using this
    linarith [hi 0, hi 1]
  have hlin : ∀ y ∈ Metric.ball (0 : R2) 1, |(fun x ↦ -(TU x * TR x) - μ * (TC x - 1)) y| ≤
      (((2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * r0 + 1) * 4) * P ^ (M + 2)) * ‖y‖ := by
    intro y hy
    have hc := (convex_ball (0 : R2) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hhs.differentiable (by simp)).differentiableAt) hgrad
        (Metric.mem_ball_self one_pos) hy
    simp only [hTU0, hTC0, zero_mul, neg_zero, sub_self, mul_zero, sub_zero] at hc
    simpa [Real.norm_eq_abs] using hc
  have hsubB : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) 1 := Metric.ball_subset_ball hℓ1
  have hgr := Layer.cnormOn_graded_of_nodeVanishing (imax := m) hℓ hlam hlamℓ hKh0
    (fun y hy ↦ hlin y (hsubB hy))
    (fun i _ hi ↦ (Analysis.cnormOn_mono_set hsubB _ _).trans
      ((Evolution.cnormOn_mono_order hi _).trans hKm'))
  refine ⟨hhs, fun i hi ↦ (hgr i hi).trans (le_of_eq ?_)⟩
  ring_nf

/-- The stretching coefficient of row O5 is smooth with `C^i` norm on the ball of radius `ℓ'` at
most `KH gauge ^ (M + 2) ℓ' λ ^ i`. -/
private theorem row_O5_s_unq_1_auxH (g : RingGeom) (M m : ℕ) :
    ∃ KH : ℝ, 0 ≤ KH ∧
    ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∀ s ∈ Icc B.tIn B.τ, ∀ (ℓ' lam : ℝ), 0 < ℓ' → ℓ' ≤ 1 → 1 ≤ lam → 1 ≤ lam * ℓ' →
        ContDiff ℝ ∞ (fun x ↦ -(B.PMU M s x 1 * B.PMinvR M s x) -
          B.mu s * (B.PMrcOverR M s x - 1)) ∧
        ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i
            (fun x ↦ -(B.PMU M s x 1 * B.PMinvR M s x) - B.mu s * (B.PMrcOverR M s x - 1)) ≤
          ENNReal.ofReal (KH * p.gauge Cg ^ (M + 2) * ℓ' * lam ^ i) := by
  obtain ⟨Bq, hBq, hq⟩ := row_O4_s_pot_1_aux_radInv g M
  obtain ⟨CT, hCT, hT⟩ := Evolution.cnormOn_taylorTrunc_le M m 1
  obtain ⟨C1, hC1, hT1⟩ := Evolution.cnormOn_taylorTrunc_le M 1 1
  have hr0 : 0 < g.r₀ := g.r₀_pos
  refine ⟨(2 ^ m + 4) * (CT + C1 + 1) ^ 2 * (Bq + 1) * (2 * g.r₀ + 1) * 4, by positivity,
    fun p κ B R K Nprev Cg hH hM s hs ℓ' lam hℓ hℓ1 hlam hlamℓ ↦ ?_⟩
  have hG := hH.gauge
  have hP1 : 1 ≤ p.gauge Cg := by have := hG.Aflat; linarith [this.1, this.2]
  have hKP1 : 1 ≤ K.P := K.P_one
  have hKP : K.P ≤ p.gauge Cg := hG.P
  have hok := hH.wf.node_ok s hs
  obtain ⟨_, _, hqb⟩ := hq B s hok
  obtain ⟨hrc1, hrc2⟩ := row_O4_s_asm_4_aux_p6Rc B s hok
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) :=
    Metric.mem_ball_self (lt_min one_pos (by linarith))
  have hjetU : ∀ a b : ℕ, a + b ≤ M → |Analysis.mixedPartial a b (fun y ↦ B.U s y 1) 0| ≤
      K.P ^ (M + 1) := by
    intro a b hab
    exact Evolution.abs_iterPartial_le_of_cnormOn (by positivity) (hH.taylorU s hs 1 M hM) _
        (by simp; omega) 0
      (Metric.mem_ball_self (by norm_num))
  have hjetR : ∀ a b : ℕ, a + b ≤ M →
      |Analysis.mixedPartial a b (fun y ↦ (B.rad s y)⁻¹) 0| ≤ Bq := by
    intro a b hab
    exact Evolution.abs_iterPartial_le_of_cnormOn hBq hqb _ (by simp; omega) 0 h0S
  have hfC : (fun y ↦ B.rc s / B.rad s y) = fun y ↦ B.rc s * (B.rad s y)⁻¹ := by rfl
  have hjetC : ∀ a b : ℕ, a + b ≤ M → |Analysis.mixedPartial a b (fun y ↦ B.rc s / B.rad s y) 0| ≤
      2 * g.r₀ * Bq := by
    intro a b hab
    rw [hfC, row_O5_s_unq_1_aux_mixedConstMul, abs_mul]
    have hrcabs : |B.rc s| ≤ 2 * g.r₀ := by rw [abs_of_pos (by linarith)]; linarith
    exact mul_le_mul hrcabs (hjetR a b hab) (abs_nonneg _) (by positivity)
  have hpoly : ∀ f : R2 → ℝ, ContDiff ℝ ∞ (Analysis.taylorTrunc M f) := by
    intro f
    rw [Analysis.taylorTrunc_eq_sum_monom]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  have hTU0 : Analysis.taylorTrunc M (fun y ↦ B.U s y 1) 0 = 0 := by
    have := Analysis.D3_1_jet M (fun y ↦ B.U s y 1) 0 0
    have h0 : (fun y ↦ B.U s y 1) 0 = 0 := by
      change B.U s 0 1 = 0
      rw [hH.wf.restU s hs]; rfl
    simpa [Analysis.mixedPartial, iteratedPartialDeriv_word, h0] using this
  have hTC0 : Analysis.taylorTrunc M (fun y ↦ B.rc s / B.rad s y) 0 = 1 := by
    have := Analysis.D3_1_jet M (fun y ↦ B.rc s / B.rad s y) 0 0
    have h0 : (fun y ↦ B.rc s / B.rad s y) 0 = 1 := by
      change B.rc s / B.rad s 0 = 1
      have hr : B.rad s 0 = B.rc s := by rw [row_O4_s_asm_4_aux_p6Rad]; simp
      rw [hr]; exact div_self (ne_of_gt (by linarith))
    simpa [Analysis.mixedPartial, iteratedPartialDeriv_word, h0] using this
  have hcore := row_O5_s_unq_1_auxHcore m M (Analysis.taylorTrunc M (fun y ↦ B.U s y 1))
    (Analysis.taylorTrunc M (fun y ↦ (B.rad s y)⁻¹))
      (Analysis.taylorTrunc M (fun y ↦ B.rc s / B.rad s y))
    (B.mu s) (K.P ^ (M + 1)) Bq (2 * g.r₀ * Bq) CT C1 (p.gauge Cg) g.r₀ Bq
    (hpoly _) (hpoly _) (hpoly _) hTU0 hTC0 (hH.mu_gauge s hs) hCT hC1 hBq hr0 hP1 (by positivity)
    (pow_le_pow_left₀ (by linarith) hKP _) rfl rfl
    (hT _ _ (by positivity) hjetU) (hT _ _ hBq hjetR) (hT _ _ (by positivity) hjetC)
    (hT1 _ _ (by positivity) hjetU) (hT1 _ _ hBq hjetR) (hT1 _ _ (by positivity) hjetC)
    ℓ' lam hℓ hℓ1 hlam hlamℓ
  have hfun : (fun x ↦ -(B.PMU M s x 1 * B.PMinvR M s x) - B.mu s * (B.PMrcOverR M s x - 1)) =
      fun x ↦
        -(Analysis.taylorTrunc M (fun y ↦ B.U s y 1) x * Analysis.taylorTrunc M
          (fun y ↦ (B.rad s y)⁻¹) x) -
        B.mu s * (Analysis.taylorTrunc M (fun y ↦ B.rc s / B.rad s y) x - 1) := by rfl
  rw [hfun]
  exact hcore

/-- Gauge facts for row O5: `gauge ≥ 1`, `N > 0`, `log N ≥ 1`, `ν ≥ 0` and `σ ≥ 1 / gauge`. -/
private theorem row_O5_s_cyl_5_aux_gauge (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    1 ≤ p.gauge Cg ∧ 0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.nu κ p.N ∧ (p.gauge Cg)⁻¹ ≤ B.sigma κ := by
  have hG := hH.gauge
  set P := p.gauge Cg
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hN : 0 < p.N := p.N_pos
  have hP1 : 1 ≤ P := by
    have := hG.Aflat; linarith [this.1, this.2]
  have hP0 : 0 < P := by linarith
  obtain ⟨hk0, _, hPk⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hνdef : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσdef : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hA0 : 0 < B.Aflat := by linarith
  have hPinv : 0 < P⁻¹ := inv_pos.mpr hP0
  have hσ : P⁻¹ ≤ B.sigma κ := by
    rw [hσdef, Real.le_sqrt hPinv.le (mul_nonneg hk0.le hA0.le)]
    calc P⁻¹ ^ 2 = P⁻¹ * P⁻¹ := sq _
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hP1) hPinv.le
      _ ≤ κ * B.Aflat := by rw [mul_one]; exact hPk.trans (le_mul_of_one_le_right hk0.le hA1)
  exact ⟨hP1, hN, hlog, by rw [hνdef]; positivity, hσ⟩

/-- Past a threshold, `(log N) ^ Cg N ^ (-2β) ≤ 1/2`. -/
theorem row_O5_s_cyl_5_auxThr (β Cg : ℝ) : ∃ Nthr : ℝ, ∀ N : ℝ, Nthr ≤ N →
    Real.exp 1 ≤ N → 0 < β →
    Real.log N ^ Cg * N ^ (-(2 * β)) ≤ 1 / 2 := by
  by_cases hβ : 0 < β
  · obtain ⟨N0, hN0⟩ := Layer.piece_smooth_auxThr β Cg hβ
    refine ⟨N0, fun N hN hNe _ ↦ ?_⟩
    have h := hN0 N hN hNe
    have hN1 : 1 < N := lt_of_lt_of_le (by have := Real.add_one_lt_exp (one_ne_zero); linarith) hNe
    have hlog : 0 < Real.log N := Real.log_pos hN1
    set x := Real.log N ^ Cg * N ^ (-(2 * β))
    have hx0 : 0 ≤ x := mul_nonneg (Real.rpow_nonneg hlog.le _) (Real.rpow_nonneg (by linarith) _)
    have hPpos : 0 < Real.log N ^ Cg := Real.rpow_pos_of_pos hlog _
    by_cases hc : 1 ≤ Real.log N ^ Cg
    · have h2 : x ^ 2 ≤ 1 / 8 := by nlinarith
      nlinarith
    · push Not at hc
      have hN2 : N ^ (-(2 * β)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by linarith)
      have hx1 : x ≤ Real.log N ^ Cg := by nlinarith
      have h3 : x ^ 3 ≤ 1 / 8 := by nlinarith
      nlinarith [sq_nonneg (x - 1/2), sq_nonneg x, hx0]
  · exact ⟨0, fun N _ _ h ↦ absurd h hβ⟩

/-- Row O5 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the stretching source of piece `j` is smooth
and row O5 holds with exponent `-2β`. -/
theorem row_O5 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O5).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O5
          (-(2 * p.β)) := by
  obtain ⟨Nthr, hthr⟩ := row_O5_s_cyl_5_auxThr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨KH, hKH0, hHH⟩ := row_O5_s_unq_1_auxH g (Nat.ceil (1 / β ^ 2)) m
  refine ⟨2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / β ^ 2) : ℝ) + 5) * |Cg| + 1, ?_⟩
  intro p hβ hNthr κ B R K Nprev hH hA hjM hE s hs
  subst hβ
  obtain ⟨hP1, hN, hlog, hν0, hσinv⟩ := row_O5_s_cyl_5_aux_gauge p R K Nprev Cg hH
  have hG := hH.gauge
  set P := p.gauge Cg
  set L := Real.log p.N
  have hP0 : 0 < P := by linarith
  have hPL : P = L ^ Cg := rfl
  have hL0 : 0 < L := by linarith
  have hMeq : p.M = Nat.ceil (1 / p.β ^ 2) := rfl
  have hwin : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  have hrow0 : ∀ (l : ℕ) (q : Fin 2),
      (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O5).g l q s =
      fun x ↦ (-(B.PMU p.M s x 1 * B.PMinvR p.M s x) - B.mu s * (B.PMrcOverR p.M s x - 1)) *
        (if q =
          0 then
          -(piece Pr p R Nprev j).om.g l 1 s x else (piece Pr p R Nprev j).om.g l 0 s x) := by
    intro l q; funext x; rfl
  have hrow : ∀ (l : ℕ) (q : Fin 2), ∃ (q' : Fin 2) (ε : ℝ), |ε| = 1 ∧
      (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O5).g l q s =
      fun x ↦ (-(B.PMU p.M s x 1 * B.PMinvR p.M s x) - B.mu s * (B.PMrcOverR p.M s x - 1)) *
        (ε * (piece Pr p R Nprev j).om.g l q' s x) := by
    intro l q
    rw [hrow0]
    fin_cases q
    · refine ⟨1, -1, by norm_num, ?_⟩
      funext x; simp
    · refine ⟨0, 1, by norm_num, ?_⟩
      funext x; simp
  have hsm := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj s hs
  have hb0 := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1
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
  have hlamℓ : 1 ≤ lam * ℓ' := by nlinarith
  have hlampow : ∀ i : ℕ, Layer.lamPow p i = lam ^ i := by
    intro i; rw [hlamdef, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  obtain ⟨hhs, hhb⟩ := hHH p R K Nprev Cg hH (hMeq ▸ hwin) s hs ℓ' lam hℓ0 hℓ1 hlam1 hlamℓ
  rw [← hMeq] at hhs hhb
  constructor
  · intro l q
    obtain ⟨q', ε, -, hfun⟩ := hrow l q
    rw [hfun]
    exact hhs.mul (contDiff_const.mul (hsm l q').2.1.1)
  intro l q
  obtain ⟨q', ε, hε, hfun⟩ := hrow l q
  rw [hfun]
  change Analysis.cnorm m (fun x ↦
      (-(B.PMU p.M s x 1 * B.PMinvR p.M s x) - B.mu s * (B.PMrcOverR p.M s x - 1)) *
      (ε * (piece Pr p R Nprev j).om.g l q' s x)) ≤
    rowRhsOm p κ B R (2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) * |Cg| + 1) j m
      s l (-(2 * p.β))
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have h0 :
        (fun x ↦ (-(B.PMU p.M s x 1 * B.PMinvR p.M s x) - B.mu s * (B.PMrcOverR p.M s x - 1)) *
        (ε * (piece Pr p R Nprev j).om.g 0 q' s x)) = fun _ ↦ 0 := by cas
    rw [h0, Analysis.cnorm_zero]; exact bot_le
  set gg := fun x ↦ ε * (piece Pr p R Nprev j).om.g l q' s x
  have hggs : ContDiff ℝ ∞ gg := contDiff_const.mul (hsm l q').2.1.1
  have hE0 : 0 ≤ envScale p R j s := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA s hs).1 (Real.rpow_pos_of_pos hN _).le)
        (Real.rpow_pos_of_pos hN _).le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set Bg := B.nu κ p.N * l * (|C₀| * L ^ |C₀| * envScale p R j s) with hBgdef
  have hBg0 : 0 ≤ Bg := by positivity
  have hgb : ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i gg ≤
      ENNReal.ofReal (Bg * lam ^ i) := by
    intro i hi
    have henv := (hE j hj le_rfl i (by omega) s hs l q').2
    have henv' : Analysis.cnorm i ((piece Pr p R Nprev j).om.g l q' s) ≤
        ENNReal.ofReal (B.nu κ p.N * l * (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p i)) :=
          henv
    have hb1 : B.nu κ p.N * l * (C₀ * L ^ C₀ * envScale p R j s * Layer.lamPow p i) ≤
        Bg * lam ^ i := by
      rw [hlampow, hBgdef]
      have hi1 : C₀ * L ^ C₀ ≤ |C₀| * L ^ |C₀| :=
        calc C₀ * L ^ C₀ ≤ |C₀| * L ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _)
              (Real.rpow_nonneg hL0.le _)
          _ ≤ |C₀| * L ^ |C₀| :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (abs_nonneg _)
      have h2 : C₀ * L ^ C₀ * envScale p R j s * lam ^ i ≤
          |C₀| * L ^ |C₀| * envScale p R j s * lam ^ i := by
        gcongr
      calc B.nu κ p.N * l * (C₀ * L ^ C₀ * envScale p R j s * lam ^ i)
          ≤ B.nu κ p.N * l * (|C₀| * L ^ |C₀| * envScale p R j s * lam ^ i) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hν0 hl0)
        _ = B.nu κ p.N * l * (|C₀| * L ^ |C₀| * envScale p R j s) * lam ^ i := by ring
    have hcn : Analysis.cnorm i gg ≤ ENNReal.ofReal (Bg * lam ^ i) := by
      have h := row_O3_s_unq_1_aux2 (c := ε) henv'
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hε, one_mul]
      exact max_le hb1 (by positivity)
    calc Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i gg ≤ Analysis.cnorm i gg := by
          rw [← Analysis.cnormOn_univ]; exact Analysis.cnormOn_mono_set (subset_univ _) _ _
      _ ≤ ENNReal.ofReal (Bg * lam ^ i) := hcn
  have hSo : IsOpen (Metric.ball (0 : R2) ℓ') := Metric.isOpen_ball
  have hA0 : 0 ≤ KH * P ^ (p.M + 2) * ℓ' := by positivity
  have hprod := Layer.cnormOn_mul_le_graded hSo (n := m) hhs.contDiffOn hggs.contDiffOn hA0
      hBg0 hlam1 hhb hgb
  obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
  have hsuppg : tsupport gg ⊆ Metric.ball (0 : R2) ℓ' :=
    (closure_mono (Function.support_mul_subset_right _ _)).trans ((hrows j hj l q').2.1.trans hseed)
  have hsupp : tsupport (fun x ↦
      (-(B.PMU p.M s x 1 * B.PMinvR p.M s x) - B.mu s * (B.PMrcOverR p.M s x - 1)) * gg x)
      ⊆ Metric.ball (0 : R2) ℓ' :=
    (closure_mono (Function.support_mul_subset_right _ _)).trans hsuppg
  have hrowsm : ContDiff ℝ m (fun x ↦
      (-(B.PMU p.M s x 1 * B.PMinvR p.M s x) - B.mu s * (B.PMrcOverR p.M s x - 1)) * gg x) :=
    (hhs.mul hggs).of_le (by exact_mod_cast le_top)
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsupp]
  refine hprod.trans (ENNReal.ofReal_le_ofReal ?_)
  have hℓP : ℓ' ≤ P * p.N ^ (-(2 * p.β)) := by
    rw [hℓ'def, hell]; exact mul_le_mul_of_nonneg_right hγP (Real.rpow_pos_of_pos hN _).le
  set Cfin : ℝ := 2 ^ m * KH * |C₀| + |C₀| + ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 5) *
      |Cg| + 1 with hCfin
  have hpow : P ^ (p.M + 4) * L ^ |C₀| ≤ L ^ Cfin := by
    rw [hPL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have : ((p.M : ℕ) : ℝ) = (Nat.ceil (1 / p.β ^ 2) : ℝ) := by rw [hMeq]
    push_cast
    rw [this, hCfin]
    have hc0 : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) := Nat.cast_nonneg _
    have h2m : (0 : ℝ) ≤ 2 ^ m * KH * |C₀| := by positivity
    nlinarith [le_abs_self Cg, abs_nonneg Cg, abs_nonneg C₀, hc0, h2m]
  have hCpos : 0 < Cfin := by positivity
  have hlamm : lam ^ m = Layer.lamPow p m := (hlampow m).symm
  have hPσ : 1 ≤ P * B.sigma κ := by
    have := mul_le_mul_of_nonneg_left hσinv hP0.le
    rwa [mul_inv_cancel₀ hP0.ne'] at this
  have hσ0 : 0 ≤ B.sigma κ := le_trans (by positivity) hσinv
  calc 2 ^ m * (KH * P ^ (p.M + 2) * ℓ') * Bg * lam ^ m
      ≤ 2 ^ m * (KH * P ^ (p.M + 2) * (P * p.N ^ (-(2 * p.β)))) * Bg * lam ^ m := by gcongr
    _ = B.nu κ p.N * l * (1 * ((2 ^ m * KH * |C₀|) * (P ^ (p.M + 3) * L ^ |C₀|)) *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by grind
    _ ≤ B.nu κ p.N * l * ((P * B.sigma κ) * ((2 ^ m * KH * |C₀|) * (P ^ (p.M + 3) * L ^ |C₀|)) *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        have hE' : 0 ≤ Layer.lamPow p m := (Real.rpow_pos_of_pos hN _).le
        gcongr
    _ = B.nu κ p.N * l * ((2 ^ m * KH * |C₀|) * (P ^ (p.M + 4) * L ^ |C₀|) * B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by ring
    _ ≤ B.nu κ p.N * l * (Cfin * L ^ Cfin * B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        have h3 : (2 ^ m * KH * |C₀|) * (P ^ (p.M + 4) * L ^ |C₀|) ≤ Cfin * L ^ Cfin :=
          mul_le_mul
            (by rw [hCfin]; linarith [abs_nonneg C₀,
                 mul_nonneg (by positivity : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) + 5)
                 (abs_nonneg Cg)]) hpow
            (by positivity) hCpos.le
        have hE' : 0 ≤ Layer.lamPow p m := (Real.rpow_pos_of_pos hN _).le
        gcongr

end Layer
end Ring
end EulerBlowup
