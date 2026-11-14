/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus

public import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen

/-!
# Row O8 of the source table

Under the hypotheses of the other rows, the phase-curvature torque source of piece `j` is smooth
and row O8 of the vorticity table holds with exponent `-2β` (`row_O8`). Rows G1, G3, G4 and O1 are
in `EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen`.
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

/-- The number fact `2 (8/7)³ ≤ 3`. -/
private theorem row_O8_aux_num : 2 * (8 / 7 : ℝ) ^ 3 ≤ 3 := by norm_num

set_option maxHeartbeats 400000 in
-- 245592 heartbeats: 24 `positivity`, 11 `simp`, 11 `linarith`; 261-line proof, 11-line statement
/-- Row O8 of the vorticity table: under the same hypotheses the phase-curvature torque source of
piece `j` is smooth and row O8 holds with exponent `-2β`. -/
theorem row_O8 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O8).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O8
          (-(2 * p.β)) := by
  refine ⟨0, fun m j hj C₀ ↦ ⟨3 * 2 ^ m * (|C₀| + 1) + |C₀| + 7 * |Cg| + 1, ?_⟩⟩
  intro p hβ _ κ B R K Nprev hS hA hjM hE t ht
  refine ⟨(src_rows_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht).2 RowOmega.O8, ?_⟩
  intro l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := 3 * 2 ^ m * (|C₀| + 1) + |C₀| + 7 * |Cg| + 1 with hCdef
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hC1 : 1 ≤ C := by
    have := abs_nonneg C₀; have := abs_nonneg Cg
    have : 0 ≤ 2 ^ m * (|C₀| + 1) := by positivity
    linarith
  change Analysis.cnorm m ((Def46r.FtO_torqueCurv B R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
    ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * B.sigma κ * envScale p R j t *
      Layer.lamPow p m * p.N ^ (-(2 * p.β))))
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  obtain ⟨hfun, hhfun⟩ : ∃ hfun : R2 → ℝ, hfun = fun x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0 := ⟨_, rfl⟩
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  obtain ⟨s', c, hcoef, hcabs⟩ : ∃ (s' : Fin 2) (c : ℝ),
      ((Def46r.FtO_torqueCurv B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
        fun x ↦ c * ((piece Pr p R Nprev j).th.g l s' t x * hfun x)) ∧
        |c| = |B.kappaC t| * (p.N * l) := by
    have hNl : 0 ≤ p.N * l := by positivity
    rcases hs01 with rfl | rfl
    · refine ⟨1, B.kappaC t * (p.N * l), ?_, by rw [abs_mul, abs_of_nonneg hNl]⟩
      funext x
      rw [hhfun]
      simp [Def46r.FtO_torqueCurv, hZ, Layer.requad, Fin.sum_univ_two]
      ring
    · refine ⟨0, -(B.kappaC t * (p.N * l)), ?_, by rw [abs_neg, abs_mul, abs_of_nonneg hNl]⟩
      funext x
      rw [hhfun]
      simp [Def46r.FtO_torqueCurv, hZ, Layer.requad, Fin.sum_univ_two]
      ring
  rw [hcoef]
  obtain ⟨gθ, hgdef⟩ : ∃ gθ : R2 → ℝ, gθ = (piece Pr p R Nprev j).th.g l s' t := ⟨_, rfl⟩
  rw [← hgdef]
  have hgs : ContDiff ℝ ∞ gθ :=
    hgdef ▸ (piece_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht l s').1.1
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  have hgsupp : tsupport gθ ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) :=
    (hgdef ▸ ((hsupp1 j hj l s').1.trans hsupp2)).trans (Metric.ball_subset_ball (by
      have : 0 ≤ p.gammaStar * p.ell := by
        have hγ : 0 < p.gammaStar := by
          unfold Layer.LayerParams.gammaStar; have := hG.psi0_pos; positivity
        have hl : 0 < p.ell := p.ell_pos
        positivity
      linarith))
  have hXG : R.X t = Analysis.Poly.eval (R.Xt t) := rfl
  obtain ⟨hRs, hRvan⟩ := Layer.poly_sub_linear_high_deriv_eq_zero (R.Xt t)
  have hDX : Differentiable ℝ (R.X t) := by rw [hXG]; exact Analysis.R10_propagator_aux1 _
  have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (R.X t)) := by
    rw [Analysis.taylorTrunc_eq_sum_monom]
    exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
      (Analysis.monom_differentiable _ _).const_mul _
  have hheq : hfun = iteratedPartialDeriv [0]
      (fun x ↦ Analysis.Poly.eval (R.Xt t) x -
        Analysis.taylorTrunc 1 (Analysis.Poly.eval (R.Xt t)) x) := by
    funext x
    rw [hhfun, ← hXG]
    change pd 0 (R.X t) x - pd 0 (R.X t) 0 =
      ∂[0] (fun x ↦ R.X t x - Analysis.taylorTrunc 1 (R.X t) x) x
    have : (fun x ↦ R.X t x - Analysis.taylorTrunc 1 (R.X t) x) =
        fun x ↦ R.X t x + (-1) * Analysis.taylorTrunc 1 (R.X t) x := by
      funext y; ring
    rw [this, Analysis.partialDeriv_add hDX (hDT.const_mul _), Analysis.partialDeriv_const_mul]
    beta_reduce
    rw [Analysis.partialDeriv_taylorTrunc_one]
    simp [pd, PDE.partialDeriv, e]
    ring
  have hhs : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [hheq]; exact contDiff_top_iteratedPartialDeriv hRs [0]
  have hHX := (hS.phase t ht).hx
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hCX := K.CX_pos
  have hB : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v hfun y| ≤ K.CX * ℓ' ^ (max (1 - v.length) 0) := by
    intro v _ y hy
    rw [hheq, ← Analysis.iterPartial_append]
    rcases Nat.lt_or_ge (p.M + 2) (v.length + 1) with hbig | hsmall
    · rw [hRvan (v ++ [0]) (by simp; omega) y, abs_zero]; positivity
    · have hnl := hHX.nonlin (v.length + 1) hsmall
      have := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) hnl
          (v ++ [0]) (by simp) y hy
      rw [show max (2 - (v.length + 1)) 0 = max (1 - v.length) 0 by omega] at this
      exact this
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  set A0 : ℝ := |C₀| * L ^ C₀ * envScale p R j t with hA0
  have hA00 : 0 ≤ A0 := by have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _; positivity
  have hAg : ∀ u : List (Fin 2), u.length ≤ m → ∀ y, |iteratedPartialDeriv u gθ y| ≤
      A0 * Layer.lamPow p u.length := by
    intro u hu y
    have h1 := (hE j hj le_rfl u.length (by omega) t ht l s').1
    simp only [pieces] at h1
    rw [← hgdef] at h1
    have h2 : Analysis.cnorm u.length gθ ≤ ENNReal.ofReal (A0 * Layer.lamPow p u.length) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have : 0 ≤ L ^ C₀ * envScale p R j t * Layer.lamPow p u.length := by
        have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _
        have := hlam u.length; positivity
      calc C₀ * Real.log p.N ^ C₀ * envScale p R j t * Layer.lamPow p u.length
          = C₀ * (L ^ C₀ * envScale p R j t * Layer.lamPow p u.length) := by rw [hLdef]; ring
        _ ≤ |C₀| * (L ^ C₀ * envScale p R j t * Layer.lamPow p u.length) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam u.length; positivity) h2 u le_rfl y
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hscale : ∀ a b : ℕ, a + b ≤ m →
      Layer.lamPow p a * ℓ' ^ (max (1 - b) 0) ≤
        p.gammaStar * (Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
    intro a b hab
    set k : ℕ := max (1 - b) 0
    have hk1 : k ≤ 1 := by omega
    have hkab : (a : ℝ) + 1 ≤ m + k := by
      have : a + 1 ≤ m + k := by omega
      exact_mod_cast this
    have hℓk : ℓ' ^ k = p.gammaStar ^ k * p.N ^ (-(2 * p.β) * k) := by
      rw [hℓ', mul_pow]; unfold Layer.LayerParams.ell
      rw [← Real.rpow_natCast (p.N ^ (-(2 * p.β))) k, ← Real.rpow_mul hNpos.le]
    rw [hℓk]
    unfold Layer.lamPow
    have hβ0 : 0 < p.β := p.β_pos
    calc p.N ^ (2 * p.β * a) * (p.gammaStar ^ k * p.N ^ (-(2 * p.β) * k))
        = p.gammaStar ^ k * p.N ^ (2 * p.β * a + -(2 * p.β) * k) := by
          rw [Real.rpow_add hNpos]; ring
      _ ≤ p.gammaStar ^ 1 * p.N ^ (2 * p.β * m + -(2 * p.β)) := by
          apply mul_le_mul (pow_le_pow_right₀ hγ1 hk1) _ (Real.rpow_nonneg hNpos.le _)
              (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          nlinarith
      _ = p.gammaStar * (p.N ^ (2 * p.β * m) * p.N ^ (-(2 * p.β))) := by
        rw [pow_one, Real.rpow_add hNpos]
  set Mb : ℝ := A0 * K.CX * (p.gammaStar * (Layer.lamPow p m * p.N ^ (-(2 * p.β)))) with hMb
  have hMb0 : 0 ≤ Mb := by
    have := hlam m; have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hprod : Analysis.cnorm m (fun x ↦ gθ x * hfun x) ≤ ENNReal.ofReal (2 ^ m * Mb) := by
    refine Layer.cnorm_mul_le_of_tsupport_subset (Metric.ball (0 : R2) (2 * ℓ')) m gθ hfun
      (fun a ↦ A0 * Layer.lamPow p a) (fun b ↦ K.CX * ℓ' ^ (max (1 - b) 0))
      (hgs.of_le (by exact_mod_cast le_top)) (hhs.of_le (by exact_mod_cast le_top)) hgsupp hAg hB
      (fun a ↦ by have := hlam a; positivity) Mb hMb0 ?_
    intro a b hab
    calc A0 * Layer.lamPow p a * (K.CX * ℓ' ^ (max (1 - b) 0))
        = A0 * K.CX * (Layer.lamPow p a * ℓ' ^ (max (1 - b) 0)) := by ring
      _ ≤ A0 * K.CX * (p.gammaStar * (Layer.lamPow p m * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul_of_nonneg_left (hscale a b hab) (by positivity)
  refine (Layer.cnorm_const_mul_le_of_le (by positivity) hprod c).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [hcabs]
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hgauge : p.gauge Cg = L ^ Cg := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  set P := p.gauge Cg with hPdef
  have hP0 : 0 < P := hgpos
  have hTh0 : |B.Th t 0| ≤ P := by
    have h := hS.taylorTh t ht 0 (Nat.zero_le _)
    have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn
        (pow_nonneg (le_trans zero_le_one K.P_one) _)
        h [] (by simp) 0
      (Metric.mem_ball_self (by norm_num))
    have h3 : K.P ^ (0 + 1) ≤ P := by rw [zero_add, pow_one]; exact hG.P
    have h4 : |B.Th t 0| = |iteratedPartialDeriv [] (B.Th t) 0| := rfl
    rw [h4]; exact h2.trans h3
  have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
  have hr0 := g.r₀_pos
  have hrc : 7 * g.r₀ / 8 ≤ B.rc t := by
    have e : B.rc t = g.r₀ + B.xc t 1 := by
      simp [NodeBackground.rc, RingGeom.rc, RingGeom.rad, Ring3D.rr]
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t) 1
    have h2 : ‖B.xc t‖ ≤ g.R₀ / 2 := hxc
    have h3 := g.R₀_le
    rw [e]; have := (abs_le.1 h1).1; linarith
  have hrcpos : 0 < B.rc t := by linarith
  have hr0inv : g.r₀⁻¹ ≤ P := hS.r0_gauge.2
  have hrcinv : (B.rc t)⁻¹ ≤ 8 / 7 * P := by
    rw [inv_le_comm₀ hrcpos (by positivity)]
    have : g.r₀ = (g.r₀⁻¹)⁻¹ := (inv_inv _).symm
    have h1 : (8 / 7 * P)⁻¹ = 7 / 8 * P⁻¹ := by rw [mul_inv]; norm_num
    rw [h1]
    have h2 : P⁻¹ ≤ g.r₀ := by rw [this]; exact inv_anti₀ (inv_pos.2 hr0) hr0inv
    linarith
  have hκc : |B.kappaC t| ≤ 3 * P ^ 4 := by
    have e : B.kappaC t = 2 * B.Th t 0 * ((B.rc t)⁻¹) ^ 3 := by
      simp [NodeBackground.kappaC, NodeBackground.GamC, div_eq_mul_inv, inv_pow]
    rw [e, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.2 hrcpos), abs_two]
    have h3 : ((B.rc t)⁻¹) ^ 3 ≤ (8 / 7 * P) ^ 3 := pow_le_pow_left₀ (inv_pos.2 hrcpos).le hrcinv 3
    calc 2 * |B.Th t 0| * ((B.rc t)⁻¹) ^ 3 ≤ 2 * P * (8 / 7 * P) ^ 3 := by gcongr
      _ = (2 * (8 / 7) ^ 3) * P ^ 4 := by ring
      _ ≤ 3 * P ^ 4 := mul_le_mul_of_nonneg_right row_O8_aux_num (pow_nonneg hP0.le 4)
  have hCXg : K.CX ≤ P := hG.CX
  have hγg : p.gammaStar ≤ P := hG.gammaStar
  have hLC₀ : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _
  set Q : ℝ := 2 ^ m * |C₀| * L ^ C₀ * K.CX * p.gammaStar with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hP7 : P ^ 7 = L ^ (7 * Cg) := by
    rw [hgauge, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hpow : L ^ C₀ * L ^ (7 * Cg) ≤ L ^ C := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by
      have := le_abs_self C₀; have := le_abs_self Cg
      have : 0 ≤ 3 * 2 ^ m * (|C₀| + 1) := by positivity
      linarith)
  have hkey : |B.kappaC t| * Q ≤ κ * (C * L ^ C) := by
    have h1 : |B.kappaC t| * Q ≤ 3 * P ^ 4 * (2 ^ m * |C₀| * L ^ C₀ * P * P) := by
      apply mul_le_mul hκc _ hQ0 (by positivity)
      rw [hQ]; gcongr
    have h2 : 3 * P ^ 4 * (2 ^ m * |C₀| * L ^ C₀ * P * P) =
        P⁻¹ * ((3 * 2 ^ m * |C₀|) * (L ^ C₀ * P ^ 7)) := by
      have hPne : P ≠ 0 := hP0.ne'
      have e7 : P⁻¹ * P ^ 7 = P ^ 6 := by
        rw [show P ^ 7 = P * P ^ 6 by ring, ← mul_assoc, inv_mul_cancel₀ hPne, one_mul]
      calc 3 * P ^ 4 * (2 ^ m * |C₀| * L ^ C₀ * P * P) =
            (3 * 2 ^ m * |C₀|) * L ^ C₀ * P ^ 6 := by ring
        _ = (3 * 2 ^ m * |C₀|) * L ^ C₀ * (P⁻¹ * P ^ 7) := by rw [e7]
        _ = _ := by ring
    have h3 : (3 * 2 ^ m * |C₀|) * (L ^ C₀ * P ^ 7) ≤ C * L ^ C := by
      rw [hP7]
      apply mul_le_mul _ hpow (by positivity) (by linarith)
      have := abs_nonneg Cg; have := abs_nonneg C₀
      nlinarith
    calc |B.kappaC t| * Q ≤ P⁻¹ * ((3 * 2 ^ m * |C₀|) * (L ^ C₀ * P ^ 7)) := h1.trans h2.le
      _ ≤ κ * (C * L ^ C) := mul_le_mul hk2 h3 (by positivity) hk0.le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hrest : 0 ≤ envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
    have := hlam m; have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hσ0 : 0 ≤ B.sigma κ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by rw [hν]; positivity
  clear_value Q Mb A0 L C ℓ' P
  calc |B.kappaC t| * (p.N * l) * (2 ^ m * Mb)
      = (p.N * l) * ((|B.kappaC t| * Q) *
        (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) := by
        simp only [hMb, hQ, hA0]; ring
    _ ≤ (p.N * l) * ((κ * (C * L ^ C)) *
        (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hkey hrest
    _ = (p.N * κ) * l * (C * L ^ C * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
      ring
    _ = B.nu κ p.N * l * (C * L ^ C * B.sigma κ * envScale p R j t *
        Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        rw [← hνσ]; ring

end Layer
end Ring
end EulerBlowup
