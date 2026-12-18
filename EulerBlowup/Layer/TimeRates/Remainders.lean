/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.TimeRates.BraceParts.PieceVelocity
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.Transport.Smoothness
import PDE.FDeriv.PartialDeriv.Support.Iterated

import EulerBlowup.Layer.TimeRates.Remainders.TorqueRows
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import EulerBlowup.Layer.Force.LastPiece
public import EulerBlowup.Layer.Force.Regularity
public import EulerBlowup.Layer.TimeRatesNodes

/-!
# Time rates of the remainder terms

Time rates of the torque and stretching remainders of the good force
(`time_rates_force_good_rem_ring`): past a threshold in `N`, the `j'`-th time derivatives of the
remainders of piece `jp` have velocity-form norms of order `m0 - j'` at most
`L ^ j' N ^ (-1/4) / 8`. The Taylor remainders `H - T_M H` have time rows on balls of radius
`T ≤ ρ` (`time_rates_force_good_rem_ring_s_pot_1_aux_keyRem`), and so do those of the buoyancy and
pumping coefficients (`time_rates_force_good_rem_ring_s_pot_1_aux_torqueCoefRem`). The rows of
products, the third and fourth torque terms and the gluing arithmetic are in
`EulerBlowup.Layer.TimeRates.Remainders.TorqueRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Time derivatives of a sum of jointly smooth fields are the sums. -/
private theorem time_rates_force_good_rem_ring_s_pot_1_aux_dtAdd {a b : ℝ} (hab : a < b)
    (u v : ℝ → R2 → ℝ)
    (hu : Layer.EnvSmooth (Icc a b) u) (hv : Layer.EnvSmooth (Icc a b) v) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) (x : R2) :
    iteratedDerivWithin n (fun s ↦ u s x + v s x) (Icc a b) t =
      iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ v s x) (Icc a b) t :=
  iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hab)
    (((Layer.timeRows_mul_fun_aux_tslice hab _ hu x) t ht).of_le (by exact_mod_cast le_top))
    (((Layer.timeRows_mul_fun_aux_tslice hab _ hv x) t ht).of_le (by exact_mod_cast le_top))

/-- Time derivatives commute with negation. -/
private theorem time_rates_force_good_rem_ring_s_pot_1_aux_dtNeg {a b : ℝ} (u : ℝ → R2 → ℝ) (n : ℕ)
    (t : ℝ) (x : R2) :
    iteratedDerivWithin n (fun s ↦ -u s x) (Icc a b) t =
      -iteratedDerivWithin n (fun s ↦ u s x) (Icc a b) t :=
  iteratedDerivWithin_fun_neg (fun s ↦ u s x)

/-- Time rows of a Taylor remainder `H - T_M H` on balls of radius `T ≤ ρ`:
`Ct ρ^-(M+1) W i T ^ (M + 1) T^-|v|`. -/
private theorem time_rates_force_good_rem_ring_s_pot_1_aux_keyRem {g : RingGeom}
    (B : NodeBackground g)
    (hab : B.tIn < B.τ) (M jm : ℕ)
    (Ct : ℝ) (hCt : 0 ≤ Ct)
    (hTay : ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ)) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ M + 1 → ∀ y : R2, ‖y‖ ≤ ρ →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc M f x) y| ≤
            Ct * A * (ρ⁻¹) ^ (M + 1) * ‖y‖ ^ (M + 1 - w.length))
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ1 : ρ ≤ 1) (hρR : 2 * ρ ≤ g.R₀ / 2)
    (H w : ℝ → R2 → ℝ) (hHs : Layer.EnvSmooth (Icc B.tIn B.τ) H)
    (hHw : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), H s y = w s y)
    (W : ℕ → ℝ) (hW0 : ∀ i, 0 ≤ W i)
    (hwrows : ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ M + 1,
            Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ)) k
        (fun x ↦ iteratedDerivWithin i (fun s ↦ w s x) (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal (W i)) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ H s y - Analysis.taylorTrunc M (H s) y) ∧
    (∀ s y, Analysis.taylorTrunc M (H s) y = Analysis.taylorTrunc M (w s) y) ∧
    ∀ (T : ℝ), 0 < T → T ≤ ρ → ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)),
            v.length ≤ M + 1 →
      ∀ y ∈ Metric.ball (0 : R2) T,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i (fun s ↦ H s y - Analysis.taylorTrunc M (H s) y)
          (Icc B.tIn B.τ) t) y| ≤ (Ct * (ρ⁻¹) ^ (M + 1)) * W i * T ^ (M +
            1) * (T⁻¹) ^ v.length := by
  have hV : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
  have h0V : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.mem_ball_self (by linarith)
  have hV2 : IsOpen (Metric.ball (0 : R2) (2 * ρ)) := Metric.isOpen_ball
  obtain ⟨hTs, hTd⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab H hHs M
  refine ⟨hHs.sub hTs, fun s ↦ congrFun (Layer.taylor_rem_ball_aux_trunc_congr M hV h0V
    (fun z hz ↦ hHw s z hz)), ?_⟩
  intro T hT0 hTρ i hi t ht v hv y hy
  have hU := uniqueDiffOn_Icc hab
  set F : R2 → ℝ := fun y ↦ iteratedDerivWithin i (fun s ↦ H s y) (Icc B.tIn B.τ) t with hF
  have hFs : ContDiff ℝ ∞ F := Layer.timeRows_mul_fun_aux_xsmooth hab H hHs i t ht
  have hfun :
      (fun y ↦ iteratedDerivWithin i (fun s ↦
        H s y - Analysis.taylorTrunc M (H s) y) (Icc B.tIn B.τ) t) =
      fun y ↦ F y - Analysis.taylorTrunc M F y := by
    funext y
    have h1 : ContDiffWithinAt ℝ i (fun s ↦ H s y) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab H hHs y) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ i (fun s ↦ Analysis.taylorTrunc M (H s) y) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hTs y) t ht).of_le (by exact_mod_cast le_top)
    change iteratedDerivWithin i ((fun s ↦ H s y) - fun s ↦ Analysis.taylorTrunc M (H s) y)
        (Icc B.tIn B.τ) t = _
    rw [iteratedDerivWithin_sub ht hU h1 h2, hTd i t ht y]
  rw [hfun]
  have heqF : ∀ z ∈ Metric.ball (0 : R2) (2 * ρ),
      F z = (fun x ↦ iteratedDerivWithin i (fun s ↦ w s x) (Icc B.tIn B.τ) t) z := fun z hz ↦ by
    change iteratedDerivWithin i (fun s ↦ H s z) _ t = iteratedDerivWithin i (fun s ↦ w s z) _ t
    rw [funext fun s ↦ hHw s z (Metric.ball_subset_ball hρR hz)]
  have hFA : ∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ)) k F ≤
      ENNReal.ofReal (W i) := fun k hk ↦ Analysis.cnormOn_le_of_forall fun w' hw' z hz ↦ by
    rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV2 heqF w' z hz]
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (hW0 i)
        (hwrows i hi t ht k hk) w' hw' z hz
  have hyT : ‖y‖ < T := mem_ball_zero_iff.mp hy
  have hpow : ‖y‖ ^ (M + 1 - v.length) ≤ T ^ (M + 1) * (T⁻¹) ^ v.length :=
    (pow_le_pow_left₀ (norm_nonneg _) hyT.le _).trans_eq <| by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hT0.ne'), ← pow_add,
        Nat.sub_add_cancel hv]
  exact (hTay ρ hρpos hρ1 F (W i) (hW0 i) hFs hFA v hv y (hyT.le.trans hTρ)).trans <|
    (mul_le_mul_of_nonneg_left hpow (by have := hW0 i; positivity)).trans_eq (by ring)

/-- Time rows of the Taylor remainders of the buoyancy and pumping coefficients:
`Cr P ^ (M + 3) L ^ i T ^ (M + 1) T^-|v|`. -/
private theorem time_rates_force_good_rem_ring_s_pot_1_aux_torqueCoefRem (g : RingGeom) (jm M : ℕ) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jm L → 1 ≤ L → K.P ≤ L →
      M + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) →
      ∃ ck cg : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc B.tIn B.τ) ck ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) cg ∧
      (∀ s ∈ Icc B.tIn B.τ, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
        ck s y = B.kappaEffN s y - B.PMkappa M s y ∧ cg s y = B.gzField s y - B.PMgz M s y) ∧
      ∀ (T : ℝ), 0 < T → T ≤ min (g.R₀ / 4) 1 →
      ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ M + 1 →
      ∀ y ∈ Metric.ball (0 : R2) T,
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ ck s y) (Icc B.tIn B.τ) t) y| ≤
            Cr * K.P ^ (M + 3) * L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length ∧
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ cg s y) (Icc B.tIn B.τ) t) y| ≤
            Cr * K.P ^ (M + 3) * L ^ i * T ^ (M + 1) * (T⁻¹) ^ v.length := by
  have hR₀ := g.R₀_pos
  obtain ⟨Cw, hCw0, hW⟩ := timeRows_weights_ring g jm (M + 1)
  obtain ⟨Ct, hCt0, hTay⟩ := time_rates_force_good_transport_ring_s_asm_1_aux_taylorBall M
  set ρ : ℝ := min (g.R₀ / 4) 1 with hρ
  have hρpos : 0 < ρ := lt_min (by positivity) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρR : 2 * ρ ≤ g.R₀ / 2 := by have := min_le_left (g.R₀ / 4) 1; rw [← hρ] at this; linarith
  have hρ2 : 2 * ρ ≤ 2 := by linarith
  set Cp : ℝ := 2 ^ (M + 1) * 2 ^ jm * (2 * Cw) with hCp
  refine ⟨Ct * (ρ⁻¹) ^ (M + 1) * Cp, by positivity, ?_⟩
  intro κ p B K L hwf hBT hL hPL hMm
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hxc := hBT.smoothXc
  have hL0 : 0 ≤ L := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  obtain ⟨-, -, hrows⟩ := hW p K L hwf hBT hL hPL
  obtain ⟨ψ, hψs, hψeq, hψb, _⟩ :=
    timeRows_weights_ring_s_asm_1_aux_clamp (g.R₀ / 2) (by positivity)
  have hden' : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y := fun s hs y ↦ by
    linarith [timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs, hψb y, neg_abs_le (ψ y),
      g.R₀_le]
  have hψid : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), ψ (y 1) = y 1 := fun y hy ↦ hψeq (y 1) <| by
    have := PiLp.norm_apply_le y 1
    rw [Real.norm_eq_abs] at this
    linarith [mem_ball_zero_iff.mp hy]
  have hagree : ∀ (s : ℝ), ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), B.rad s y = B.rc s + ψ (y 1) :=
    fun s y hy ↦ by rw [row_O4_s_asm_4_aux_p6Rad, hψid y hy]
  set H3 : ℝ → R2 → ℝ := fun s y ↦ ((B.rc s + ψ (y 1)) ^ 3)⁻¹
  have hH3s : Layer.EnvSmooth (Icc B.tIn B.τ) H3 :=
    (timeRows_weights_ring_s_asm_1_aux_H_smooth B hxc hψs hden' 3).1
  have hEq3 : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), H3 s y = (B.rad s y ^ 3)⁻¹ :=
    fun s y hy ↦ by
    change ((B.rc s + ψ (y 1)) ^ 3)⁻¹ = _; rw [hagree s y hy]
  set cl : R2 → R2 := fun y ↦ y + (ψ (y 1) - y 1) • e 1 with hcl
  have hcls : ContDiff ℝ ∞ cl := by fun_prop
  have hcl1 : ∀ y : R2, cl y 1 = ψ (y 1) := fun y ↦ by
    simp [hcl, e]
  have hclid : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), cl y = y := fun y hy ↦ by
    rw [hcl]; simp [hψid y hy]
  have hclN : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, cl y ∈ halfPlaneN g (B.xc s) := by
    intro s hs y
    change 0 < g.radN (B.xc s) (cl y)
    have : g.radN (B.xc s) (cl y) = B.rc s + ψ (y 1) := by
      rw [← hcl1 y]; exact row_O4_s_asm_4_aux_p6Rad B s (cl y)
    rw [this]; exact hden' s hs (y 1)
  have hinner : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, cl z.2)) :=
    contDiff_fst.prodMk (hcls.comp contDiff_snd)
  set ThC : ℝ → R2 → ℝ := fun s y ↦ B.Th s (cl y) with hThC
  have hThs : Layer.EnvSmooth (Icc B.tIn B.τ) ThC := by
    rw [hThC]
    exact hwf.smoothTh.comp hinner.contDiffOn (fun z hz ↦ ⟨hz.1, hclN z.1 hz.1 z.2⟩)
  have hThEq : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), ThC s y = B.Th s y := fun s y hy ↦ by
    change B.Th s (cl y) = B.Th s y; rw [hclid y hy]
  have hTh1Eq : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), pd 0 (ThC s) y =
      pd 0 (B.Th s) y := fun s y hy ↦
    Layer.iteratedPartialDeriv_congr_of_eqOn Metric.isOpen_ball (fun z hz ↦ hThEq s z hz) [0] y hy
  have hTh1s : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ pd 0 (ThC s) y) :=
    Layer.timeRows_recip_aux_pd _ hThs 0
  set Hk : ℝ → R2 → ℝ := fun s y ↦ 2 * ThC s y * H3 s y with hHk
  set Hg : ℝ → R2 → ℝ := fun s y ↦ 2 * pd 0 (ThC s) y * H3 s y with hHg
  have hHks : Layer.EnvSmooth (Icc B.tIn B.τ) Hk := by
    rw [hHk]; exact (contDiffOn_const.mul hThs).mul hH3s
  have hHgs : Layer.EnvSmooth (Icc B.tIn B.τ) Hg := by
    rw [hHg]; exact (contDiffOn_const.mul hTh1s).mul hH3s
  have hEqk : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), Hk s y = B.kappaEffN s y :=
    fun s y hy ↦ by
    change 2 * ThC s y * H3 s y =
        2 * B.Th s y / B.rad s y ^ 3; rw [hThEq s y hy, hEq3 s y hy, div_eq_mul_inv]
  have hEqg : ∀ s, ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), Hg s y = B.gzField s y := fun s y hy ↦ by
    change 2 * pd 0 (ThC s) y * H3 s y =
        2 * pd 0 (B.Th s) y / B.rad s y ^ 3; rw [hTh1Eq s y hy, hEq3 s y hy, div_eq_mul_inv]
  set S : Set R2 := Metric.ball (0 : R2) (2 * ρ)
  have hS2 : S ⊆ Metric.ball (0 : R2) 2 := Metric.ball_subset_ball hρ2
  have hSR : S ⊆ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.ball_subset_ball hρR
  have hThrows : ∀ t ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ v : List (Fin 2), v.length ≤ M + 1 → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i (fun s ↦ 2 * ThC s y) (Icc B.tIn B.τ) t) y| ≤
        2 * K.P ^ (M + 3) * L ^ i * (1 : ℝ) ^ v.length ∧
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i (fun s ↦ 2 * pd 0 (ThC s) y) (Icc B.tIn B.τ) t) y| ≤
        2 * K.P ^ (M + 3) * L ^ i * (1 : ℝ) ^ v.length := by
    intro t ht i hi v hv y hy
    have hVS : IsOpen S := Metric.isOpen_ball
    have hidTh : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ S, ThC s x = (fun s x ↦ B.Th s x) s x :=
      fun s _ x hx ↦ hThEq s x (hSR hx)
    rw [one_pow, mul_one, Layer.timeRows_parA_aux_cmul, Layer.timeRows_parA_aux_cmul,
        abs_mul, abs_mul, abs_two]
    have hTk := hBT.planar.dtTh' i hi t ht (M + 1) (by omega)
    have hTk2 := hBT.planar.dtTh' i hi t ht (M + 2) (by omega)
    have e1 := Layer.timeRows_parA_aux_onV hVS ThC (fun s x ↦ B.Th s x) hidTh i t ht v y hy
    have h1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) hTk v hv y (hS2 hy)
    have h2' : iteratedPartialDeriv v (fun y ↦
        iteratedDerivWithin i (fun s ↦ pd 0 (ThC s) y) (Icc B.tIn B.τ) t) y =
        iteratedPartialDeriv (v ++ [0]) (fun y ↦
          iteratedDerivWithin i (fun s ↦ ThC s y) (Icc B.tIn B.τ) t) y :=
      Layer.timeRows_parA_aux_appw hab i t ht v [0] _ hThs y
    have e2 := Layer.timeRows_parA_aux_onV hVS ThC (fun s x ↦ B.Th s x) hidTh i t ht (v ++ [0]) y hy
    have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) hTk2 (v ++ [0])
        (by simp only [List.length_append, List.length_singleton]; omega) y (hS2 hy)
    have hp1 : K.P ^ (M + 1 + 1) * L ^ i ≤ K.P ^ (M + 3) * L ^ i :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (pow_nonneg hL0 _)
    have hp2 : K.P ^ (M + 2 + 1) * L ^ i ≤ K.P ^ (M + 3) * L ^ i :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (pow_nonneg hL0 _)
    rw [e1, h2', e2]
    exact ⟨by linarith [h1.trans hp1], by linarith [h2.trans hp2]⟩
  have hWrows : ∀ t ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ v : List (Fin 2), v.length ≤ M + 1 → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ H3 s y) (Icc B.tIn B.τ) t)
          y| ≤ Cw * L ^ i * (1 : ℝ) ^ v.length := by
    intro t ht i hi v hv y hy
    rw [one_pow, mul_one]
    have hV : IsOpen S := Metric.isOpen_ball
    have hid : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ S, H3 s x = (fun s x ↦ (B.rad s x ^ 3)⁻¹) s x :=
      fun s _ x hx ↦ hEq3 s x (hSR hx)
    rw [Layer.timeRows_parA_aux_onV hV _ _ hid i t ht v y hy]
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity)
        ((hrows i hi t ht v.length hv).2.1) v
        le_rfl y (hSR hy)
  have hprod : ∀ (A : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc B.tIn B.τ) A →
      (∀ t ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ v : List (Fin 2), v.length ≤ M + 1 → ∀ y ∈ S,
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ A s y) (Icc B.tIn B.τ) t)
            y| ≤ 2 * K.P ^ (M + 3) * L ^ i * (1 : ℝ) ^ v.length) →
      ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ M + 1, Analysis.cnormOn S k
        (fun x ↦ iteratedDerivWithin i (fun s ↦ A s x * H3 s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cp * K.P ^ (M + 3) * L ^ i) := by
    intro A hAs hAr i hi t ht k hk
    refine Analysis.cnormOn_le_of_forall fun w' hw' z hz ↦ ?_
    have hP := time_rates_force_good_transport_ring_s_asm_1_aux_prodRows hab A H3 hAs
        hH3s jm (M + 1) S
      (fun i ↦ 2 * K.P ^ (M + 3) * L ^ i) (fun i ↦ Cw * L ^ i) 1 le_rfl (fun i ↦ by positivity)
        (fun i ↦ by positivity) ht
      (hAr t ht) (hWrows t ht) i hi w' (hw'.trans hk) z hz
    rw [one_pow, mul_one] at hP
    refine hP.trans ?_
    have hterm : ∀ i2 ∈ Finset.range (i + 1),
        (i.choose i2 : ℝ) * (2 * K.P ^ (M + 3) * L ^ i2 * (Cw * L ^ (i - i2))) ≤
        (i.choose i2 : ℝ) * (2 * Cw * (K.P ^ (M + 3) * L ^ i)) := by
      intro i2 hi2
      have hi2' : i2 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)
      have e : L ^ i2 * L ^ (i - i2) = L ^ i := by rw [← pow_add]; congr 1; omega
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show 2 * K.P ^ (M + 3) * L ^ i2 * (Cw * L ^ (i - i2)) =
          2 * Cw * (K.P ^ (M + 3) * (L ^ i2 * L ^ (i - i2))) by ring, e]
    calc 2 ^ (M + 1) * ∑ i2 ∈ Finset.range (i + 1), (i.choose i2 : ℝ) * (2 * K.P ^ (M + 3) * L ^
        i2 * (Cw * L ^ (i - i2)))
        ≤ 2 ^ (M + 1) * ∑ i2 ∈ Finset.range (i + 1),
          (i.choose i2 : ℝ) * (2 * Cw * (K.P ^ (M + 3) * L ^ i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 2 ^ (M + 1) * (2 ^ i * (2 * Cw * (K.P ^ (M + 3) * L ^ i))) := by
          rw [← Finset.sum_mul]; congr 2; exact_mod_cast Nat.sum_range_choose i
      _ ≤ 2 ^ (M + 1) * (2 ^ jm * (2 * Cw * (K.P ^ (M + 3) * L ^ i))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
            (by positivity)) (by positivity)
      _ = Cp * K.P ^ (M + 3) * L ^ i := by rw [hCp]; ring
  have hWk := hprod (fun s y ↦ 2 * ThC s y) (by exact contDiffOn_const.mul hThs)
    fun t ht i hi v hv y hy ↦ (hThrows t ht i hi v hv y hy).1
  have hWg := hprod (fun s y ↦ 2 * pd 0 (ThC s) y) (by exact contDiffOn_const.mul hTh1s)
    fun t ht i hi v hv y hy ↦ (hThrows t ht i hi v hv y hy).2
  obtain ⟨hcks, _, hckb⟩ :=
    time_rates_force_good_rem_ring_s_pot_1_aux_keyRem B hab M jm Ct hCt0 hTay ρ hρpos hρ1 hρR Hk
    (fun s y ↦ 2 * ThC s y * H3 s y) hHks (fun s y _ ↦ rfl) (fun i ↦ Cp * K.P ^ (M + 3) * L ^ i)
      (fun i ↦ by positivity) hWk
  obtain ⟨hcgs, _, hcgb⟩ :=
    time_rates_force_good_rem_ring_s_pot_1_aux_keyRem B hab M jm Ct hCt0 hTay ρ hρpos hρ1 hρR Hg
    (fun s y ↦ 2 * pd 0 (ThC s) y * H3 s y) hHgs (fun s y _ ↦ rfl) (fun i ↦
      Cp * K.P ^ (M + 3) * L ^ i) (fun i ↦ by positivity) hWg
  have hV : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
  have h0V : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.mem_ball_self (by positivity)
  refine ⟨fun s y ↦ Hk s y - Analysis.taylorTrunc M (Hk s) y, fun s y ↦
      Hg s y - Analysis.taylorTrunc M (Hg s) y, hcks, hcgs,
    fun s _ y hy ↦ ⟨?_, ?_⟩, ?_⟩
  · change Hk s y - Analysis.taylorTrunc M (Hk s) y =
        B.kappaEffN s y - Analysis.taylorTrunc M (B.kappaEffN s) y
    rw [hEqk s y hy, congrFun
        (Layer.taylor_rem_ball_aux_trunc_congr M hV h0V (fun z hz ↦ hEqk s z hz)) y]
  · change Hg s y - Analysis.taylorTrunc M (Hg s) y =
        B.gzField s y - Analysis.taylorTrunc M (B.gzField s) y
    rw [hEqg s y hy, congrFun
        (Layer.taylor_rem_ball_aux_trunc_congr M hV h0V (fun z hz ↦ hEqg s z hz)) y]
  · intro T hT0 hTρ i hi t ht v hv y hy
    exact ⟨(hckb T hT0 hTρ i hi t ht v hv y hy).trans_eq (by ring),
      (hcgb T hT0 hTρ i hi t ht v hv y hy).trans_eq (by ring)⟩

set_option maxHeartbeats 1600000 in
-- 357859 heartbeats: 34 `omega`, 31 `positivity`, 26 `linarith`; 598-line proof, 18-line statement
/-- Time rates of the remainders: past a threshold in `N`, the `j'`-th time derivatives of the
torque and stretching remainders of the good force of piece `jp` have velocity-form norms of order
`m0 - j'` at most `L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_rem_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x +
                    Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, _, _⟩ := Layer.taylor_rem_ball Mβ
  obtain ⟨Crp, hCrp1, hCrpm, N₁, hrp⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨Cω, hCω0, N₂, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg (k + 2)
  obtain ⟨Cx, Cb, hCxb1, hCbm, N₃, hamp⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨c, _, N₄, hpf⟩ := timeRows_phaseFactors_ring g β Cg
  have hKN := fun m ↦ vM_ring_s_cyl_4_aux_p9_KN_cbound (g := g) hK m
  choose CK hCK using hKN
  set CKs : ℝ := ∑ m ∈ Finset.range (k + 1), (CK m : ℝ)
  have hCKs0 : 0 ≤ CKs := Finset.sum_nonneg fun m _ ↦ (CK m).val_nonneg
  have hCKle : ∀ m ≤ k, (CK m : ℝ) ≤ CKs := fun m hm ↦
    Finset.single_le_sum (f := fun m ↦ (CK m : ℝ)) (fun i _ ↦ (CK i).val_nonneg)
      (Finset.mem_range.mpr (by omega))
  have hWR := fun jm ↦ time_rates_force_good_transport_ring_s_asm_1_aux_weightRem g jm Mβ
  choose Crf hCrf0 hCrf using hWR
  have hCKR := fun jm ↦ time_rates_force_good_rem_ring_s_pot_1_aux_torqueCoefRem g jm Mβ
  choose Ckf hCkf0 hCkf using hCKR
  set CkS : ℝ := ∑ jm ∈ Finset.range (k + 1), Ckf jm
  have hCkS0 : 0 ≤ CkS := Finset.sum_nonneg fun jm _ ↦ hCkf0 jm
  have hCkle : ∀ jm ≤ k, Ckf jm ≤ CkS := fun jm hjm ↦
    Finset.single_le_sum (f := Ckf) (fun i _ ↦ hCkf0 i) (Finset.mem_range.mpr (by omega))
  set CrS : ℝ := ∑ jm ∈ Finset.range (k + 1), Crf jm
  have hCrS0 : 0 ≤ CrS := Finset.sum_nonneg fun jm _ ↦ hCrf0 jm
  have hCrle : ∀ jm ≤ k, Crf jm ≤ CrS := fun jm hjm ↦
    Finset.single_le_sum (f := Crf) (fun i _ ↦ hCrf0 i) (Finset.mem_range.mpr (by omega))
  set Cfin : ℝ := CT + CKs * (CT + 4 ^ k * (3 * ((2 + 2 * CT) * CrS)))
  have hexpo := Layer.m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  set CωS : ℝ := ∑ a ∈ Finset.range (2 * k + 3), Cω a with hCωS
  have hCωS0 : 0 ≤ CωS := Finset.sum_nonneg fun a _ ↦ hCω0 a
  have hCωle : ∀ a ≤ 2 * k + 2, Cω a ≤ CωS := fun a ha ↦ by
    rw [hCωS]; exact Finset.single_le_sum (f := Cω) (fun i _ ↦ hCω0 i)
        (Finset.mem_range.mpr (by omega))
  obtain ⟨N₅, hN₅f⟩ := Layer.polylog_absorb 8 Cg (2 * β) (by positivity)
  obtain ⟨N₆, hN₆f⟩ := Layer.polylog_absorb 1 Cg 1 one_pos
  obtain ⟨N₇, _⟩ :=
    Layer.polylog_absorb (16 * (2 ^ (k + 2) * ((k : ℝ) + 1) ^ 2 * (2 * Cfin) * Crp (2 * k + 2) *
        ((2 : ℝ) ^ Mβ + 1) *
      4 ^ (Mβ + 1) * (2 * 2 ^ Mβ) * CωS * (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cb k) ^ k *
        (2 * ((2 : ℝ) ^ Mβ + 1)) ^ (k + 1)))
    (|Cg| * (2 * (Mβ : ℝ) + 7 * k + 6) + CωS + Cb k * k) (7 / 4) (by norm_num)
  obtain ⟨N₈, hN₈f⟩ := Layer.polylog_absorb (32 / g.R₀) Cg (2 * β) (by positivity)
  obtain ⟨N₉, Cu, hCu1, hVM⟩ := time_rates_force_good_brace_ring_s_pot_2_auxU_vMfRows g Pr β Cg hCg
  obtain ⟨N₁₀, hN₁₀f⟩ :=
    Layer.polylog_absorb (8 * (CKs * (2 ^ (k + 2) * ((k : ℝ) + 1)) *
        (4 * ((2 : ℝ) ^ Mβ + 1) + 1 + Cb k) ^ k * (2 * ((2 : ℝ) ^ Mβ + 1)) ^
        (k + 1) * 4 ^ (Mβ + 1) *
        (CkS * (4 * (64 * Crp (2 * k + 2) * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) *
          ((2 : ℝ) ^ Mβ + 1)) +
          CrS * (2 ^ (k + 4) * 2 ^ k * ((Mβ : ℝ) + 1) *
            (64 * Crp (2 * k + 2) * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS) ^ 2 *
            ((2 : ℝ) ^ Mβ + 1) +
            2 ^ (k + 1) * 2 ^ k * Cu * ((Mβ : ℝ) + 2) *
              (64 * Crp (2 * k + 2) * ((2 : ℝ) ^ Mβ + 1) * ((k : ℝ) + 1) * 2 ^ Mβ * CωS)))))
    (|Cg| * (((2 * Mβ + 4 : ℕ) : ℝ) + 5 * ((2 * k + 4 : ℕ) : ℝ)) + (CωS + Cb k + Cu) *
      ((2 * k + 4 : ℕ) : ℝ)) (3 / 4) (by norm_num)
  refine ⟨max (max (max (max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆)) (max N₇ N₈)) N₉) N₁₀, ?_⟩
  intro p hp hN0 κ B R K Nprev hH _ hA _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  simp only [max_le_iff] at hN0
  obtain ⟨⟨⟨⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, hN₅, hN₆⟩, -, hN₈⟩, hN₉⟩, hN₁₀⟩ := hN0
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBT hj'
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hGg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; have := hG.kappa.1; positivity
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hkM : k ≤ Mβ + 1 := by exact_mod_cast (show (k : ℝ) ≤ (Mβ : ℝ) + 1 by nlinarith)
  set ℓ₀ : ℝ := p.gammaStar * p.ell with hℓ₀def
  set ℓ'' : ℝ := 2 * ℓ₀ with hℓ''def
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have hℓ₀pos : 0 < ℓ₀ := by
    rw [hℓ₀def, hell]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hNpos _)
  have h4ℓ : 4 * ℓ'' ≤ 1 := by
    have e1 : 4 * ℓ'' = (8 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ''def, hℓ₀def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 8 * p.gammaStar ≤ 8 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := hN₅f p.N hN₅
  have h2ℓ : 2 * ℓ'' ≤ 1 := by linarith
  have hTρ : 2 * ℓ'' ≤ min (g.R₀ / 4) 1 := by
    refine le_min ?_ (by linarith)
    have hR₀ := g.R₀_pos
    have e1 : 2 * ℓ'' = (4 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ''def, hℓ₀def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    have h2 : 32 / g.R₀ * Real.log p.N ^ Cg ≤ p.N ^ (2 * β) := hN₈f p.N hN₈
    have h3 : p.gammaStar ≤ Real.log p.N ^ Cg := by rw [← hGdef]; exact hγG
    have h4 : 4 * p.gammaStar ≤ g.R₀ / 4 * (32 / g.R₀ * Real.log p.N ^ Cg) := by
      rw [show g.R₀ / 4 * (32 / g.R₀ * Real.log p.N ^ Cg) =
          8 * Real.log p.N ^ Cg by field_simp; ring]
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hℓ₀R : ℓ₀ ≤ g.R₀ / 2 :=
    (hH.phase t ht).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  set Lsc : ℝ := (2 * ℓ'')⁻¹ with hLsc
  have hLsc1 : 1 ≤ Lsc := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLscN : Lsc ≤ p.N := by
    rw [hLsc, inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ₀ := by
      rw [hℓ₀def, hell]; exact le_mul_of_one_le_left (by positivity) hγ1
    rw [hℓ''def]; linarith
  set bbar : ℝ := Cb k * Real.log p.N ^ Cb k * L with hbbar
  have hCb0 : 0 ≤ Cb k := zero_le_one.trans (hCxb1 k).2
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h1 := hCbm a k (ha.trans hj'k)
    have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) :=
          (hamp p hp hN₃ R K Nprev hH hA j' L hBT').2.2 a ha s hs
      _ ≤ Cb k * Real.log p.N ^ Cb k * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0)
            (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X :=
    (hpf p hp hN₄ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX hL1).1
  obtain ⟨hΛ1, hΛN, hPcs⟩ := hkit p hp hN₂ R K Nprev hH hA j' L hBT' hNL bbar hbbar0 hB
  set P : Layer.Pres2 := pieceFam Pr p R Nprev jp jp with hPdef
  obtain ⟨-, hLP, -, hEsm, hsuppP, hθ0, hω0, hrows⟩ := hPcs jp hjp hjpM 1 P (Or.inl ⟨rfl, rfl⟩)
  set Aker : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
      Layer.lamPow p i with hAker
  have hRP := hrp p hp hN₁ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX P (k + 2)
      (p.N ^ (2 * p.β))
    (fun i t ↦ ((1 : ℕ) : ℝ) * Aker i t) (fun i t ↦
      B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i t)) hΛ1 hΛN
    hθ0 hω0 hEsm hrows hsuppP
  set Fθ : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realTh R.X p.N P s x with hFθ
  set Fω : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realOm R.X p.N P s x with hFω
  obtain ⟨hFθs, hFωs⟩ := Layer.time_rates_fields_aux_realSmooth R.X hXs p.N P hEsm
  have hFts := Layer.time_rates_force_good_transport_aux_realSupp R.X p.N P ℓ₀ hsuppP
  have hFθts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fθ s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts s hs).1
  have hFωts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fω s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts s hs).2
  have hFθsupp : ∀ s ∈ Icc B.tIn B.τ, Function.support (Fθ s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (subset_tsupport _).trans (hFθts s hs)
  set Lb1 : ℝ := (2 : ℝ) ^ jp + 1 with hLb1
  set MX : ℝ := p.gauge Cg ^ 2 with hMXdef
  set Λ : ℝ := p.N * Lb1 * (MX + 1) with hΛdef
  set Φ : ℝ := p.N ^ (1 - 2 * p.β) * Lb1 * p.gammaStar * (MX + 1) * (L + K.P ^ 2) with hΦdef
  set Aω : ℕ → ℝ := fun i ↦ B.nu κ p.N * 2 ^ jp * (((1 : ℕ) : ℝ) * Aker i t) with hAωdef
  set Gz : ℕ → ℝ := fun i2 ↦ Crp (2 * k + 2) * Lb1 *
      ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * Aω (i2 - a) with hGzdef
  have hMX0 : 0 ≤ MX := by positivity
  have hLb1ge : (1 : ℝ) ≤ Lb1 := by rw [hLb1]; exact le_add_of_nonneg_left (by positivity)
  have hLb10 : (0 : ℝ) ≤ Lb1 := zero_le_one.trans hLb1ge
  have hLb : ∀ m : ℕ, m ≤ 2 ^ jp → (m : ℝ) + 1 ≤ Lb1 := fun m h ↦ by
    rw [hLb1]; exact_mod_cast Nat.add_le_add_right h 1
  have hAker0 : ∀ i, 0 ≤ Aker i t := fun i ↦ by simpa only [Nat.cast_one, one_mul] using hθ0 i t
  have hAω0 : ∀ i, 0 ≤ Aω i := fun i ↦ hω0 i t
  have hνge : 1 ≤ B.nu κ p.N * 2 ^ jp := by
    have h3 : p.gauge Cg ≤ p.N := by
      have := hN₆f p.N hN₆; rw [one_mul, Real.rpow_one] at this; rwa [hGdef]
    exact Layer.time_rates_force_good_transport_aux_nu p.N (p.gauge Cg) κ B.Aflat jp hNpos hGg1 h3
      hG.kappa.1 hG.kappa.2.2 hG.Aflat.1 hG.Aflat.2
  have hθω : ∀ i, ((1 : ℕ) : ℝ) * Aker i t ≤ Aω i := fun i ↦ by
    rw [hAωdef]; exact le_mul_of_one_le_left (by rw [Nat.cast_one, one_mul]; exact hAker0 i) hνge
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; positivity
  have hGz0 : ∀ i2, 0 ≤ Gz i2 := fun i2 ↦ by
    rw [hGzdef]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (hCrp1 _)) hLb10)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦ0 _) (hAω0 _))
  have hNle0 : 0 ≤ p.N := hNpos.le
  have hNΛ : p.N ≤ Λ := (le_mul_of_one_le_right hNle0 hLb1ge).trans
    (le_mul_of_one_le_right (mul_nonneg hNle0 hLb10) (by linarith))
  have hΛ1 : Lsc ≤ Λ := hLscN.trans hNΛ
  have hΛ0' : 0 ≤ Λ := hNle0.trans hNΛ
  have hN12β : 0 ≤ p.N ^ (1 - 2 * p.β) := Real.rpow_nonneg hNle0 _
  have hΦr : ∀ Lr : ℝ, 0 ≤ Lr → Lr ≤ Lb1 →
      0 ≤ p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2) ∧
      p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2) ≤ Φ := by
    intro Lr hLr0 hLr
    have hγ0 : 0 ≤ p.gammaStar := by linarith
    have hLP0 : 0 ≤ L + K.P ^ 2 := by positivity
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN12β hLr0) hγ0) (by linarith)) hLP0, ?_⟩
    rw [hΦdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLr hN12β) hγ0) (by linarith)) hLP0
  -- the packet rows of a realized field, majorized with the rates `Φ` and `Λ`
  have hmajor : ∀ (Lr : ℝ) (A A' : ℕ → ℝ), 0 ≤ Lr → Lr ≤ Lb1 → (∀ i, 0 ≤ A i) →
      (∀ i, A i ≤ A' i) → ∀ (f : R2 → ℝ) (i2 n : ℕ), i2 + n ≤ 2 * k + 2 →
      Analysis.cnorm n f ≤ ENNReal.ofReal (Crp (i2 + n) * Lr * (p.N * Lr * (MX + 1)) ^ n *
        ∑ a ∈ Finset.range (i2 + 1),
          (p.N ^ (1 - 2 * p.β) * Lr * p.gammaStar * (MX + 1) * (L + K.P ^ 2)) ^ a * A (i2 - a)) →
      Analysis.cnorm n f ≤ ENNReal.ofReal ((Crp (2 * k + 2) * Lb1 *
        ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A' (i2 - a)) * Λ ^ n) :=
    fun Lr A A' hLr0 hLr hA0 hA f i2 n hin h ↦ h.trans (ENNReal.ofReal_le_ofReal
      (Layer.time_rates_force_good_transport_aux_cnmaj i2 n _ _ Lr Lb1 p.N MX _ Φ A A'
        (zero_le_one.trans (hCrp1 _)) (hCrpm _ _ hin) hLr0 hLr hNle0 hMX0 (hΦr _ hLr0 hLr).1
        (hΦr _ hLr0 hLr).2 hA0 hA))
  have hθPc : ∀ i2 ≤ j', ∀ n ≤ k - j' + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ s y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Gz i2 * Λ ^ n) := fun i2 hi2 n hn ↦
    hmajor _ _ _ (by positivity) (hLb _ hLP.1)
      (fun i ↦ by rw [Nat.cast_one, one_mul]; exact hAker0 i) hθω _ i2 n (by omega)
      (hRP i2 (by omega) n (by omega) t ht).1
  have hωPc : ∀ i2 ≤ j', ∀ n ≤ k - j' + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fω s y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Gz i2 * Λ ^ n) := fun i2 hi2 n hn ↦
    hmajor _ _ _ (by positivity) (hLb _ hLP.2) hAω0 (fun i ↦ le_rfl) _ i2 n (by omega)
      (hRP i2 (by omega) n (by omega) t ht).2
  have hcnθ : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ s y) (Icc B.tIn B.τ) t) ≤
        Gz i2 * Λ ^ n := fun i2 hi2 n hn ↦
    Layer.cn_le_of_cnorm_le (mul_nonneg (hGz0 i2) (pow_nonneg hΛ0' n)) (hθPc i2 hi2 n (by omega))
  obtain ⟨ckf, cgf, hcks, hcgs, hagreeK, hKrows⟩ := hCkf j' p K L hwf hBT' hL1 hPL (by
    rw [hM]; have h1 : Mβ + 1 ≤ (Mβ + 1) * (2 * Mβ + 2) :=
      Nat.le_mul_of_pos_right _ (by omega); omega)
  set S1 : Layer.Pres2 := sumTo (pieceFam Pr p R Nprev jp) (jp - 1) with hS1def
  set S2 : Layer.Pres2 := sumTo (pieceFam Pr p R Nprev jp) jp with hS2def
  obtain ⟨-, hLS1, -, hEsm1, hsupp1, hθ01, hω01, hrows1⟩ :=
    hPcs jp hjp hjpM (jp - 1) S1 (Or.inr ⟨by omega, rfl⟩)
  obtain ⟨-, hLS2, -, hEsm2, hsupp2, hθ02, hω02, hrows2⟩ :=
    hPcs jp hjp hjpM jp S2 (Or.inr ⟨le_rfl, rfl⟩)
  have hRP1 := hrp p hp hN₁ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX S1 (k + 2)
      (p.N ^ (2 * p.β))
    (fun i t ↦ (((jp - 1 : ℕ) : ℕ) : ℝ) * Aker i t) (fun i t ↦
      B.nu κ p.N * 2 ^ jp * ((((jp - 1 : ℕ) : ℕ) : ℝ) * Aker i t))
    (Real.one_le_rpow hN1 (by linarith [p.β_pos])) hΛN hθ01 hω01 hEsm1 hrows1 hsupp1
  have hRP2 := hrp p hp hN₁ R K Nprev hH hA j' L hBT' (p.gauge Cg ^ 2) hMX S2 (k + 2)
      (p.N ^ (2 * p.β))
    (fun i t ↦ ((jp : ℕ) : ℝ) * Aker i t) (fun i t ↦
      B.nu κ p.N * 2 ^ jp * (((jp : ℕ) : ℝ) * Aker i t))
    (Real.one_le_rpow hN1 (by linarith [p.β_pos])) hΛN hθ02 hω02 hEsm2 hrows2 hsupp2
  set Fθ1 : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realTh R.X p.N S1 s x with hFθ1
  set Fθ2 : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realTh R.X p.N S2 s x with hFθ2
  set Fω2 : ℝ → R2 → ℝ := fun s x ↦ Layer.Pres2.realOm R.X p.N S2 s x with hFω2
  obtain ⟨hFθ1s, -⟩ := Layer.time_rates_fields_aux_realSmooth R.X hXs p.N S1 hEsm1
  obtain ⟨hFθ2s, hFω2s⟩ := Layer.time_rates_fields_aux_realSmooth R.X hXs p.N S2 hEsm2
  have hFts2 := Layer.time_rates_force_good_transport_aux_realSupp R.X p.N S2 ℓ₀ hsupp2
  have hFω2ts : ∀ s ∈ Icc B.tIn B.τ, tsupport (Fω2 s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦ (hFts2 s hs).2
  set G1 : ℝ → R2 → ℝ := fun s x ↦ pd 0 (Fθ s) x with hG1
  have hG1s : Layer.EnvSmooth (Icc B.tIn B.τ) G1 :=
    (Kit.iterPartial_slice_contDiffOn Fθ _ _ hFθs [0]).1
  have hG1supp : ∀ s ∈ Icc B.tIn B.τ, Function.support (G1 s) ⊆ Metric.ball (0 : R2) ℓ₀ :=
    fun s hs ↦
    (subset_tsupport _).trans ((tsupport_iteratedPartialDeriv_subset [0] _).trans (hFθts s hs))
  have hcnG1 : ∀ i2 ≤ j', ∀ n ≤ k - j' + 1,
      Analysis.cn n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ G1 s y) (Icc B.tIn B.τ) t) ≤
        (Gz i2 * Λ) * Λ ^ n := by
    intro i2 hi2 n hn
    have hcomm : (fun y ↦ iteratedDerivWithin i2 (fun s ↦ G1 s y) (Icc B.tIn B.τ) t) =
        pd 0 (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ s y) (Icc B.tIn B.τ) t) := by
      funext y; rw [hG1]; exact (Layer.timeRows_recip_aux_comm hab 0 i2 Fθ hFθs t ht y).symm
    rw [hcomm]
    refine Layer.cn_le_of_cnorm_le (by have := hGz0 i2; positivity) ?_
    have hpd := BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le (S := univ) n
      (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ s y) (Icc B.tIn B.τ) t) 0
    rw [Analysis.cnormOn_univ, Analysis.cnormOn_univ] at hpd
    rw [mul_assoc, ← pow_succ']
    exact hpd.trans (hθPc i2 hi2 (n + 1) (by omega))
  have hAc0 : ∀ (c : ℕ) (i : ℕ), 0 ≤ ((c : ℕ) : ℝ) * Aker i t :=
    fun c i ↦ mul_nonneg (Nat.cast_nonneg c) (hAker0 i)
  have hθωc : ∀ (c : ℕ) (i : ℕ), ((c : ℕ) : ℝ) * Aker i t ≤
      B.nu κ p.N * 2 ^ jp * (((c : ℕ) : ℝ) * Aker i t) := fun c i ↦
    le_mul_of_one_le_left (hAc0 c i) hνge
  have hAωc0 : ∀ (c : ℕ) (i : ℕ), 0 ≤ B.nu κ p.N * 2 ^ jp * (((c : ℕ) : ℝ) * Aker i t) :=
    fun c i ↦ (hAc0 c i).trans (hθωc c i)
  set GzS : ℕ → ℕ → ℝ := fun c i2 ↦ Crp (2 * k + 2) * Lb1 *
      ∑ a ∈ Finset.range (i2 + 1),
        Φ ^ a * (B.nu κ p.N * 2 ^ jp * (((c : ℕ) : ℝ) * Aker (i2 - a) t)) with hGzSdef
  have hGzS0 : ∀ c i2, 0 ≤ GzS c i2 := fun c i2 ↦ by
    rw [hGzSdef]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (hCrp1 _)) hLb10)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦ0 _) (hAωc0 c _))
  have hθS1c : ∀ i2 ≤ j', ∀ n ≤ k - j' + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ1 s y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (GzS (jp - 1) i2 * Λ ^ n) := fun i2 hi2 n hn ↦
    hmajor _ _ _ (by positivity) (hLb _ hLS1.1) (hAc0 _) (hθωc _) _ i2 n (by omega)
      (hRP1 i2 (by omega) n (by omega) t ht).1
  have hθS2c : ∀ i2 ≤ j', ∀ n ≤ k - j' + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fθ2 s y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (GzS jp i2 * Λ ^ n) := fun i2 hi2 n hn ↦
    hmajor _ _ _ (by positivity) (hLb _ hLS2.1) (hAc0 _) (hθωc _) _ i2 n (by omega)
      (hRP2 i2 (by omega) n (by omega) t ht).1
  have hωS2c : ∀ i2 ≤ j', ∀ n ≤ k - j' + 2,
      Analysis.cnorm n (fun y ↦ iteratedDerivWithin i2 (fun s ↦ Fω2 s y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (GzS jp i2 * Λ ^ n) := fun i2 hi2 n hn ↦
    hmajor _ _ _ (by positivity) (hLb _ hLS2.2) (hAωc0 _) (fun i ↦ le_rfl) _ i2 n (by omega)
      (hRP2 i2 (by omega) n (by omega) t ht).2
  set T2 : ℝ := 2 * ℓ'' with hT2
  have hT2pos : 0 < T2 := by rw [hT2]; positivity
  have hT2e : T2 = 2 * (2 * ℓ₀) := by rw [hT2, hℓ''def]
  have hT2le : T2 ≤ min (g.R₀ / 4) 1 := by rw [hT2]; exact hTρ
  have h4ℓ₀ : 4 * ℓ₀ ≤ 1 := by rw [hℓ''def] at h4ℓ; linarith
  have hΛ1' : (2 * (2 * ℓ₀))⁻¹ ≤ Λ := by simpa only [hLsc, hℓ''def] using hΛ1
  set KTk : ℕ → ℝ := fun i1 ↦ CkS * K.P ^ (Mβ + 3) * L ^ i1 * T2 ^ (Mβ + 1) with hKTk
  have hKTk0 : ∀ i, 0 ≤ KTk i := fun i ↦ by rw [hKTk]; positivity
  have hKTkle : ∀ i1, Ckf j' * K.P ^ (Mβ + 3) * L ^ i1 * T2 ^ (Mβ + 1) ≤ KTk i1 := fun i1 ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCkle j' hj'k) (pow_nonneg hP0 _))
      (pow_nonneg hL0 _)) (pow_nonneg hT2pos.le _)
  -- rows of a coefficient remainder on the ball of radius `T2 = 4 ℓ₀`
  have hrowsT : ∀ (f : ℝ → R2 → ℝ) (C KT : ℕ → ℝ), (∀ i1, C i1 ≤ KT i1) →
      (∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) T2,
        |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ f s y) (Icc B.tIn B.τ) t) y| ≤
            C i1 * (T2⁻¹) ^ v.length) →
      ∀ i1 ≤ j', ∀ v : List (Fin 2), v.length ≤ k - j' →
        ∀ y ∈ Metric.ball (0 : R2) (2 * (2 * ℓ₀)), |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin i1 (fun s ↦ f s y) (Icc B.tIn B.τ) t) y| ≤
            KT i1 * ((2 * (2 * ℓ₀))⁻¹) ^ v.length := by
    intro f C KT hC hf i1 hi1 v hv y hy
    rw [← hT2e] at hy ⊢
    exact (hf i1 hi1 v (by omega) y hy).trans
      (mul_le_mul_of_nonneg_right (hC i1) (pow_nonneg (inv_nonneg.mpr hT2pos.le) _))
  have hckrows := hrowsT ckf _ KTk hKTkle fun i1 hi1 v hv y hy ↦
    (hKrows T2 hT2pos hT2le i1 hi1 t ht v hv y hy).1
  have hcgrows := hrowsT cgf _ KTk hKTkle fun i1 hi1 v hv y hy ↦
    (hKrows T2 hT2pos hT2le i1 hi1 t ht v hv y hy).2
  have hGzΛ0 : ∀ i, 0 ≤ Gz i * Λ := fun i ↦ mul_nonneg (hGz0 i) hΛ0'
  have hR1 :=
    (time_rates_force_good_transport_ring_s_asm_1_aux_remTerm hab (k - j') j' ckf hcks KTk hKTk0 G1
      hG1s ℓ₀ hℓ₀pos h4ℓ₀ hG1supp (fun i ↦ Gz i * Λ) Λ hGzΛ0 hΛ1' ht hckrows hcnG1).2
  have hR2 :=
    (time_rates_force_good_transport_ring_s_asm_1_aux_remTerm hab (k - j') j' cgf hcgs KTk hKTk0 Fθ
      hFθs ℓ₀ hℓ₀pos h4ℓ₀ hFθsupp Gz Λ hGz0 hΛ1' ht hcgrows hcnθ).2
  obtain ⟨h1f, c1f, c3f, crf, _, hc1s, hc3s, _, hagreeW, _, hWrows⟩ :=
    hCrf j' p K L hwf hBT' hL1 hPL
  set KTw : ℕ → ℝ := fun i1 ↦ CrS * L ^ i1 * T2 ^ (Mβ + 1) with hKTw
  have hKTw0 : ∀ i, 0 ≤ KTw i := fun i ↦ by rw [hKTw]; positivity
  have hKTwle : ∀ i1, Crf j' * L ^ i1 * T2 ^ (Mβ + 1) ≤ KTw i1 := fun i1 ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCrle j' hj'k) (pow_nonneg hL0 _))
      (pow_nonneg hT2pos.le _)
  have hc3rows := hrowsT c3f _ KTw hKTwle fun i1 hi1 v hv y hy ↦
    (hWrows T2 hT2pos hT2le i1 hi1 t ht v hv y hy).2.1
  have hc1rows := hrowsT c1f _ KTw hKTwle fun i1 hi1 v hv y hy ↦
    (hWrows T2 hT2pos hT2le i1 hi1 t ht v hv y hy).1
  obtain ⟨hT3s, hR3⟩ :=
    (time_rates_force_good_rem_ring_s_pot_6_aux_T3term hab (k - j') j' c3f hc3s KTw hKTw0 Fθ Fθ1 Fθ2
      hFθs hFθ1s hFθ2s ℓ₀ hℓ₀pos h4ℓ₀ hFθts Gz (GzS (jp - 1)) (GzS jp) hGz0 (hGzS0 _) (hGzS0 _)
      Λ hΛ1' ht hc3rows (fun i hi n hn ↦ hθPc i hi n (by omega))
      (fun i hi n hn ↦ hθS1c i hi n (by omega)) (fun i hi n hn ↦ hθS2c i hi n (by omega)))
  have hCu0 : 0 ≤ Cu := by linarith
  obtain ⟨hV1s, hV1supp, hV1rows⟩ :=
    hVM p hp hN₉ R K Nprev hH hA j' L hBT' hNL (hm0 ▸ hj'k) bbar hbbar0 hB jp hjp hjpM 1 P
    (Or.inl ⟨rfl, rfl⟩) 1
  obtain ⟨hV2s, hV2supp, hV2rows⟩ :=
    hVM p hp hN₉ R K Nprev hH hA j' L hBT' hNL (hm0 ▸ hj'k) bbar hbbar0 hB jp hjp hjpM (jp - 1) S1
    (Or.inr ⟨by omega, rfl⟩) 1
  set V1 : ℝ → R2 → ℝ := fun s x ↦ Def46r.vMf B R p.N P s x 1
  set V2 : ℝ → R2 → ℝ := fun s x ↦ Def46r.vMf B R p.N S1 s x 1
  set GV : ℕ → ℝ := fun i ↦ Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^ i * p.N ^
      (p.β + i) with hGVdef
  have hGV0 : ∀ i, 0 ≤ GV i := fun i ↦ by
    rw [hGVdef]; have : 0 ≤ Real.log p.N ^ Cu := Real.rpow_nonneg hlog0 _; positivity
  have hVrow : ∀ (V : ℝ → R2 → ℝ),
      (∀ j'' ≤ j' + 1, ∀ k' ≤ p.m0 + 2, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k' (fun x ↦ iteratedDerivWithin j'' (fun s ↦ V s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^ j'' *
            p.N ^ (p.β + k' + j''))) →
      ∀ i ≤ j', ∀ n ≤ k - j' + 1,
        Analysis.cnorm n (fun y ↦ iteratedDerivWithin i (fun s ↦ V s y) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (GV i * p.N ^ n) := by
    intro V hV i hi n hn
    refine (hV i (by omega) n (by omega) t ht).trans (le_of_eq ?_)
    rw [hGVdef, show p.β + (n : ℝ) + (i : ℝ) = (p.β + i) + (n : ℝ) by ring,
        Real.rpow_add hNpos, Real.rpow_natCast]
    ring_nf
  obtain ⟨hT4as, hR4a⟩ :=
    (time_rates_force_good_rem_ring_s_pot_6_aux_T4term hab (k - j') j' c1f hc1s KTw hKTw0
      V1 Fω2 hV1s hFω2s ℓ₀ hℓ₀pos h4ℓ₀ hV1supp GV (GzS jp) hGV0 (hGzS0 _) p.N Λ hNpos.le hNΛ hΛ1'
      ht hc1rows (hVrow V1 hV1rows) (fun i hi n hn ↦ hωS2c i hi n (by omega)))
  obtain ⟨hT4bs, hR4b⟩ :=
    (time_rates_force_good_rem_ring_s_pot_6_aux_T4term hab (k - j') j' c1f hc1s KTw hKTw0
      V2 Fω hV2s hFωs ℓ₀ hℓ₀pos h4ℓ₀ hV2supp GV Gz hGV0 hGz0 p.N Λ hNpos.le hNΛ hΛ1' ht hc1rows
      (hVrow V2 hV2rows) (fun i hi n hn ↦ hωPc i hi n (by omega)))
  have hT1s : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ckf s x * G1 s x) := hcks.mul hG1s
  have hT2s : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ cgf s x * Fθ s x) := hcgs.mul hFθs
  have hzero : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ₀ →
      Fθ s x = 0 ∧ G1 s x = 0 ∧ pd 0 (fun z ↦ Fθ s z * (Fθ1 s z + Fθ2 s z)) x = 0 ∧
        Fω s x = 0 ∧ Fω2 s x = 0 := by
    intro s hs x hx
    have hxθ : x ∉ tsupport (Fθ s) := fun h ↦ hx (hFθts s hs h)
    refine ⟨image_eq_zero_of_notMem_tsupport hxθ, ?_, ?_,
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hFωts s hs h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hFω2ts s hs h)⟩
    · rw [hG1]
      exact image_eq_zero_of_notMem_tsupport fun h ↦
        hxθ ((tsupport_iteratedPartialDeriv_subset [0] _) h)
    · exact image_eq_zero_of_notMem_tsupport (f := pd 0 (fun z ↦ Fθ s z * (Fθ1 s z + Fθ2 s z)))
        fun h ↦ hxθ ((tsupport_mul_subset_left) ((tsupport_iteratedPartialDeriv_subset [0] _) h))
  set Qf : ℝ → R2 → ℝ := fun s x ↦
      -(ckf s x * G1 s x + cgf s x * Fθ s x + c3f s x * pd 0 (fun z ↦
        Fθ s z * (Fθ1 s z + Fθ2 s z)) x +
      c1f s x * (V1 s x * Fω2 s x) + c1f s x * (V2 s x * Fω s x)) with hQf
  have hQfs : Layer.EnvSmooth (Icc B.tIn B.τ) Qf :=
    ((((hT1s.add hT2s).add hT3s).add hT4as).add hT4bs).neg
  have hfunω : ∀ s ∈ Icc B.tIn B.τ, ∀ x,
      Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x +
        Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x =
        Qf s x := by
    intro s hs x
    have eT : Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x =
        -((B.kappaEffN s x - B.PMkappa p.M s x) * G1 s x) -
          (B.gzField s x - B.PMgz p.M s x) * Fθ s x -
          ((B.rad s x ^ 3)⁻¹ - B.PMinvR3 p.M s x) * pd 0 (fun z ↦
            Fθ s z * (Fθ1 s z + Fθ2 s z)) x := rfl
    have eS : Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x =
        -(((B.rad s x)⁻¹ - B.PMinvR p.M s x) * (V1 s x * Fω2 s x + V2 s x * Fω s x)) := rfl
    rw [eT, eS]
    simp only [hQf]
    by_cases hx : x ∈ Metric.ball (0 : R2) (g.R₀ / 2)
    · obtain ⟨ek, eg⟩ := hagreeK s hs x hx
      obtain ⟨-, e1, e3, -⟩ := hagreeW s hs x hx
      rw [hM, ← ek, ← eg, ← e1, ← e3]
      ring
    · obtain ⟨z1, z2, z3, z4, z5⟩ := hzero s hs x fun h ↦ hx (Metric.ball_subset_ball hℓ₀R h)
      rw [z1, z2, z3, z4, z5]; ring
  set Qt : R2 → ℝ := fun x ↦ iteratedDerivWithin j' (fun s ↦ Qf s x) (Icc B.tIn B.τ) t with hQt
  have hQeq :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x +
      Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) = Qt := by
    funext x; rw [hQt]; exact iteratedDerivWithin_congr (fun s hs ↦ hfunω s hs x) ht
  have hQts : ContDiff ℝ ∞ Qt := Layer.timeRows_mul_fun_aux_xsmooth hab _ hQfs j' t ht
  set W1 : R2 → ℝ := fun x ↦
      iteratedDerivWithin j' (fun s ↦ ckf s x * G1 s x) (Icc B.tIn B.τ) t with hW1
  set W2 : R2 → ℝ := fun x ↦
      iteratedDerivWithin j' (fun s ↦ cgf s x * Fθ s x) (Icc B.tIn B.τ) t with hW2
  set W3 : R2 → ℝ := fun x ↦
      iteratedDerivWithin j' (fun s ↦ c3f s x * pd 0 (fun z ↦ Fθ s z * (Fθ1 s z + Fθ2 s z)) x)
      (Icc B.tIn B.τ) t with hW3
  set W4 : R2 → ℝ := fun x ↦
      iteratedDerivWithin j' (fun s ↦ c1f s x * (V1 s x * Fω2 s x)) (Icc B.tIn B.τ) t with hW4
  set W5 : R2 → ℝ := fun x ↦
      iteratedDerivWithin j' (fun s ↦ c1f s x * (V2 s x * Fω s x)) (Icc B.tIn B.τ) t with hW5
  have hW1s : ContDiff ℝ ∞ W1 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hT1s j' t ht
  have hW2s : ContDiff ℝ ∞ W2 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hT2s j' t ht
  have hW3s : ContDiff ℝ ∞ W3 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hT3s j' t ht
  have hW4s : ContDiff ℝ ∞ W4 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hT4as j' t ht
  have hW5s : ContDiff ℝ ∞ W5 := Layer.timeRows_mul_fun_aux_xsmooth hab _ hT4bs j' t ht
  have hQtW : Qt = fun x ↦ -(W1 x + W2 x + W3 x + W4 x + W5 x) := by
    funext x
    have hs2 : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ckf s x * G1 s x + cgf s x * Fθ s x) :=
      hT1s.add hT2s
    have hs3 : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ckf s x * G1 s x + cgf s x * Fθ s x +
        c3f s x * pd 0 (fun z ↦ Fθ s z * (Fθ1 s z + Fθ2 s z)) x) := hs2.add hT3s
    have hs4 : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ckf s x * G1 s x + cgf s x * Fθ s x +
        c3f s x * pd 0 (fun z ↦ Fθ s z * (Fθ1 s z + Fθ2 s z)) x +
          c1f s x * (V1 s x * Fω2 s x)) := hs3.add hT4as
    have e4 := time_rates_force_good_rem_ring_s_pot_1_aux_dtAdd hab _ _ hs4 hT4bs j' t ht x
    have e3 := time_rates_force_good_rem_ring_s_pot_1_aux_dtAdd hab _ _ hs3 hT4as j' t ht x
    have e2 := time_rates_force_good_rem_ring_s_pot_1_aux_dtAdd hab _ _ hs2 hT3s j' t ht x
    have e1 := time_rates_force_good_rem_ring_s_pot_1_aux_dtAdd hab _ _ hT1s hT2s j' t ht x
    have eN := time_rates_force_good_rem_ring_s_pot_1_aux_dtNeg (a := B.tIn) (b := B.τ)
      (fun s x ↦ ckf s x * G1 s x + cgf s x * Fθ s x + c3f s x * pd 0 (fun z ↦
        Fθ s z * (Fθ1 s z + Fθ2 s z)) x +
        c1f s x * (V1 s x * Fω2 s x) + c1f s x * (V2 s x * Fω s x)) j' t x
    simp only [hQt, hQf, hW1, hW2, hW3, hW4, hW5] at eN e4 e3 e2 e1 ⊢
    rw [eN, e4, e3, e2, e1]
  have hsum0 : ∀ (KT X : ℕ → ℝ), (∀ i, 0 ≤ KT i) → (∀ i, 0 ≤ X i) →
      0 ≤ ∑ n1 ∈ Finset.range (j' + 1),
        (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KT n1 * ((((k - j' : ℕ) : ℝ) + 1) * X n1))) :=
    fun KT X hKT hX ↦ Finset.sum_nonneg fun n1 _ ↦ by have := hKT n1; have := hX n1; positivity
  have hch0 : ∀ (a b : ℕ) (G H : ℕ → ℝ), (∀ i, 0 ≤ G i) → (∀ i, 0 ≤ H i) →
      0 ≤ ∑ i2 ∈ Finset.range (a + 1), (b.choose i2 : ℝ) * (G i2 * H (a - i2)) :=
    fun a b G H hG hH ↦ Finset.sum_nonneg fun i2 _ ↦ by
      have := hG i2; have := hH (a - i2); positivity
  have hB1_0 := hsum0 KTk (fun n1 ↦ (Gz (j' - n1) * Λ) * Λ ^ (k - j' + 1)) hKTk0 (fun n1 ↦ by
    have := hGzΛ0 (j' - n1); positivity)
  have hB2_0 := hsum0 KTk (fun n1 ↦ Gz (j' - n1) * Λ ^ (k - j' + 1)) hKTk0 (fun n1 ↦ by
    have := hGz0 (j' - n1); positivity)
  have hB3_0 := hsum0 KTw (fun n1 ↦
      ((2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
      (Gz i2 * (GzS (jp - 1) (j' - n1 - i2) + GzS jp (j' - n1 - i2))))) * Λ) * Λ ^
        (k - j' + 1)) hKTw0
    (fun n1 ↦ by
      have := hch0 (j' - n1) (j' - n1) Gz (fun i ↦ GzS (jp - 1) i + GzS jp i) hGz0 (fun i ↦
          add_nonneg (hGzS0 _ i) (hGzS0 _ i))
      positivity)
  have hB4_0 := hsum0 KTw (fun n1 ↦
      (2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
      (GV i2 * GzS jp (j' - n1 - i2))) * Λ ^ (k - j' + 1)) hKTw0
    (fun n1 ↦ by have := hch0 (j' - n1) (j' - n1) GV (GzS jp) hGV0 (hGzS0 _); positivity)
  have hB5_0 := hsum0 KTw (fun n1 ↦
      (2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
      (GV i2 * Gz (j' - n1 - i2))) * Λ ^ (k - j' + 1)) hKTw0
    (fun n1 ↦ by have := hch0 (j' - n1) (j' - n1) GV Gz hGV0 hGz0; positivity)
  have h12 := Layer.cnorm_add_le_ofReal hW1s hW2s hB1_0 hB2_0 hR1 hR2
  have h123 := Layer.cnorm_add_le_ofReal (hW1s.add hW2s) hW3s
      (add_nonneg hB1_0 hB2_0) hB3_0 h12 hR3
  have h1234 := Layer.cnorm_add_le_ofReal ((hW1s.add hW2s).add hW3s) hW4s
      (add_nonneg (add_nonneg hB1_0 hB2_0) hB3_0) hB4_0 h123 hR4a
  have h12345 := Layer.cnorm_add_le_ofReal (((hW1s.add hW2s).add hW3s).add hW4s) hW5s
    (add_nonneg (add_nonneg (add_nonneg hB1_0 hB2_0) hB3_0) hB4_0) hB5_0 h1234 hR4b
  have hQb := Layer.cnorm_neg_le
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg hB1_0 hB2_0) hB3_0) hB4_0) hB5_0) h12345
  set B1 : ℝ := ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTk n1 *
      ((((k - j' : ℕ) : ℝ) + 1) * ((Gz (j' - n1) * Λ) * Λ ^ (k - j' + 1)))))
  set B2 : ℝ := ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTk n1 *
      ((((k - j' : ℕ) : ℝ) + 1) * (Gz (j' - n1) * Λ ^ (k - j' + 1)))))
  set B3 : ℝ := ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
      ((((k - j' : ℕ) : ℝ) + 1) *
        (((2 ^ (k - j' + 2) * (∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
        (Gz i2 * (GzS (jp - 1) (j' - n1 - i2) + GzS jp (j' - n1 - i2))))) * Λ) * Λ ^
          (k - j' + 1)))))
  set B4 : ℝ := ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
      ((((k - j' : ℕ) : ℝ) + 1) *
        ((2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
        (GV i2 * GzS jp (j' - n1 - i2))) * Λ ^ (k - j' + 1)))))
  set B5 : ℝ := ∑ n1 ∈ Finset.range (j' + 1), (j'.choose n1 : ℝ) * (2 * (2 ^ (k - j') * KTw n1 *
      ((((k - j' : ℕ) : ℝ) + 1) *
        ((2 ^ (k - j' + 1) * ∑ i2 ∈ Finset.range (j' - n1 + 1), ((j' - n1).choose i2 : ℝ) *
        (GV i2 * Gz (j' - n1 - i2))) * Λ ^ (k - j' + 1)))))
  have hTOT0 : 0 ≤ B1 + B2 + B3 + B4 + B5 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg hB1_0 hB2_0) hB3_0) hB4_0) hB5_0
  have hQb' : Analysis.cnorm (k - j') Qt ≤ ENNReal.ofReal (B1 + B2 + B3 + B4 + B5) := by
    rw [hQtW]; exact hQb
  have hvan : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ₀ →
      Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x +
        Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x = 0 := by
    intro s hs x hx
    obtain ⟨z1, z2, z3, z4, z5⟩ := hzero s hs x hx
    rw [hfunω s hs x]; simp only [hQf]; rw [z1, z2, z3, z4, z5]; ring
  have hQsupp : tsupport Qt ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    rw [← hQeq]
    exact (Layer.time_rates_force_good_transport_aux_suppT (fun s x ↦
      Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x +
      Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x) ℓ₀
      (fun s hs x hx ↦ by by_contra hb; exact hx (hvan s hs x hb)) j' ht).trans
      (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos]))
  have hQc : HasCompactSupport Qt :=
    (isCompact_closedBall (0 : R2) g.R₀).of_isClosed_subset (isClosed_tsupport _) hQsupp
  have hvel : velCnormRing g (B.xc t) (k - j') (velFormRing Kop (B.xc t) Qt) ≤
      ENNReal.ofReal (CKs * (B1 + B2 + B3 + B4 + B5)) := by
    refine (hCK (k - j') (B.xc t) (hwf.node_ok t ht) Qt hQts hQc hQsupp).trans ?_
    calc (CK (k - j') : ℝ≥0∞) * Analysis.cnorm (k - j') Qt
        ≤ (CK (k - j') : ℝ≥0∞) * ENNReal.ofReal (B1 + B2 + B3 + B4 + B5) := mul_le_mul_right hQb' _
      _ = ENNReal.ofReal ((CK (k - j') : ℝ) * (B1 + B2 + B3 + B4 + B5)) := by norm_num
      _ ≤ ENNReal.ofReal (CKs * (B1 + B2 + B3 + B4 + B5)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCKle (k - j') (by omega)) hTOT0)
  rw [hm0, hQeq]
  refine hvel.trans (ENNReal.ofReal_le_ofReal ?_)
  have hE : max (envScale p R 1 t) 0 ≤ 64 * p.N ^ (-1 + p.β) := by
    refine max_le ?_ (by positivity)
    have hθ0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    have h16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := (hA t ht).2.trans (by linarith)
    have e1 : envScale p R 1 t = R.growth t * p.thetaSeed := by
      unfold envScale; have : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
      rw [this, mul_one]
    rw [e1]; unfold Layer.LayerParams.thetaPark at h16; exact h16
  have hE0 : 0 ≤ max (envScale p R 1 t) 0 := le_max_right _ _
  have hσG : B.sigma κ ≤ p.gauge Cg := by
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hG.kappa.2.1 hG.Aflat.2
            (by linarith [hG.Aflat.1]) (by linarith))
      _ = p.gauge Cg := Real.sqrt_mul_self (by linarith)
  have hνG : B.nu κ p.N ≤ p.N * p.gauge Cg := by
    unfold Layer.Background.nu
    refine mul_le_mul_of_nonneg_left ?_ hNle0
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul hG.kappa.2.1
              ((inv_le_one₀ (by linarith [hG.Aflat.1])).2 hG.Aflat.1 |>.trans hGg1)
            (by have := hG.Aflat.1; positivity) (by linarith)
      _ = p.gauge Cg := Real.sqrt_mul_self (by linarith)
  exact time_rates_force_good_rem_ring_s_pot_6_aux_glue k j' Mβ jp hj'k hjMβ p.N (Real.log p.N)
    (p.gauge Cg) Cg L K.P p.gammaStar CkS CrS (Crp (2 * k + 2)) CωS (Cb k) (B.nu κ p.N)
    (B.sigma κ) (max (envScale p R 1 t) 0) T2 Φ Λ MX Lb1 Cu CKs p.β Cω (fun i ↦ Aker i t) Aω Gz
    GV KTk KTw GzS hN1 hlog1 rfl hGg1 p.β_pos p.β_le (by rw [hp]; exact hexpo) hL1 hP1 hG.P hγ1
    hγG hCkS0 hCrS0 (hCrp1 _) hCω0 hCωle hCωS0 hCb0 hCu0 hCKs0 hν0 hνG hσ0 hσG hE0 hE
    (by rw [hT2, hℓ''def, hℓ₀def]; unfold Layer.LayerParams.ell; ring) hMXdef hLb1 (by rw [hΦdef])
    (by rw [hΛdef]) (fun i ↦ by simp only [hAker, hbbar, Layer.lamPow])
    (fun i ↦ by simp only [hAωdef]) (fun i2 ↦ by rw [hGzdef]) (fun c i2 ↦ by simp only [hGzSdef])
    (fun i ↦ by simp only [hGVdef, hbbar]) (fun i1 ↦ by rw [hKTk]) (fun i1 ↦ by rw [hKTw])
    (hN₁₀f p.N hN₁₀)

end Layer
end Ring
end EulerBlowup
