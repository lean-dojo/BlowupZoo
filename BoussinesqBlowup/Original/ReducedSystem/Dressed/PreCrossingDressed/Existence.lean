/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ODE
import BoussinesqBlowup.Original.ReducedSystem.Prufer
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.ReducedSystem.Dressed.Manoeuvre

/-!
# Dressed pre-crossing runs

Every dressing in the big box admits a pre-crossing run of the dressed system with the bounds of
the undressed one (`flat_preCrossingRun_exists_dressed`). The proof bounds the dressed stage field
under the smooth step control, gets global existence (`flat_preCrossingRun_exists_ode_aux`), and
follows envelopes, positivity before the crossing and the lower and upper energy inequalities of
the coast (`flat_preCrossingRun_exists_dressed_bounds_aux`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup
namespace ReducedSystem

/-- The four components of the dressed stage field under the smooth step control, written out:
`C' = Φ + Λ C + ηadd`, `Φ' = (1 + ε₁) sin (ψ₀ flatStep t) / ψ₀`,
`Θ' = (1 + ε₂) V / (ψ₀ ^ 2 + C ^ 2)` and `V' = (1 + ε₃) τ Θ`. -/
theorem flat_preCrossingRun_exists_field_aux (ψ₀ : ℝ) (d : Dressing) (t : ℝ) (x : St) :
    dressedRsField ψ₀ d t (flatControl t) x 0 = x.Φ + (d.Λ t * x.C + d.ηadd t) ∧
    dressedRsField ψ₀ d t (flatControl t) x 1 = (1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀) ∧
    dressedRsField ψ₀ d t (flatControl t) x 2 = (1 + d.ε₂ t) * (x.V / feedDen ψ₀ x.C) ∧
    dressedRsField ψ₀ d t (flatControl t) x 3 =
      (1 + d.ε₃ t) * (torque ψ₀ (flatStep t) x.C * x.Θ) := by
  simp [dressedRsField, Dressing.η, flatControl]

/-- For `ψ₀ > 0` the rate `sin (ψ₀ flatStep t) / ψ₀` is at most `flatStep t` in absolute value, and
`flatStep t` lies in `[0, 1]`. -/
private theorem flat_preCrossingRun_exists_sinH_aux {ψ₀ : ℝ} (hψ : 0 < ψ₀) (t : ℝ) :
    |sin (ψ₀ * flatStep t) / ψ₀| ≤ flatStep t ∧ 0 ≤ flatStep t ∧ flatStep t ≤ 1 := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux t
  have harg : 0 ≤ ψ₀ * flatStep t := mul_nonneg hψ.le h0
  have hs : |sin (ψ₀ * flatStep t)| ≤ ψ₀ * flatStep t := by
    have := Real.abs_sin_le_abs (x := ψ₀ * flatStep t); rwa [abs_of_nonneg harg] at this
  refine ⟨?_, h0, h1⟩
  rw [abs_div, abs_of_pos hψ, div_le_iff₀ hψ]; linarith

/-- For `0 < ψ₀ ≤ 1` the rate `sin (ψ₀ flatStep t) / ψ₀` is nonnegative. -/
private theorem flat_preCrossingRun_exists_sinH_nonneg_aux {ψ₀ : ℝ} (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1) (t : ℝ) :
    0 ≤ sin (ψ₀ * flatStep t) / ψ₀ := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux t
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hψ.le h0) ?_) hψ.le
  nlinarith [Real.pi_gt_three]

/-- Under the smooth step control the torque is at most `1 + |C|` in absolute value and
`1`-Lipschitz in `C`. -/
private theorem flat_preCrossingRun_exists_torque_aux {ψ₀ : ℝ} (hψ : 0 < ψ₀) (t : ℝ) (C₁ C₂ : ℝ) :
    |torque ψ₀ (flatStep t) C₁| ≤ 1 + |C₁| ∧
      |torque ψ₀ (flatStep t) C₁ - torque ψ₀ (flatStep t) C₂| ≤ |C₁ - C₂| := by
  obtain ⟨hs, _, h1⟩ := flat_preCrossingRun_exists_sinH_aux hψ t
  have hs1 : |sin (ψ₀ * flatStep t) / ψ₀| ≤ 1 := hs.trans h1
  unfold torque
  constructor
  · rw [show C₁ * sin (ψ₀ * flatStep t) / ψ₀ = C₁ * (sin (ψ₀ * flatStep t) / ψ₀) by ring]
    calc _ ≤ |cos (ψ₀ * flatStep t)| + |C₁ * (sin (ψ₀ * flatStep t) / ψ₀)| := abs_sub _ _
      _ ≤ 1 + |C₁| * 1 := by
          rw [abs_mul]
          exact add_le_add (Real.abs_cos_le_one _) (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _))
      _ = 1 + |C₁| := by ring
  · rw [show cos (ψ₀ * flatStep t) - C₁ * sin (ψ₀ * flatStep t) / ψ₀
        - (cos (ψ₀ * flatStep t) - C₂ * sin (ψ₀ * flatStep t) / ψ₀)
        = -((C₁ - C₂) * (sin (ψ₀ * flatStep t) / ψ₀)) by ring, abs_neg, abs_mul]
    calc |C₁ - C₂| * |sin (ψ₀ * flatStep t) / ψ₀| ≤ |C₁ - C₂| * 1 :=
          mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      _ = |C₁ - C₂| := mul_one _

/-- On the ball `‖x‖ ≤ M`, at a time where `|ε₂|, |ε₃| ≤ 0.0015` and `|Λ| ≤ 0.00032`, the dressed
field under the smooth step is Lipschitz in the state. The constant is
`1.00032 + 1.0015 (1 / ψ₀ ^ 2 + 2 M ^ 2 / ψ₀ ^ 4) + 1.0015 (1 + 2 M)`. -/
theorem flat_preCrossingRun_exists_lip_aux {ψ₀ M : ℝ} {d : Dressing} {t : ℝ} (hψ : 0 < ψ₀)
    (hM : 0 ≤ M) (hε₂ : |d.ε₂ t| ≤ 0.0015) (hε₃ : |d.ε₃ t| ≤ 0.0015) (hΛ : |d.Λ t| ≤ 0.00032) :
    LipschitzOnWith (Real.toNNReal (1.00032 + 1.0015 * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) +
        1.0015 * (1 + 2 * M)))
      (fun x : St ↦ dressedRsField ψ₀ d t (flatControl t) x) {x : St | ‖x‖ ≤ M} := by
  set Kr := 1.00032 + 1.0015 * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) + 1.0015 * (1 + 2 * M) with hKr
  have p1 : (0 : ℝ) ≤ 1.0015 * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) := by positivity
  have hK0 : 0 ≤ Kr := by rw [hKr]; linarith
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxB : ‖x‖ ≤ M := hx
  have hyB : ‖y‖ ≤ M := hy
  rw [Real.coe_toNNReal _ hK0]
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hcd : ∀ i, |x i - y i| ≤ dist x y := fun i ↦ dist_le_pi_dist x y i
  have xb : ∀ i, |x i| ≤ M := fun i ↦ (norm_le_pi_norm x i).trans hxB
  have yb : ∀ i, |y i| ≤ M := fun i ↦ (norm_le_pi_norm y i).trans hyB
  obtain ⟨f0, f1, f2, f3⟩ := flat_preCrossingRun_exists_field_aux ψ₀ d t x
  obtain ⟨g0, g1, g2, g3⟩ := flat_preCrossingRun_exists_field_aux ψ₀ d t y
  have e2 : |1 + d.ε₂ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have e3 : |1 + d.ε₃ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [f0, g0]
    simp only [St.Φ, St.C]
    rw [show x 1 + (d.Λ t * x 0 + d.ηadd t) - (y 1 + (d.Λ t * y 0 + d.ηadd t))
      = (x 1 - y 1) + d.Λ t * (x 0 - y 0) by ring]
    calc _ ≤ |x 1 - y 1| + |d.Λ t * (x 0 - y 0)| := abs_add_le _ _
      _ ≤ dist x y + 0.00032 * dist x y := by
          rw [abs_mul]; exact add_le_add (hcd 1)
              (mul_le_mul hΛ (hcd 0) (abs_nonneg _) (by norm_num))
      _ = 1.00032 * dist x y := by ring
      _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
  · simp only [Fin.mk_one]
    rw [f1, g1, sub_self, abs_zero]
    exact mul_nonneg hK0 hd0
  · simp only [Fin.reduceFinMk]
    rw [f2, g2]
    simp only [St.V, St.C]
    rw [← mul_sub, abs_mul]
    have := (flatOverTiltField_lipschitz_comp2_aux (V₂ := y 3) hψ (xb 0) (yb 0) (xb 3)).1
    calc |1 + d.ε₂ t| * |x 3 / feedDen ψ₀ (x 0) - y 3 / feedDen ψ₀ (y 0)|
        ≤ 1.0015 * ((1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * max |x 0 - y 0| |x 3 - y 3|) := by gcongr
      _ ≤ 1.0015 * ((1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * dist x y) := by
          gcongr; exact max_le (hcd 0) (hcd 3)
      _ = 1.0015 * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * dist x y := by ring
      _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
  · simp only [Fin.reduceFinMk]
    rw [f3, g3]
    simp only [St.Θ, St.C]
    rw [← mul_sub, abs_mul]
    obtain ⟨q1, dq⟩ := flat_preCrossingRun_exists_torque_aux hψ t (x 0) (y 0)
    have key : |torque ψ₀ (flatStep t) (x 0) * x 2 - torque ψ₀ (flatStep t) (y 0) * y 2|
        ≤ (1 + 2 * M) * dist x y := by
      rw [show torque ψ₀ (flatStep t) (x 0) * x 2 - torque ψ₀ (flatStep t) (y 0) * y 2
        = torque ψ₀ (flatStep t) (x 0) * (x 2 - y 2)
          + (torque ψ₀ (flatStep t) (x 0) - torque ψ₀ (flatStep t) (y 0)) * y 2 by ring]
      calc _ ≤ |torque ψ₀ (flatStep t) (x 0) * (x 2 - y 2)|
            + |(torque ψ₀ (flatStep t) (x 0) - torque ψ₀ (flatStep t) (y 0)) * y 2| :=
              abs_add_le _ _
        _ ≤ (1 + M) * dist x y + dist x y * M := by
            rw [abs_mul, abs_mul]
            refine add_le_add (mul_le_mul (q1.trans (by linarith [xb 0])) (hcd 2) (abs_nonneg _)
              (by positivity)) (mul_le_mul (dq.trans (hcd 0)) (yb 2) (abs_nonneg _) hd0)
        _ = (1 + 2 * M) * dist x y := by ring
    calc |1 + d.ε₃ t| * |torque ψ₀ (flatStep t) (x 0) * x 2 - torque ψ₀ (flatStep t) (y 0) * y 2|
        ≤ 1.0015 * ((1 + 2 * M) * dist x y) := mul_le_mul e3 key (abs_nonneg _) (by norm_num)
      _ = 1.0015 * (1 + 2 * M) * dist x y := by ring
      _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0

/-- On the ball `‖x‖ ≤ M`, at a time where the dressing satisfies the Big bounds `|εᵢ| ≤ 0.0015`,
`|Λ| ≤ 0.00032` and `|ηadd| ≤ 0.002`, the dressed field under the smooth step is bounded in norm by
`1.00032 M + 0.002 + 1.0015 + 1.0015 M / ψ₀ ^ 2 + 1.0015 (1 + M) M`. -/
private theorem flat_preCrossingRun_exists_bdd_aux {ψ₀ M : ℝ} {d : Dressing} {t : ℝ}
    {x : St} (hψ : 0 < ψ₀)
    (hM : 0 ≤ M) (hε₁ : |d.ε₁ t| ≤ 0.0015) (hε₂ : |d.ε₂ t| ≤ 0.0015) (hε₃ : |d.ε₃ t| ≤ 0.0015)
    (hΛ : |d.Λ t| ≤ 0.00032) (hη : |d.ηadd t| ≤ 0.002) (hx : x ∈ {x : St | ‖x‖ ≤ M}) :
    ‖dressedRsField ψ₀ d t (flatControl t) x‖ ≤
      1.00032 * M + 0.002 + 1.0015 + 1.0015 * M / ψ₀ ^ 2 + 1.0015 * ((1 + M) * M) := by
  have hxB : ‖x‖ ≤ M := hx
  have xb : ∀ i, |x i| ≤ M := fun i ↦ (norm_le_pi_norm x i).trans hxB
  obtain ⟨f0, f1, f2, f3⟩ := flat_preCrossingRun_exists_field_aux ψ₀ d t x
  have e1 : |1 + d.ε₁ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have e2 : |1 + d.ε₂ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have e3 : |1 + d.ε₃ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  obtain ⟨hs, _, h1⟩ := flat_preCrossingRun_exists_sinH_aux hψ t
  have p1 : (0 : ℝ) ≤ 1.0015 * M / ψ₀ ^ 2 := by positivity
  have p2 : (0 : ℝ) ≤ 1.0015 * ((1 + M) * M) := by positivity
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [f0]
    simp only [St.Φ, St.C]
    calc |x 1 + (d.Λ t * x 0 + d.ηadd t)| ≤ |x 1| + (|d.Λ t * x 0| + |d.ηadd t|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ M + (0.00032 * M + 0.002) := by
          rw [abs_mul]
          exact add_le_add (xb 1) (add_le_add
              (mul_le_mul hΛ (xb 0) (abs_nonneg _) (by norm_num)) hη)
      _ = 1.00032 * M + 0.002 := by ring
      _ ≤ _ := by linarith
  · simp only [Fin.mk_one]
    rw [f1, abs_mul]
    calc |1 + d.ε₁ t| * |sin (ψ₀ * flatStep t) / ψ₀| ≤ 1.0015 * 1 :=
          mul_le_mul e1 (hs.trans h1) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · simp only [Fin.reduceFinMk]
    rw [f2]
    simp only [St.V, St.C]
    rw [abs_mul]
    have := (flatOverTiltField_lipschitz_comp2_aux (C₂ := x 0)
        (V₂ := x 3) hψ (xb 0) (xb 0) (xb 3)).2
    calc |1 + d.ε₂ t| * |x 3 / feedDen ψ₀ (x 0)| ≤ 1.0015 * (|x 3| / ψ₀ ^ 2) := by gcongr
      _ ≤ 1.0015 * (M / ψ₀ ^ 2) := by gcongr; exact xb 3
      _ = 1.0015 * M / ψ₀ ^ 2 := by ring
      _ ≤ _ := by linarith
  · simp only [Fin.reduceFinMk]
    rw [f3]
    simp only [St.Θ, St.C]
    rw [abs_mul, abs_mul]
    obtain ⟨q1, -⟩ := flat_preCrossingRun_exists_torque_aux hψ t (x 0) (x 0)
    calc |1 + d.ε₃ t| * (|torque ψ₀ (flatStep t) (x 0)| * |x 2|) ≤ 1.0015 * ((1 + M) * M) :=
          mul_le_mul e3 (mul_le_mul (q1.trans (by linarith [xb 0])) (xb 2) (abs_nonneg _)
            (by positivity)) (by positivity) (by norm_num)
      _ ≤ _ := by linarith

/-- For a `C^1` dressing and a fixed state, the dressed field under the smooth step is continuous in
time. -/
private theorem flat_preCrossingRun_exists_cont_aux {ψ₀ : ℝ} {d : Dressing} (hd : d.IsC1)
    (x : St) (a b : ℝ) :
    ContinuousOn (fun t ↦ dressedRsField ψ₀ d t (flatControl t) x) (Icc a b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have hH : Continuous flatStep := flatStep_contDiff.continuous
  apply Continuous.continuousOn
  unfold dressedRsField Dressing.η torque flatControl
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact continuous_const.add ((h4.continuous.mul continuous_const).add h5.continuous)
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    exact (continuous_const.add h1.continuous).mul
      ((Real.continuous_sin.comp (continuous_const.mul hH)).div_const _)
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact (continuous_const.add h2.continuous).mul continuous_const
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    refine (continuous_const.add h3.continuous).mul (Continuous.mul ?_ continuous_const)
    exact (Real.continuous_cos.comp (continuous_const.mul hH)).sub
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hH))).div_const _)

/-- A priori bounds for the dressed stage under the smooth step, with the Big bounds on the
dressing. A solution on `[0, c]` with `c ≤ L` satisfies `|Φ - Φ(0)| ≤ 1.0015 L`,
`|C| ≤ CL = (|C(0)| + ΦL + 1) e ^ (2 L)` and `Θ ^ 2 + V ^ 2 ≤ (Θ(0) ^ 2 + V(0) ^ 2) e ^ (κ L)` with
an explicit rate `κ`. -/
private theorem flat_preCrossingRun_exists_apriori_aux {ψ₀ L c : ℝ} {d : Dressing}
    {x0 : St} {g : ℝ → St}
    (hψ : 0 < ψ₀) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) (hL : 0 ≤ L)
    (hc : c ∈ Icc 0 L) (hg0 : g 0 = x0) (hgc : ContinuousOn g (Icc 0 c))
    (hgd : ∀ t ∈ Ioo 0 c, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t) :
    let ΦL := |x0.Φ| + 1.0015 * L
    let CL := (|x0.C| + ΦL + 1) * Real.exp (2 * L)
    let EL := (x0.Θ ^ 2 + x0.V ^ 2) * Real.exp ((1.0015 / ψ₀ ^ 2 + 1.0015 * (1 + CL)) * L)
    ∀ t ∈ Icc 0 c, |(g t).Φ - x0.Φ| ≤ 1.0015 * L ∧ |(g t).C| ≤ CL ∧
      (g t).Θ ^ 2 + (g t).V ^ 2 ≤ EL := by
  intro ΦL CL EL
  have h0c : (0 : ℝ) ≤ c := hc.1
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 0 c) := (continuous_apply 0).comp_continuousOn hgc
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 0 c) := (continuous_apply 1).comp_continuousOn hgc
  have hΘc : ContinuousOn (fun s ↦ (g s).Θ) (Icc 0 c) := (continuous_apply 2).comp_continuousOn hgc
  have hVc : ContinuousOn (fun s ↦ (g s).V) (Icc 0 c) := (continuous_apply 3).comp_continuousOn hgc
  have hCd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s ↦ (g s).C)
      ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 0).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 1).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1
  have hΘd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s ↦ (g s).Θ)
      ((1 + d.ε₂ t) * ((g t).V / feedDen ψ₀ (g t).C)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 2).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.1
  have hVd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s ↦ (g s).V)
      ((1 + d.ε₃ t) * (torque ψ₀ (flatStep t) (g t).C * (g t).Θ)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 3).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.2
  have hgS : ∀ i, g 0 i = x0 i := fun i ↦ by rw [hg0]
  have e1 : ∀ s, |1 + d.ε₁ s| ≤ 1.0015 := fun s ↦
    (abs_add_le _ _).trans (by rw [abs_one]; linarith [(heps s).1])
  have e2 : ∀ s, |1 + d.ε₂ s| ≤ 1.0015 := fun s ↦
    (abs_add_le _ _).trans (by rw [abs_one]; linarith [(heps s).2.1])
  have e3 : ∀ s, |1 + d.ε₃ s| ≤ 1.0015 := fun s ↦
    (abs_add_le _ _).trans (by rw [abs_one]; linarith [(heps s).2.2])
  have hΦ' : ∀ s ∈ Ioo 0 c, |(1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀)| ≤ 1.0015 := by
    intro s _
    obtain ⟨h1, -, h3⟩ := flat_preCrossingRun_exists_sinH_aux hψ s
    rw [abs_mul]
    calc _ ≤ 1.0015 * 1 := mul_le_mul (e1 s) (h1.trans h3) (abs_nonneg _) (by norm_num)
      _ = 1.0015 := by ring
  have hm1 : MonotoneOn (fun s ↦ x0.Φ + 1.0015 * s - (g s).Φ) (Icc 0 c) :=
    monotoneOn_of_hasDerivAt_nonneg
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub hΦc)
      (fun s hs ↦ (((hasDerivAt_id s).const_mul (1.0015 : ℝ)).const_add x0.Φ).sub (hΦd s hs))
      (fun s hs ↦ by have := (abs_le.mp (hΦ' s hs)).2; simp only [mul_one]; linarith)
  have hm2 : MonotoneOn (fun s ↦ (g s).Φ + 1.0015 * s - x0.Φ) (Icc 0 c) :=
    monotoneOn_of_hasDerivAt_nonneg
      ((hΦc.add (continuousOn_const.mul continuousOn_id)).sub continuousOn_const)
      (fun s hs ↦ ((hΦd s hs).add ((hasDerivAt_id s).const_mul (1.0015 : ℝ))).sub_const x0.Φ)
      (fun s hs ↦ by have := (abs_le.mp (hΦ' s hs)).1; simp only [mul_one]; linarith)
  have hΦb : ∀ t ∈ Icc 0 c, |(g t).Φ - x0.Φ| ≤ 1.0015 * t := by
    intro t ht
    have h1 := hm1 (left_mem_Icc.mpr h0c) ht ht.1
    have h2 := hm2 (left_mem_Icc.mpr h0c) ht ht.1
    have h0 : (g 0).Φ = x0.Φ := hgS 1
    simp only [mul_zero, add_zero, h0] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hΦL : ∀ t ∈ Icc 0 c, |(g t).Φ| ≤ ΦL := by
    intro t ht
    have := hΦb t ht
    calc |(g t).Φ| = |((g t).Φ - x0.Φ) + x0.Φ| := by ring_nf
      _ ≤ |(g t).Φ - x0.Φ| + |x0.Φ| := abs_add_le _ _
      _ ≤ 1.0015 * L + |x0.Φ| := by nlinarith [ht.2, hc.2]
      _ = ΦL := by change _ = |x0.Φ| + 1.0015 * L; ring
  have hΦL0 : 0 ≤ ΦL := by change 0 ≤ |x0.Φ| + 1.0015 * L; positivity
  set A := |x0.C| + ΦL + 1 with hA
  have hApos : 0 < A := by positivity
  have hwc : ContinuousOn (fun s ↦ A * Real.exp (2 * s)) (Icc 0 c) := by fun_prop
  have hwd : ∀ s, HasDerivAt (fun s ↦ A * Real.exp (2 * s)) (A * (Real.exp (2 * s) * (2 * 1))) s :=
    fun s ↦ (((hasDerivAt_id s).const_mul 2).exp).const_mul A
  have hshell : ∀ t ∈ Ioo 0 c, ∀ Cv : ℝ, |Cv| < A * Real.exp (2 * t) + 1 →
      |(g t).Φ + (d.Λ t * Cv + d.ηadd t)| - A * (Real.exp (2 * t) * (2 * 1)) ≤ 0 := by
    intro t ht Cv hCv
    set w := Real.exp (2 * t)
    have hw1 : 1 ≤ w := Real.one_le_exp (by linarith [ht.1])
    have hΦt := hΦL t ⟨ht.1.le, ht.2.le⟩
    have hΛC : |d.Λ t * Cv| ≤ 0.00032 * (A * w + 1) := by
      rw [abs_mul]; exact mul_le_mul (hΛ t) hCv.le (abs_nonneg _) (by norm_num)
    have h1 : |(g t).Φ + (d.Λ t * Cv + d.ηadd t)| ≤ ΦL + (0.00032 * (A * w + 1) + 0.002) :=
      (abs_add_le _ _).trans (add_le_add hΦt ((abs_add_le _ _).trans (add_le_add hΛC (hη t))))
    have hAw : A ≤ A * w := le_mul_of_one_le_right hApos.le hw1
    have hA' : ΦL + 1 ≤ A := by rw [hA]; linarith [abs_nonneg x0.C]
    have h2 : ΦL + (0.00032 * (A * w + 1) + 0.002) ≤ A * (w * (2 * 1)) := by linarith
    linarith
  have hup : ∀ t ∈ Icc 0 c, (g t).C - A * Real.exp (2 * t) ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)) - A * (Real.exp (2 * s) * (2 * 1)))
      one_pos (hCc.sub hwc) ?_ ?_
    · have h0 : (g 0).C = x0.C := hgS 0
      simp only [mul_zero, Real.exp_zero, mul_one, h0]
      rw [hA]; linarith [le_abs_self x0.C]
    · intro t ht hP hP1
      refine ⟨(hCd t ht).sub (hwd t), ?_⟩
      have hC : |(g t).C| < A * Real.exp (2 * t) + 1 := by
        have hpos : 0 < A * Real.exp (2 * t) := by positivity
        rw [abs_of_pos (by linarith)]; linarith
      have := hshell t ht (g t).C hC
      linarith [le_abs_self ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t))]
  have hlo : ∀ t ∈ Icc 0 c, -(g t).C - A * Real.exp (2 * t) ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ -((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)) - A * (Real.exp (2 * s) * (2 * 1)))
      one_pos (hCc.neg.sub hwc) ?_ ?_
    · have h0 : (g 0).C = x0.C := hgS 0
      simp only [mul_zero, Real.exp_zero, mul_one, h0]
      rw [hA]; linarith [neg_abs_le x0.C]
    · intro t ht hP hP1
      refine ⟨(hCd t ht).neg.sub (hwd t), ?_⟩
      have hC : |(g t).C| < A * Real.exp (2 * t) + 1 := by
        have hpos : 0 < A * Real.exp (2 * t) := by positivity
        rw [abs_of_neg (by linarith)]; linarith
      have := hshell t ht (g t).C hC
      linarith [neg_abs_le ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t))]
  have hCL : ∀ t ∈ Icc 0 c, |(g t).C| ≤ CL := by
    intro t ht
    have h1 := hup t ht
    have h2 := hlo t ht
    have hexp : Real.exp (2 * t) ≤ Real.exp (2 * L) :=
      Real.exp_le_exp.mpr (by linarith [ht.2, hc.2])
    have h3 : A * Real.exp (2 * t) ≤ CL := by nlinarith
    rw [abs_le]; constructor <;> linarith
  set κ := 1.0015 / ψ₀ ^ 2 + 1.0015 * (1 + CL) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hcoef : ∀ t ∈ Ioo 0 c, |(1 + d.ε₂ t) * (1 / feedDen ψ₀ (g t).C)
      + (1 + d.ε₃ t) * torque ψ₀ (flatStep t) (g t).C| ≤ κ := by
    intro t ht
    have hm : ψ₀ ^ 2 ≤ feedDen ψ₀ (g t).C := by unfold feedDen; nlinarith
    have hmpos : 0 < feedDen ψ₀ (g t).C := lt_of_lt_of_le (pow_pos hψ 2) hm
    have t1 : |(1 + d.ε₂ t) * (1 / feedDen ψ₀ (g t).C)| ≤ 1.0015 / ψ₀ ^ 2 := by
      rw [abs_mul, abs_of_pos (div_pos one_pos hmpos)]
      calc _ ≤ 1.0015 * (1 / ψ₀ ^ 2) := mul_le_mul (e2 t)
            (one_div_le_one_div_of_le (pow_pos hψ 2) hm) (by positivity) (by norm_num)
        _ = _ := by ring
    have t2 : |(1 + d.ε₃ t) * torque ψ₀ (flatStep t) (g t).C| ≤ 1.0015 * (1 + CL) := by
      rw [abs_mul]
      have := (flat_preCrossingRun_exists_torque_aux hψ t (g t).C (g t).C).1
      exact mul_le_mul (e3 t) (this.trans (by linarith [hCL t ⟨ht.1.le, ht.2.le⟩])) (abs_nonneg _)
        (by norm_num)
    exact (abs_add_le _ _).trans (by rw [hκ]; exact add_le_add t1 t2)
  have hEd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s ↦ ((g s).Θ ^ 2 + (g s).V ^ 2) * Real.exp (-κ * s))
      ((2 * (g t).Θ * (g t).V * ((1 + d.ε₂ t) * (1 / feedDen ψ₀ (g t).C)
        + (1 + d.ε₃ t) * torque ψ₀ (flatStep t) (g t).C)
        - κ * ((g t).Θ ^ 2 + (g t).V ^ 2)) * Real.exp (-κ * t)) t := by
    intro t ht
    have h := (((hΘd t ht).pow 2).add ((hVd t ht).pow 2)).mul
      (((hasDerivAt_id t).const_mul (-κ)).exp)
    refine h.congr_deriv ?_
    norm_num [id]
    ring
  have hEm : MonotoneOn (fun s ↦ -(((g s).Θ ^ 2 + (g s).V ^ 2) * Real.exp (-κ * s))) (Icc 0 c) := by
    refine monotoneOn_of_hasDerivAt_nonneg (((hΘc.pow 2).add (hVc.pow 2)).mul (by fun_prop)).neg
      (fun s hs ↦ (hEd s hs).neg) ?_
    intro s hs
    have hc' := hcoef s hs
    have hexp : 0 < Real.exp (-κ * s) := Real.exp_pos _
    have key : 2 * (g s).Θ * (g s).V * ((1 + d.ε₂ s) * (1 / feedDen ψ₀ (g s).C)
        + (1 + d.ε₃ s) * torque ψ₀ (flatStep s) (g s).C) ≤ κ * ((g s).Θ ^ 2 + (g s).V ^ 2) := by
      have h2 : |2 * (g s).Θ * (g s).V| ≤ (g s).Θ ^ 2 + (g s).V ^ 2 := by
        rw [abs_le]; constructor <;>
            nlinarith [sq_nonneg ((g s).Θ + (g s).V), sq_nonneg ((g s).Θ - (g s).V)]
      calc _ ≤ |2 * (g s).Θ * (g s).V * ((1 + d.ε₂ s) * (1 / feedDen ψ₀ (g s).C)
            + (1 + d.ε₃ s) * torque ψ₀ (flatStep s) (g s).C)| := le_abs_self _
        _ = |2 * (g s).Θ * (g s).V| * |(1 + d.ε₂ s) * (1 / feedDen ψ₀ (g s).C)
            + (1 + d.ε₃ s) * torque ψ₀ (flatStep s) (g s).C| := abs_mul _ _
        _ ≤ ((g s).Θ ^ 2 + (g s).V ^ 2) * κ := mul_le_mul h2 hc' (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_right (sub_nonpos.mpr key) hexp.le
    rw [zero_mul] at this
    linarith
  have hE : ∀ t ∈ Icc 0 c, (g t).Θ ^ 2 + (g t).V ^ 2 ≤ EL := by
    intro t ht
    have h := hEm (left_mem_Icc.mpr h0c) ht ht.1
    have h0Θ : (g 0).Θ = x0.Θ := hgS 2
    have h0V : (g 0).V = x0.V := hgS 3
    simp only [mul_zero, Real.exp_zero, mul_one, h0Θ, h0V, neg_le_neg_iff] at h
    have hexp : Real.exp (-κ * t) * Real.exp (κ * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : (g t).Θ ^ 2 + (g t).V ^ 2 ≤ (x0.Θ ^ 2 + x0.V ^ 2) * Real.exp (κ * t) := by
      have := mul_le_mul_of_nonneg_right h (Real.exp_pos (κ * t)).le
      rw [mul_assoc, hexp, mul_one] at this; exact this
    have h3 : Real.exp (κ * t) ≤ Real.exp (κ * L) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hc.2) hκ0)
    calc _ ≤ (x0.Θ ^ 2 + x0.V ^ 2) * Real.exp (κ * t) := h2
      _ ≤ (x0.Θ ^ 2 + x0.V ^ 2) * Real.exp (κ * L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = EL := by rw [hκ]
  intro t ht
  exact ⟨(hΦb t ht).trans (by nlinarith [ht.2, hc.2]), hCL t ht, hE t ht⟩

/-- Global existence for the dressed stage under the smooth step. For a `C^1` dressing with the Big
bounds, every starting state has a solution on `[0, L]`. The a priori bounds keep the solution
inside a ball where the field is Lipschitz. -/
private theorem flat_preCrossingRun_exists_ode_aux {ψ₀ L : ℝ} {d : Dressing}
    (hψ : 0 < ψ₀) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) (hL : 0 ≤ L) (x0 : St) :
    ∃ g : ℝ → St, g 0 = x0 ∧ ContinuousOn g (Icc 0 L) ∧
      ∀ t ∈ Ioo 0 L, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t := by
  set ΦL := |x0.Φ| + 1.0015 * L with hΦL
  set CL := (|x0.C| + ΦL + 1) * Real.exp (2 * L) with hCL
  set EL := (x0.Θ ^ 2 + x0.V ^ 2) * Real.exp ((1.0015 / ψ₀ ^ 2 + 1.0015 * (1 + CL)) * L) with hEL
  have hCL0 : 0 ≤ CL := by positivity
  set ρ := 1.0015 * L + (CL + |x0.C|) + (Real.sqrt EL + |x0.Θ|) + (Real.sqrt EL + |x0.V|) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set M := ‖x0‖ + ρ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hballM : Metric.closedBall x0 (ρ + 1) ⊆ {x : St | ‖x‖ ≤ M} := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    change ‖x‖ ≤ M
    calc ‖x‖ = ‖x0 + (x - x0)‖ := by congr 1; abel
      _ ≤ ‖x0‖ + ‖x - x0‖ := norm_add_le _ _
      _ = ‖x0‖ + dist x x0 := by rw [dist_eq_norm]
      _ ≤ ‖x0‖ + (ρ + 1) := by linarith
      _ = M := by rw [hM]; ring
  have hK0 : 0 ≤ 1.00032 * M + 0.002 + 1.0015 + 1.0015 * M / ψ₀ ^ 2 + 1.0015 * ((1 + M) * M) := by
    positivity
  have hapr : ∀ c ∈ Icc 0 L, ∀ g : ℝ → St, g 0 = x0 → ContinuousOn g (Icc 0 c) →
      (∀ t ∈ Ioo 0 c, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t) →
      ∀ t ∈ Icc 0 c, g t ∈ Metric.closedBall x0 ρ := by
    intro c hc g hg0 hgc hgd t ht
    obtain ⟨h1, h2, h3⟩ := flat_preCrossingRun_exists_apriori_aux hψ heps hΛ hη hL hc
        hg0 hgc hgd t ht
    rw [← hΦL] at h2 h3
    rw [← hCL] at h2 h3
    rw [← hEL] at h3
    rw [Metric.mem_closedBall, dist_pi_le_iff hρ0]
    intro i
    rw [Real.dist_eq]
    have hΘ : |(g t).Θ| ≤ Real.sqrt EL :=
      Real.abs_le_sqrt (by linarith only [h3, sq_nonneg (g t).V])
    have hV : |(g t).V| ≤ Real.sqrt EL :=
      Real.abs_le_sqrt (by linarith only [h3, sq_nonneg (g t).Θ])
    have hs0 : 0 ≤ Real.sqrt EL := Real.sqrt_nonneg _
    fin_cases i
    · change |(g t).C - x0.C| ≤ ρ
      calc _ ≤ |(g t).C| + |x0.C| := abs_sub _ _
        _ ≤ CL + |x0.C| := by linarith only [h2]
        _ ≤ ρ := by rw [hρ]; linarith only [hs0, abs_nonneg x0.Θ, abs_nonneg x0.V, hL]
    · change |(g t).Φ - x0.Φ| ≤ ρ
      calc _ ≤ 1.0015 * L := h1
        _ ≤ ρ := by
          rw [hρ]; linarith only [hs0, abs_nonneg x0.Θ, abs_nonneg x0.V, abs_nonneg x0.C, hCL0]
    · change |(g t).Θ - x0.Θ| ≤ ρ
      calc _ ≤ |(g t).Θ| + |x0.Θ| := abs_sub _ _
        _ ≤ Real.sqrt EL + |x0.Θ| := by linarith only [hΘ]
        _ ≤ ρ := by rw [hρ]; linarith only [hs0, abs_nonneg x0.V, abs_nonneg x0.C, hCL0, hL]
    · change |(g t).V - x0.V| ≤ ρ
      calc _ ≤ |(g t).V| + |x0.V| := abs_sub _ _
        _ ≤ Real.sqrt EL + |x0.V| := by linarith only [hV]
        _ ≤ ρ := by rw [hρ]; linarith only [hs0, abs_nonneg x0.Θ, abs_nonneg x0.C, hCL0, hL]
  obtain ⟨g, hg0, hgc, hgd, -⟩ := BoussinesqBlowup.Kit.ode_exists_global (E := St)
    (v := fun t x ↦ dressedRsField ψ₀ d t (flatControl t) x)
    (S := Metric.closedBall x0 (ρ + 1)) (S₀ := Metric.closedBall x0 ρ)
    (K := Real.toNNReal (1.00032 + 1.0015 * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) +
      1.0015 * (1 + 2 * M)))
    (L := Real.toNNReal (1.00032 * M + 0.002 + 1.0015 + 1.0015 * M / ψ₀ ^ 2 +
      1.0015 * ((1 + M) * M)))
    (R := 1) (a := 0) (b := L) (x₀ := x0) hL one_pos
    (fun x hx ↦ Metric.closedBall_subset_closedBall'
      (by rw [Metric.mem_closedBall] at hx; linarith))
    (fun t _ ↦
      (flat_preCrossingRun_exists_lip_aux hψ hM0 (heps t).2.1 (heps t).2.2 (hΛ t)).mono hballM)
    (fun x _ ↦ flat_preCrossingRun_exists_cont_aux hd x 0 L)
    (fun t _ x hx ↦ by
      rw [Real.coe_toNNReal _ hK0]
      exact flat_preCrossingRun_exists_bdd_aux hψ hM0 (heps t).1 (heps t).2.1
          (heps t).2.2 (hΛ t) (hη t)
        (hballM hx))
    hapr
  exact ⟨g, hg0, hgc, hgd⟩

/-- The trivial dressing is `C^1` and satisfies the Big bounds `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and
`|ηadd| ≤ 0.002`. -/
theorem flat_preCrossingRun_exists_triv_aux :
    Dressing.trivial.IsC1 ∧ (∀ s, |Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |Dressing.trivial.ε₃ s| ≤ 0.0015) ∧ (∀ s, |Dressing.trivial.Λ s| ≤ 0.00032) ∧
      (∀ s, |Dressing.trivial.ηadd s| ≤ 0.002) := by
  refine ⟨⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩,
      ?_, ?_, ?_⟩ <;>
    intro s <;> simp [Dressing.trivial] <;> norm_num

/-- Numerical facts for `0 < ψ₀ ≤ 1 / 100`: `tan ψ₀ > 0`, `1 ≤ tan ψ₀ / ψ₀ ≤ 1.0001` and
`0.99997 ≤ sin ψ₀ / ψ₀ ≤ 1`. -/
theorem flat_preCrossingRun_exists_num_aux {ψ₀ : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) :
    0 < tan ψ₀ ∧ 1 ≤ tan ψ₀ / ψ₀ ∧ tan ψ₀ / ψ₀ ≤ 1.0001 ∧ 0.99997 ≤ sin ψ₀ / ψ₀ ∧
    sin ψ₀ / ψ₀ ≤ 1 := by
  obtain ⟨htan, hT1, -⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  have hcos : 0.99995 ≤ cos ψ₀ := by cas
  have hcpos : 0 < cos ψ₀ := by linarith
  have hsin : sin ψ₀ ≤ ψ₀ := Real.sin_le hψ.le
  have hsin2 : ψ₀ - ψ₀ ^ 3 / 6 < sin ψ₀ := Real.sin_gt_sub_cube hψ
  refine ⟨htan, hT1, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hψ, Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos]; nlinarith
  · rw [le_div_iff₀ hψ]
    have : ψ₀ ^ 3 / 6 ≤ 0.00003 * ψ₀ := by nlinarith [pow_pos hψ 2]
    linarith
  · rw [div_le_iff₀ hψ]; linarith

/-- Envelopes for a dressed solution from the starting state (5.2) on `[0, T]`, `0 < T ≤ 4`, under
the smooth step, with `0 ≤ ψ₀ c₀ ≤ 1 / 100` and the Big bounds. The rate `Φ` is monotone and starts
at `0`, `C` starts at `ψ₀ c₀`, and `0 ≤ Φ ≤ 1.0015 t` and
`ψ₀ c₀ - 0.01 t ≤ C ≤ ψ₀ c₀ + 1.0015 t ^ 2 / 2 + 0.01 t`. -/
theorem flat_preCrossingRun_exists_dressed_core_aux {ψ₀ c₀ Θ₀ w T : ℝ} {d : Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hc₀ : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) (hT0 : 0 < T) (hT4 : T ≤ 4)
    (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t) :
    MonotoneOn (fun s ↦ (g s).Φ) (Icc 0 T) ∧ (g 0).Φ = 0 ∧ (g 0).C = ψ₀ * c₀ ∧
    (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ ∧ (g t).Φ ≤ 1.0015 * t ∧
      ψ₀ * c₀ - 0.01 * t ≤ (g t).C ∧ (g t).C ≤ ψ₀ * c₀ + 1.0015 * t ^ 2 / 2 + 0.01 * t) := by
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 0 T) := (continuous_apply 0).comp_continuousOn hgc
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 0 T) := (continuous_apply 1).comp_continuousOn hgc
  have hCd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ (g s).C)
      ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 0).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 1).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1
  have hΦ0 : (g 0).Φ = 0 := by rw [hg0]; simp [rsInit, St.Φ]
  have hC0 : (g 0).C = ψ₀ * c₀ := by rw [hg0]; simp [rsInit, St.C]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT0.le
  have hε₁ : ∀ s, -0.0015 ≤ d.ε₁ s ∧ d.ε₁ s ≤ 0.0015 := fun s ↦ abs_le.mp (heps s).1
  have hη' : ∀ s, -0.002 ≤ d.ηadd s ∧ d.ηadd s ≤ 0.002 := fun s ↦ abs_le.mp (hη s)
  have hsH : ∀ t, 0 ≤ sin (ψ₀ * flatStep t) / ψ₀ ∧ sin (ψ₀ * flatStep t) / ψ₀ ≤ flatStep t ∧
      flatStep t ≤ 1 := fun t ↦
    ⟨flat_preCrossingRun_exists_sinH_nonneg_aux hψ (by linarith) t,
      (le_abs_self _).trans (flat_preCrossingRun_exists_sinH_aux hψ t).1,
      (flat_preCrossingRun_exists_sinH_aux hψ t).2.2⟩
  have hΦ'0 : ∀ t, 0 ≤ (1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀) := fun t ↦
    mul_nonneg (by linarith [(hε₁ t).1]) (hsH t).1
  have hΦ'1 : ∀ t, (1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀) ≤ 1.0015 * flatStep t := fun t ↦
    mul_le_mul (by linarith [(hε₁ t).2]) (hsH t).2.1 (hsH t).1 (by norm_num)
  have hΦm : MonotoneOn (fun s ↦ (g s).Φ) (Icc 0 T) :=
    monotoneOn_of_hasDerivAt_nonneg hΦc hΦd (fun s _ ↦ hΦ'0 s)
  have hΦnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ := fun t ht ↦ by
    have := hΦm h0I ht ht.1; simp only [hΦ0] at this; exact this
  have hm1 : MonotoneOn (fun s ↦ 1.0015 * s - (g s).Φ) (Icc 0 T) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.mul continuousOn_id).sub hΦc)
      (fun s hs ↦ ((hasDerivAt_id s).const_mul (1.0015 : ℝ)).sub (hΦd s hs))
      (fun s _ ↦ by have := hΦ'1 s; have := (hsH s).2.2; simp only [mul_one]; nlinarith)
  have hΦub : ∀ t ∈ Icc (0 : ℝ) T, (g t).Φ ≤ 1.0015 * t := fun t ht ↦ by
    have := hm1 h0I ht ht.1; simp only [mul_zero, hΦ0, sub_zero] at this; linarith
  have hCup : ∀ t ∈ Icc (0 : ℝ) T, (g t).C - (ψ₀ * c₀ + 1.0015 * t ^ 2 / 2 + 0.01 * t) ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)) - (1.0015 * (2 * s) / 2 + 0.01))
      one_pos (hCc.sub (by fun_prop)) ?_ ?_
    · simp [hC0]
    · intro t ht hP hP1
      refine ⟨(hCd t ht).sub ?_, ?_⟩
      · have h := ((hasDerivAt_const t (ψ₀ * c₀)).add
          ((((hasDerivAt_id t).pow 2).const_mul (1.0015 : ℝ)).div_const 2)).add
          ((hasDerivAt_id t).const_mul (0.01 : ℝ))
        refine h.congr_deriv ?_
        norm_num [id]
      · have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
        have hΦt := hΦub t htI
        have hCabs : |(g t).C| ≤ 10 := by
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, hc₀.1, hc₀.2, hT4]
        have : |d.Λ t * (g t).C| ≤ 0.00032 * 10 := by
          rw [abs_mul]; exact mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)
        have := (abs_le.mp this).2
        have := (hη' t).2
        change ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) - (1.0015 * (2 * t) / 2 + 0.01) ≤ 0
        linarith
  have hClo : ∀ t ∈ Icc (0 : ℝ) T, (ψ₀ * c₀ - 0.01 * t) - (g t).C ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ (-0.01) - ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)))
      one_pos
        ((by fun_prop : ContinuousOn (fun s : ℝ ↦ ψ₀ * c₀ - 0.01 * s) (Icc 0 T)).sub hCc) ?_ ?_
    · simp [hC0]
    · intro t ht hP hP1
      refine ⟨?_, ?_⟩
      · have h := ((hasDerivAt_id t).const_mul (0.01 : ℝ)).const_sub (ψ₀ * c₀)
        exact (h.congr_deriv (by simp)).sub (hCd t ht)
      · have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
        have hΦt := hΦnn t htI
        have hCabs : |(g t).C| ≤ 10 := by
          rw [abs_le]
          constructor <;> linarith only [hP, hP1, hc₀.1, hc₀.2, ht.1, ht.2, hT4]
        have : |d.Λ t * (g t).C| ≤ 0.00032 * 10 := by
          rw [abs_mul]; exact mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)
        have := (abs_le.mp this).1
        have := (hη' t).1
        change (-0.01) - ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) ≤ 0
        linarith
  have henv : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ ∧ (g t).Φ ≤ 1.0015 * t ∧
      ψ₀ * c₀ - 0.01 * t ≤ (g t).C ∧ (g t).C ≤ ψ₀ * c₀ + 1.0015 * t ^ 2 / 2 + 0.01 * t := fun t ht ↦
    ⟨hΦnn t ht, hΦub t ht, by linarith [hClo t ht], by linarith [hCup t ht]⟩
  exact ⟨hΦm, hΦ0, hC0, henv⟩

/-- The envelopes of `flat_preCrossingRun_exists_dressed_core_aux` for `1 ≤ T ≤ 4`, with two more
bounds. At the end of the ramp `C(1) ≤ ψ₀ c₀ + 0.32`. During the coast `[1, T]`, with
`k = sin ψ₀ / ψ₀`, the rate grows at least like `Φ(1) + 0.9985 k (t - 1)` and the turn at least like
`C(1) + 0.9985 k (t - 1) ^ 2 / 2 - 0.0052 (t - 1)`. -/
theorem flat_preCrossingRun_exists_dressed_env_aux {ψ₀ c₀ Θ₀ w T : ℝ} {d : Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hc₀ : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) (hT1 : 1 ≤ T) (hT4 : T ≤ 4)
    (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t) :
    MonotoneOn (fun s ↦ (g s).Φ) (Icc 0 T) ∧ (g 0).Φ = 0 ∧ (g 0).C = ψ₀ * c₀ ∧
    (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ ∧ (g t).Φ ≤ 1.0015 * t ∧
      ψ₀ * c₀ - 0.01 * t ≤ (g t).C ∧ (g t).C ≤ ψ₀ * c₀ + 1.0015 * t ^ 2 / 2 + 0.01 * t) ∧
    (g 1).C ≤ ψ₀ * c₀ + 0.32 ∧
    (∀ t ∈ Icc (1 : ℝ) T, (g 1).Φ + 0.9985 * (sin ψ₀ / ψ₀) * (t - 1) ≤ (g t).Φ ∧
      (g 1).C + 0.9985 * (sin ψ₀ / ψ₀) * (t - 1) ^ 2 / 2 - 0.0052 * (t - 1) ≤ (g t).C) := by
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 0 T) := (continuous_apply 0).comp_continuousOn hgc
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 0 T) := (continuous_apply 1).comp_continuousOn hgc
  have hCd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ (g s).C)
      ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 0).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 1).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1
  have hΦ0 : (g 0).Φ = 0 := by rw [hg0]; simp [rsInit, St.Φ]
  have hC0 : (g 0).C = ψ₀ * c₀ := by rw [hg0]; simp [rsInit, St.C]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr (by linarith)
  have hε₁ : ∀ s, -0.0015 ≤ d.ε₁ s ∧ d.ε₁ s ≤ 0.0015 := fun s ↦ abs_le.mp (heps s).1
  have hη' : ∀ s, -0.002 ≤ d.ηadd s ∧ d.ηadd s ≤ 0.002 := fun s ↦ abs_le.mp (hη s)
  have hsH : ∀ t, 0 ≤ sin (ψ₀ * flatStep t) / ψ₀ ∧ sin (ψ₀ * flatStep t) / ψ₀ ≤ flatStep t ∧
      flatStep t ≤ 1 := fun t ↦
    ⟨flat_preCrossingRun_exists_sinH_nonneg_aux hψ (by linarith) t,
      (le_abs_self _).trans (flat_preCrossingRun_exists_sinH_aux hψ t).1,
      (flat_preCrossingRun_exists_sinH_aux hψ t).2.2⟩
  have hΦ'0 : ∀ t, 0 ≤ (1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀) := fun t ↦
    mul_nonneg (by linarith [(hε₁ t).1]) (hsH t).1
  have hΦ'1 : ∀ t, (1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀) ≤ 1.0015 * flatStep t := fun t ↦
    mul_le_mul (by linarith [(hε₁ t).2]) (hsH t).2.1 (hsH t).1 (by norm_num)
  have hΦm : MonotoneOn (fun s ↦ (g s).Φ) (Icc 0 T) :=
    monotoneOn_of_hasDerivAt_nonneg hΦc hΦd (fun s _ ↦ hΦ'0 s)
  have hΦnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ := fun t ht ↦ by
    have := hΦm h0I ht ht.1; simp only [hΦ0] at this; exact this
  have hm1 : MonotoneOn (fun s ↦ 1.0015 * s - (g s).Φ) (Icc 0 T) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.mul continuousOn_id).sub hΦc)
      (fun s hs ↦ ((hasDerivAt_id s).const_mul (1.0015 : ℝ)).sub (hΦd s hs))
      (fun s _ ↦ by have := hΦ'1 s; have := (hsH s).2.2; simp only [mul_one]; nlinarith)
  have hΦub : ∀ t ∈ Icc (0 : ℝ) T, (g t).Φ ≤ 1.0015 * t := fun t ht ↦ by
    have := hm1 h0I ht ht.1; simp only [mul_zero, hΦ0, sub_zero] at this; linarith
  have hCup : ∀ t ∈ Icc (0 : ℝ) T, (g t).C - (ψ₀ * c₀ + 1.0015 * t ^ 2 / 2 + 0.01 * t) ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)) - (1.0015 * (2 * s) / 2 + 0.01))
      one_pos (hCc.sub (by fun_prop)) ?_ ?_
    · simp [hC0]
    · intro t ht hP hP1
      refine ⟨(hCd t ht).sub ?_, ?_⟩
      · have h := ((hasDerivAt_const t (ψ₀ * c₀)).add
          ((((hasDerivAt_id t).pow 2).const_mul (1.0015 : ℝ)).div_const 2)).add
          ((hasDerivAt_id t).const_mul (0.01 : ℝ))
        refine h.congr_deriv ?_
        norm_num [id]
      · have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
        have hΦt := hΦub t htI
        have hCabs : |(g t).C| ≤ 10 := by
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, hc₀.1, hc₀.2, hT4]
        have : |d.Λ t * (g t).C| ≤ 0.00032 * 10 := by
          rw [abs_mul]; exact mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)
        have := (abs_le.mp this).2
        have := (hη' t).2
        change ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) - (1.0015 * (2 * t) / 2 + 0.01) ≤ 0
        linarith
  have hClo : ∀ t ∈ Icc (0 : ℝ) T, (ψ₀ * c₀ - 0.01 * t) - (g t).C ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ (-0.01) - ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)))
      one_pos
        ((by fun_prop : ContinuousOn (fun s : ℝ ↦ ψ₀ * c₀ - 0.01 * s) (Icc 0 T)).sub hCc) ?_ ?_
    · simp [hC0]
    · intro t ht hP hP1
      refine ⟨?_, ?_⟩
      · have h := ((hasDerivAt_id t).const_mul (0.01 : ℝ)).const_sub (ψ₀ * c₀)
        exact (h.congr_deriv (by simp)).sub (hCd t ht)
      · have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
        have hΦt := hΦnn t htI
        have hCabs : |(g t).C| ≤ 10 := by
          rw [abs_le]
          constructor <;> linarith only [hP, hP1, hc₀.1, hc₀.2, ht.1, ht.2, hT4]
        have : |d.Λ t * (g t).C| ≤ 0.00032 * 10 := by
          rw [abs_mul]; exact mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)
        have := (abs_le.mp this).1
        have := (hη' t).1
        change (-0.01) - ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) ≤ 0
        linarith
  have henv : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ ∧ (g t).Φ ≤ 1.0015 * t ∧
      ψ₀ * c₀ - 0.01 * t ≤ (g t).C ∧ (g t).C ≤ ψ₀ * c₀ + 1.0015 * t ^ 2 / 2 + 0.01 * t := fun t ht ↦
    ⟨hΦnn t ht, hΦub t ht, by linarith [hClo t ht], by linarith [hCup t ht]⟩
  have hC10 : ∀ t ∈ Icc (0 : ℝ) T, |(g t).C| ≤ 10 := by
    intro t ht
    obtain ⟨-, -, h1, h2⟩ := henv t ht
    rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, hc₀.1, hc₀.2, hT4]
  have hC' : ∀ t ∈ Ioo (0 : ℝ) T, |d.Λ t * (g t).C + d.ηadd t| ≤ 0.0052 := by
    intro t ht
    have : |d.Λ t * (g t).C| ≤ 0.00032 * 10 := by
      rw [abs_mul]; exact mul_le_mul (hΛ t) (hC10 t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith [hη t])
  have hH12 : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), (1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀) ≤
      1.0015 / 2 := by
    intro s hs
    have h1 := flatStep_monotone.1 hs.2.le
    have h2 := flatStep_symm (1 / 2)
    norm_num at h2
    have := hΦ'1 s
    linarith
  have hsubA : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (by linarith)
  have hsubB : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 T := Icc_subset_Icc (by norm_num) hT1
  have hg₁ : MonotoneOn (fun s ↦ 1.0015 * s / 2 - (g s).Φ) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg
      (((continuousOn_const.mul continuousOn_id).div_const 2).sub (hΦc.mono hsubA))
      (fun s hs ↦ (((hasDerivAt_id s).const_mul (1.0015 : ℝ)).div_const 2).sub
        (hΦd s ⟨hs.1, by linarith [hs.2]⟩))
      (fun s hs ↦ by have := hH12 s hs; simp only [mul_one]; linarith)
  have hΦa : ∀ s ∈ Icc (0 : ℝ) (1 / 2), (g s).Φ ≤ 1.0015 * s / 2 := by
    intro s hs
    have h := hg₁ (left_mem_Icc.mpr (by norm_num)) hs hs.1
    simp only [mul_zero, zero_div, hΦ0, sub_zero] at h; linarith
  have hg₂ : MonotoneOn (fun s ↦ 1.0015 * s ^ 2 / 4 + 0.0052 * s - (g s).C) (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivAt_nonneg
      ((((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 4).add
        (continuousOn_const.mul continuousOn_id)).sub (hCc.mono hsubA))
      (fun s hs ↦ (((((hasDerivAt_id s).pow 2).const_mul (1.0015 : ℝ)).div_const 4).add
        ((hasDerivAt_id s).const_mul (0.0052 : ℝ))).sub (hCd s ⟨hs.1, by linarith [hs.2]⟩))
      (fun s hs ↦ by
        have := hΦa s ⟨hs.1.le, hs.2.le⟩
        have := (abs_le.mp (hC' s ⟨hs.1, by linarith [hs.2]⟩)).2
        simp only [Nat.cast_ofNat, id, mul_one]
        linarith)
  have hChalf : (g (1 / 2)).C ≤ ψ₀ * c₀ + 1.0015 / 16 + 0.0026 := by
    have h := hg₂ (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    simp only [hC0] at h; norm_num at h; linarith
  have hg₃ : MonotoneOn (fun s ↦ 1.0015 * (1 / 4 + (s - 1 / 2)) - (g s).Φ) (Icc (1 / 2) 1) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_id.sub continuousOn_const))).sub (hΦc.mono hsubB))
      (fun s hs ↦
        ((((hasDerivAt_id s).sub_const (1/2 : ℝ)).const_add (1/4 : ℝ)).const_mul (1.0015 : ℝ)).sub
        (hΦd s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      (fun s _ ↦ by have := hΦ'1 s; have := (hsH s).2.2; simp only [mul_one]; nlinarith)
  have hΦb : ∀ s ∈ Icc (1 / 2 : ℝ) 1, (g s).Φ ≤ 1.0015 * (1 / 4 + (s - 1 / 2)) := by
    intro s hs
    have hhalf : (g (1 / 2)).Φ ≤ 1.0015 / 4 := by grind
    have h := hg₃ (left_mem_Icc.mpr (by norm_num)) hs hs.1
    simp only [sub_self, add_zero] at h; linarith
  have hg₄ : MonotoneOn
      (fun s ↦ 1.0015 * ((1 / 4) * (s - 1 / 2) + (s - 1 / 2) ^ 2 / 2) +
        0.0052 * (s - 1 / 2) - (g s).C)
      (Icc (1 / 2) 1) :=
    monotoneOn_of_hasDerivAt_nonneg (((continuousOn_const.mul ((continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const)).add
          (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2))).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub (hCc.mono hsubB))
      (fun s hs ↦ ((((((hasDerivAt_id s).sub_const (1/2 : ℝ)).const_mul (1/4 : ℝ)).add
        ((((hasDerivAt_id s).sub_const (1/2 : ℝ)).pow 2).div_const 2)).const_mul (1.0015 : ℝ)).add
        (((hasDerivAt_id s).sub_const (1/2 : ℝ)).const_mul (0.0052 : ℝ))).sub
        (hCd s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      (fun s hs ↦ by
        have := hΦb s ⟨hs.1.le, hs.2.le⟩
        have := (abs_le.mp (hC' s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2
        simp only [Nat.cast_ofNat, id, mul_one]
        linarith)
  have hC1 : (g 1).C ≤ ψ₀ * c₀ + 0.32 := by
    have h := hg₄ (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    norm_num at h; linarith
  have hsubC : Icc (1 : ℝ) T ⊆ Icc 0 T := Icc_subset_Icc (by norm_num) le_rfl
  have hk : ∀ t ∈ Ioo (1 : ℝ) T, sin (ψ₀ * flatStep t) / ψ₀ = sin ψ₀ / ψ₀ := by
    intro t ht; rw [flatStep_of_one_le t ht.1.le, mul_one]
  have hk0 : 0 ≤ sin ψ₀ / ψ₀ :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.le (by linarith [Real.pi_gt_three])) hψ.le
  have hg₅ : MonotoneOn (fun s ↦
      (g s).Φ - ((g 1).Φ + 0.9985 * (sin ψ₀ / ψ₀) * (s - 1))) (Icc 1 T) :=
    monotoneOn_of_hasDerivAt_nonneg ((hΦc.mono hsubC).sub (by fun_prop))
      (fun s hs ↦ (hΦd s ⟨by linarith [hs.1], hs.2⟩).sub
        ((((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul
          (0.9985 * (sin ψ₀ / ψ₀))).const_add ((g 1).Φ)))
      (fun s hs ↦ by
        rw [hk s hs]
        have : 0.9985 * (sin ψ₀ / ψ₀) ≤ (1 + d.ε₁ s) * (sin ψ₀ / ψ₀) :=
          mul_le_mul_of_nonneg_right (by linarith [(hε₁ s).1]) hk0
        simp only [mul_one]; linarith)
  have hΦcoast : ∀ t ∈ Icc (1 : ℝ) T, (g 1).Φ + 0.9985 * (sin ψ₀ / ψ₀) * (t - 1) ≤ (g t).Φ := by
    intro t ht
    have h := hg₅ (left_mem_Icc.mpr hT1) ht ht.1
    simp only [sub_self, mul_zero, add_zero] at h; linarith
  have hg₆ : MonotoneOn
      (fun s ↦ (g s).C - ((g 1).C + 0.9985 * (sin ψ₀ / ψ₀) * (s - 1) ^ 2 / 2 - 0.0052 * (s - 1)))
        (Icc 1 T) :=
    monotoneOn_of_hasDerivAt_nonneg ((hCc.mono hsubC).sub (by fun_prop))
      (fun s hs ↦ (hCd s ⟨by linarith [hs.1], hs.2⟩).sub
        ((((((hasDerivAt_id s).sub_const (1 : ℝ)).pow 2).const_mul
          (0.9985 * (sin ψ₀ / ψ₀))).div_const 2
          |>.const_add ((g 1).C)).sub (((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul
            (0.0052 : ℝ))))
      (fun s hs ↦ by
        have h1 := hΦcoast s ⟨hs.1.le, hs.2.le⟩
        have h2 := (abs_le.mp (hC' s ⟨by linarith [hs.1], hs.2⟩)).1
        have h3 := hΦnn 1 ⟨by norm_num, hT1⟩
        norm_num [id]
        nlinarith [hk0])
  have hCcoast : ∀ t ∈ Icc (1 : ℝ) T,
      (g 1).C + 0.9985 * (sin ψ₀ / ψ₀) * (t - 1) ^ 2 / 2 - 0.0052 * (t - 1) ≤ (g t).C := by
    intro t ht
    have h := hg₆ (left_mem_Icc.mpr hT1) ht ht.1
    norm_num at h; linarith
  exact ⟨hΦm, hΦ0, hC0, henv, hC1, fun t ht ↦ ⟨hΦcoast t ht, hCcoast t ht⟩⟩

/-- Positivity before the crossing. For `Θ₀ > 0`, `w ≥ 0`, `T ∈ (0, 4]` and over-tilt below `1` on
`[0, T)`, a dressed solution from (5.2) has `Θ > 0` and `V ≥ 0` on `[0, T]` and `V(T) > 0`. The
torque is positive while the over-tilt is below `1`, so `Θ V` grows. -/
private theorem flat_preCrossingRun_exists_dressed_pos_aux {ψ₀ c₀ Θ₀ w T : ℝ}
    {d : Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hΘ : 0 < Θ₀) (hw : 0 ≤ w) (hT : T ∈ Ioc (0 : ℝ) 4)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 4))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) 4, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t)
    (hβ : ∀ s ∈ Ico 0 T, overTilt ψ₀ (flatControl s) (g s).C < 1) :
    (∀ t ∈ Icc 0 T, 0 < (g t).Θ ∧ 0 ≤ (g t).V) ∧ 0 < (g T).V := by
  obtain ⟨hT0, hT4⟩ := hT
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 4 := Icc_subset_Icc le_rfl hT4
  have hsub' : Ioo (0 : ℝ) T ⊆ Ioo 0 4 := Ioo_subset_Ioo le_rfl hT4
  have hΘc : ContinuousOn (fun s ↦ (g s).Θ) (Icc 0 T) :=
    ((continuous_apply 2).comp_continuousOn hgc).mono hsub
  have hVc : ContinuousOn (fun s ↦ (g s).V) (Icc 0 T) :=
    ((continuous_apply 3).comp_continuousOn hgc).mono hsub
  have hΘd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ (g s).Θ)
      ((1 + d.ε₂ t) * ((g t).V / feedDen ψ₀ (g t).C)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t (hsub' ht))) 2).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.1
  have hVd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ (g s).V)
      ((1 + d.ε₃ t) * (torque ψ₀ (flatStep t) (g t).C * (g t).Θ)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t (hsub' ht))) 3).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.2
  have hΘ0 : (g 0).Θ = Θ₀ := by rw [hg0]; simp [rsInit, St.Θ]
  have hV0 : (g 0).V = ψ₀ * (w * Θ₀) := by rw [hg0]; simp [rsInit, St.V]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT0.le
  have hε₂ : ∀ s, -0.0015 ≤ d.ε₂ s ∧ d.ε₂ s ≤ 0.0015 := fun s ↦ abs_le.mp (heps s).2.1
  have hε₃ : ∀ s, -0.0015 ≤ d.ε₃ s ∧ d.ε₃ s ≤ 0.0015 := fun s ↦ abs_le.mp (heps s).2.2
  have hq : ∀ s ∈ Ioo (0 : ℝ) T, 0 < torque ψ₀ (flatStep s) (g s).C := by
    intro s hs
    obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux s
    have ha : 0 ≤ ψ₀ * flatControl s := mul_nonneg hψ.le h0
    have hle : ψ₀ * flatStep s ≤ ψ₀ := mul_le_of_le_one_right hψ.le h1
    have hb : ψ₀ * flatControl s < π / 2 := by
      change ψ₀ * flatStep s < π / 2; linarith [Real.pi_gt_three]
    exact torque_pos hψ ha hb (hβ s ⟨hs.1.le, hs.2⟩)
  have hmpos : ∀ s, 0 < feedDen ψ₀ (g s).C := fun s ↦
    add_pos_of_pos_of_nonneg (pow_pos hψ 2) (sq_nonneg _)
  have hPm : MonotoneOn (fun s ↦ (g s).Θ * (g s).V) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.mul hVc) (fun s hs ↦ (hΘd s hs).mul (hVd s hs)) ?_
    intro s hs
    have h1 : 0 ≤ (1 + d.ε₂ s) * ((g s).V / feedDen ψ₀ (g s).C) * (g s).V := by
      rw [mul_assoc, div_mul_eq_mul_div]
      exact mul_nonneg (by linarith [(hε₂ s).1]) (div_nonneg (mul_self_nonneg _) (hmpos s).le)
    have h2 : 0 ≤ (g s).Θ * ((1 + d.ε₃ s) * (torque ψ₀ (flatStep s) (g s).C * (g s).Θ)) := by
      have := mul_nonneg (by linarith [(hε₃ s).1] : (0 : ℝ) ≤ 1 + d.ε₃ s) (hq s hs).le
      nlinarith [mul_self_nonneg ((g s).Θ)]
    linarith
  have hPnn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ (g s).Θ * (g s).V := by
    intro s hs
    have := hPm h0I hs hs.1
    simp only [hΘ0, hV0] at this
    have h0 : 0 ≤ Θ₀ * (ψ₀ * (w * Θ₀)) := by positivity
    linarith
  have hQm : MonotoneOn (fun s ↦ (g s).Θ ^ 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.pow 2) (fun s hs ↦ (hΘd s hs).pow 2) ?_
    intro s hs
    change 0 ≤ ((2 : ℕ) : ℝ) * (g s).Θ ^ (2 - 1) * ((1 + d.ε₂ s) * ((g s).V / feedDen ψ₀ (g s).C))
    rw [show ((2 : ℕ) : ℝ) * (g s).Θ ^ (2 - 1) * ((1 + d.ε₂ s) * ((g s).V / feedDen ψ₀ (g s).C))
      = 2 * (1 + d.ε₂ s) * ((g s).Θ * (g s).V) / feedDen ψ₀ (g s).C by norm_num; ring]
    exact div_nonneg (mul_nonneg (by linarith [(hε₂ s).1]) (hPnn s ⟨hs.1.le, hs.2.le⟩)) (hmpos s).le
  have hΘpos : ∀ s ∈ Icc (0 : ℝ) T, 0 < (g s).Θ := by
    intro s hs
    by_contra hneg
    push Not at hneg
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1 (hΘc.mono (Icc_subset_Icc le_rfl hs.2))
      ⟨hneg, by rw [hΘ0]; exact hΘ.le⟩
    have hcI : c ∈ Icc (0 : ℝ) T := ⟨hc.1, hc.2.trans hs.2⟩
    have := hQm h0I hcI hc.1
    have hc0' : (g c).Θ = 0 := by simpa using hc0
    simp only [hΘ0] at this
    rw [hc0'] at this
    nlinarith
  have hVnn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ (g s).V := by
    intro s hs
    by_contra hneg
    push Not at hneg
    nlinarith [hPnn s hs, mul_pos (hΘpos s hs) (neg_pos.mpr hneg)]
  have hVsm : StrictMonoOn (fun s ↦ (g s).V) (Icc 0 T) :=
    strictMonoOn_of_hasDerivAt_pos hVc hVd (fun s hs ↦ mul_pos (by linarith [(hε₃ s).1])
      (mul_pos (hq s hs) (hΘpos s ⟨hs.1.le, hs.2.le⟩)))
  have hVT : 0 < (g T).V := by
    have := hVsm h0I (right_mem_Icc.mpr hT0.le) hT0
    simp only [hV0] at this
    have h0 : 0 ≤ ψ₀ * (w * Θ₀) := by positivity
    linarith
  exact ⟨fun t ht ↦ ⟨hΘpos t ht, hVnn t ht⟩, hVT⟩

/-- A lower energy inequality for the coast `[1, T]`, `1 < T ≤ 4`, where `|C| ≤ 1`. With
`k = sin ψ₀ / ψ₀`, `Φ(T) ^ 2` is at least
`Φ(1) ^ 2 + 2 k (C(T) - C(1)) - 2 k (T - 1) (0.0015 Φ(T) + 0.00232)`. It integrates
`(Φ ^ 2)' ≈ 2 k C'` with the dressing errors. -/
private theorem flat_preCrossingRun_exists_dressed_energy_aux {ψ₀ T : ℝ} {d : Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hT : T ∈ Ioc (1 : ℝ) 4)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hgc : ContinuousOn g (Icc 0 4))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) 4, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t)
    (hΦm : MonotoneOn (fun s ↦ (g s).Φ) (Icc 0 4)) (hΦnn : ∀ t ∈ Icc (0 : ℝ) 4, 0 ≤ (g t).Φ)
    (hC1 : ∀ t ∈ Icc 1 T, |(g t).C| ≤ 1) :
    (g 1).Φ ^ 2 + 2 * (sin ψ₀ / ψ₀) * ((g T).C - (g 1).C)
      - 2 * (sin ψ₀ / ψ₀) * (T - 1) * (0.0015 * (g T).Φ + 0.00232) ≤ (g T).Φ ^ 2 := by
  obtain ⟨hT1, hT4⟩ := hT
  have hsub : Icc (1 : ℝ) T ⊆ Icc 0 4 := Icc_subset_Icc (by norm_num) hT4
  have hsub' : Ioo (1 : ℝ) T ⊆ Ioo 0 4 := Ioo_subset_Ioo (by norm_num) hT4
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 1 T) :=
    ((continuous_apply 0).comp_continuousOn hgc).mono hsub
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 1 T) :=
    ((continuous_apply 1).comp_continuousOn hgc).mono hsub
  have hCd : ∀ t ∈ Ioo (1 : ℝ) T, HasDerivAt (fun s ↦ (g s).C)
      ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t (hsub' ht))) 0).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo (1 : ℝ) T, HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (sin ψ₀ / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t (hsub' ht))) 1).congr_deriv (by
      rw [(flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1,
          flatStep_of_one_le t ht.1.le, mul_one])
  set k := sin ψ₀ / ψ₀
  have hk0 : 0 ≤ k :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.le (by linarith [Real.pi_gt_three])) hψ.le
  set A := 0.0015 * (g T).Φ + 0.00232 with hA
  have hJm : MonotoneOn (fun s ↦ (g s).Φ ^ 2 - 2 * k * (g s).C + 2 * k * A * (s - 1))
      (Icc 1 T) := by
    refine monotoneOn_of_hasDerivAt_nonneg
        (((hΦc.pow 2).sub (continuousOn_const.mul hCc)).add (by fun_prop))
      (fun s hs ↦ (((hΦd s hs).pow 2).sub ((hCd s hs).const_mul (2 * k))).add
        (((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (2 * k * A))) ?_
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hΦs0 := hΦnn s hsI
    have hΦsT : (g s).Φ ≤ (g T).Φ := hΦm hsI ⟨by linarith, hT4⟩ hs.2.le
    have hε := abs_le.mp (heps s).1
    have hηs := abs_le.mp (hη s)
    have hΛC : |d.Λ s * (g s).C| ≤ 0.00032 * 1 := by
      rw [abs_mul]; exact mul_le_mul (hΛ s) (hC1 s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _) (by norm_num)
    have hΛC' := abs_le.mp hΛC
    have hεΦ : -(0.0015 * (g T).Φ) ≤ d.ε₁ s * (g s).Φ := by nlinarith
    change 0 ≤ ((2 : ℕ) : ℝ) * (g s).Φ ^ (2 - 1) * ((1 + d.ε₁ s) * k)
      - 2 * k * ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)) + 2 * k * A * 1
    norm_num
    rw [hA]
    have key : 0 ≤ d.ε₁ s * (g s).Φ - (d.Λ s * (g s).C + d.ηadd s) +
        (0.0015 * (g T).Φ + 0.00232) := by
      linarith
    have := mul_nonneg hk0 key
    nlinarith
  have h := hJm (left_mem_Icc.mpr hT1.le) (right_mem_Icc.mpr hT1.le) hT1.le
  simp only [sub_self, mul_zero, add_zero] at h
  linarith

/-- At the end of the ramp the rate is at most `1.0015 / 2`, since `Φ(1)` is at most `1.0015` times
the integral of the smooth step. -/
private theorem flat_preCrossingRun_exists_dressed_phi1_aux {ψ₀ c₀ Θ₀ w T : ℝ}
    {d : Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) (hT1 : 1 ≤ T)
    (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t) :
    (g 1).Φ ≤ 1.0015 / 2 := by
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 0 1) :=
    ((continuous_apply 1).comp_continuousOn hgc).mono (Icc_subset_Icc le_rfl hT1)
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (sin (ψ₀ * flatStep t) / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ⟨ht.1, lt_of_lt_of_le ht.2 hT1⟩)) 1).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1
  have hΦ0 : (g 0).Φ = 0 := by rw [hg0]; simp [rsInit, St.Φ]
  have hHc : Continuous flatStep := flatStep_contDiff.continuous
  have hpt : ∀ s, (1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀) ≤ 1.0015 * flatStep s := by
    intro s
    have hε := abs_le.mp (heps s).1
    obtain ⟨hs1, _, _⟩ := flat_preCrossingRun_exists_sinH_aux hψ s
    have hnn := flat_preCrossingRun_exists_sinH_nonneg_aux hψ (by linarith) s
    exact mul_le_mul (by linarith) ((le_abs_self _).trans hs1) hnn (by norm_num)
  -- `1.0015 ∫₀ˢ H - Φ(s)` has nonnegative derivative, so it is monotone on `[0, 1]`.
  have hI : ∀ s, HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, flatStep x) (flatStep s) s :=
    fun s ↦ (hHc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hm : MonotoneOn (fun s ↦ 1.0015 * (∫ x in (0 : ℝ)..s, flatStep x) - (g s).Φ) (Icc 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg
      (f' := fun s ↦ 1.0015 * flatStep s - (1 + d.ε₁ s) * (sin (ψ₀ * flatStep s) / ψ₀))
      ((continuous_const.mul (continuous_iff_continuousAt.2 fun s ↦ (hI s).continuousAt)
        ).continuousOn.sub hΦc)
      (fun s hs ↦ ((hI s).const_mul 1.0015).sub (hΦd s hs)) (fun s _ ↦ sub_nonneg.mpr (hpt s))
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [intervalIntegral.integral_same, mul_zero, hΦ0, sub_zero, flatStep_integral] at h
  linarith

/-- The upper energy inequality for the coast, the counterpart of
`flat_preCrossingRun_exists_dressed_energy_aux`: `Φ(T) ^ 2` is at most
`Φ(1) ^ 2 + 2 k (C(T) - C(1)) + 2 k (T - 1) (0.0015 Φ(T) + 0.00232)`. -/
private theorem flat_preCrossingRun_exists_dressed_energy_up_aux {ψ₀ T : ℝ}
    {d : Dressing} {g : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hT : T ∈ Ioc (1 : ℝ) 4)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt g (dressedRsField ψ₀ d t (flatControl t) (g t)) t)
    (hΦm : MonotoneOn (fun s ↦ (g s).Φ) (Icc 0 T)) (hΦnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).Φ)
    (hC1 : ∀ t ∈ Icc 1 T, |(g t).C| ≤ 1) :
    (g T).Φ ^ 2 ≤ (g 1).Φ ^ 2 + 2 * (sin ψ₀ / ψ₀) * ((g T).C - (g 1).C)
      + 2 * (sin ψ₀ / ψ₀) * (T - 1) * (0.0015 * (g T).Φ + 0.00232) := by
  obtain ⟨hT1, _⟩ := hT
  have hsub : Icc (1 : ℝ) T ⊆ Icc 0 T := Icc_subset_Icc (by norm_num) le_rfl
  have hsub' : Ioo (1 : ℝ) T ⊆ Ioo 0 T := Ioo_subset_Ioo (by norm_num) le_rfl
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 1 T) :=
    ((continuous_apply 0).comp_continuousOn hgc).mono hsub
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 1 T) :=
    ((continuous_apply 1).comp_continuousOn hgc).mono hsub
  have hCd : ∀ t ∈ Ioo (1 : ℝ) T, HasDerivAt (fun s ↦ (g s).C)
      ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t (hsub' ht))) 0).congr_deriv
      (flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo (1 : ℝ) T, HasDerivAt (fun s ↦ (g s).Φ)
      ((1 + d.ε₁ t) * (sin ψ₀ / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t (hsub' ht))) 1).congr_deriv (by
      rw [(flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1,
          flatStep_of_one_le t ht.1.le, mul_one])
  set k := sin ψ₀ / ψ₀
  have hk0 : 0 ≤ k :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.le (by linarith [Real.pi_gt_three])) hψ.le
  set A := 0.0015 * (g T).Φ + 0.00232 with hA
  have hJm : MonotoneOn (fun s ↦ -((g s).Φ ^ 2 - 2 * k * (g s).C - 2 * k * A * (s - 1)))
      (Icc 1 T) := by
    refine monotoneOn_of_hasDerivAt_nonneg
        (((hΦc.pow 2).sub (continuousOn_const.mul hCc)).sub (by fun_prop)).neg
      (fun s hs ↦ ((((hΦd s hs).pow 2).sub ((hCd s hs).const_mul (2 * k))).sub
        (((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (2 * k * A))).neg) ?_
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hΦs0 := hΦnn s hsI
    have hΦsT : (g s).Φ ≤ (g T).Φ := hΦm hsI ⟨by linarith, le_rfl⟩ hs.2.le
    have hε := abs_le.mp (heps s).1
    have hηs := abs_le.mp (hη s)
    have hΛC : |d.Λ s * (g s).C| ≤ 0.00032 * 1 := by
      rw [abs_mul]; exact mul_le_mul (hΛ s) (hC1 s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _) (by norm_num)
    have hΛC' := abs_le.mp hΛC
    have hεΦ : d.ε₁ s * (g s).Φ ≤ 0.0015 * (g T).Φ := by nlinarith
    change 0 ≤ -(((2 : ℕ) : ℝ) * (g s).Φ ^ (2 - 1) * ((1 + d.ε₁ s) * k)
      - 2 * k * ((g s).Φ + (d.Λ s * (g s).C + d.ηadd s)) - 2 * k * A * 1)
    norm_num
    have hprod := mul_nonneg hk0 (show 0 ≤ A - (d.ε₁ s * (g s).Φ - (d.Λ s * (g s).C + d.ηadd s)) by
      rw [hA]; linarith)
    nlinarith [hprod]
  have h := hJm (left_mem_Icc.mpr hT1.le) (right_mem_Icc.mpr hT1.le) hT1.le
  simp only [sub_self, mul_zero, sub_zero, neg_le_neg_iff] at h
  linarith

set_option maxHeartbeats 400000 in
-- 213911 heartbeats: 9 `nlinarith`, 18 `norm_num`, 17 `linarith`; 114-line proof, 7-line statement
/-- Bounds on every dressed pre-crossing run from a box point under the smooth step, for a
dressing with the Big bounds. The crossing time is at most `4`, and on `[0, sv]` the turn satisfies
`|C| ≤ 1` and the rate satisfies `0 ≤ Φ ≤ Φ(sv)`, with `Φ(sv) ≤ 1.55`. -/
theorem flat_preCrossingRun_exists_dressed_bounds_aux (ψ₀ c₀ Θ₀ w : ℝ) (hbox : InBox ψ₀ c₀ w)
    (d : Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    R.sv ≤ 4 ∧ (∀ s ∈ Icc 0 R.sv, |(R.x s).C| ≤ 1 ∧ 0 ≤ (R.x s).Φ ∧ (R.x s).Φ ≤ (R.x R.sv).Φ) ∧
      (R.x R.sv).Φ ≤ 1.55 := by
  have hψ := hbox.ψ₀_pos
  have hψ' := hbox.ψ₀_le
  obtain ⟨hc₀0, hc₀1⟩ := hbox.c₀_mem
  have hψc : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100 :=
    ⟨mul_nonneg hψ.le hc₀0, (mul_le_mul hψ' hc₀1 hc₀0 (by norm_num)).trans (by norm_num)⟩
  obtain ⟨hgc, hgd⟩ := R.solves
  obtain ⟨_, hτ1, hτ2, hk1, hk2⟩ := flat_preCrossingRun_exists_num_aux hψ hψ'
  have hsvpos := R.sv_pos
  have hcross := R.crossing
  unfold overTilt at hcross
  obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux R.sv
  have hpi := Real.pi_gt_three
  have hle : ψ₀ * flatStep R.sv ≤ ψ₀ := mul_le_of_le_one_right hψ.le hH1
  have hge : 0 ≤ ψ₀ * flatStep R.sv := mul_nonneg hψ.le hH0
  have harg : ψ₀ * flatControl R.sv ∈ Ioo (-(π / 2)) (π / 2) := by
    change ψ₀ * flatStep R.sv ∈ _; constructor <;> linarith
  have hψI : ψ₀ ∈ Ioo (-(π / 2)) (π / 2) := by constructor <;> linarith
  have htanH : tan (ψ₀ * flatControl R.sv) ≤ tan ψ₀ := Real.strictMonoOn_tan.monotoneOn harg hψI hle
  have htanH0 : 0 ≤ tan (ψ₀ * flatControl R.sv) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hge (by change ψ₀ * flatStep R.sv ≤ π / 2; linarith)
  have hCsv_lb : 0.9999 ≤ (R.x R.sv).C := by
    have h1 : tan (ψ₀ * flatControl R.sv) / ψ₀ ≤ 1.0001 :=
      (div_le_div_of_nonneg_right htanH hψ.le).trans hτ2
    have h2 : 0 ≤ tan (ψ₀ * flatControl R.sv) / ψ₀ := div_nonneg htanH0 hψ.le
    have e : (R.x R.sv).C * (tan (ψ₀ * flatControl R.sv) / ψ₀) = 1 := by rw [← hcross]; ring
    by_contra hlt; push Not at hlt
    rcases le_or_gt ((R.x R.sv).C) 0 with hC | _
    · have : (R.x R.sv).C * (tan (ψ₀ * flatControl R.sv) / ψ₀) ≤
          0 := mul_nonpos_of_nonpos_of_nonneg hC h2
      linarith
    · have : (R.x R.sv).C * (tan (ψ₀ * flatControl R.sv) / ψ₀) ≤ 0.9999 * 1.0001 :=
        mul_le_mul hlt.le h1 h2 (by norm_num)
      norm_num at this; linarith
  have hsv1 : 1 < R.sv := by
    by_contra hle1; push Not at hle1
    obtain ⟨-, -, -, henv⟩ :=
      flat_preCrossingRun_exists_dressed_core_aux (T := R.sv) hψ hψ' hψc heps hΛ hη
      hsvpos (by linarith) R.init hgc hgd
    obtain ⟨-, -, -, hCup⟩ := henv R.sv (right_mem_Icc.mpr hsvpos.le)
    have hsq : R.sv ^ 2 ≤ 1 := by nlinarith
    norm_num at hCup
    nlinarith [hψc.2, hCsv_lb]
  have hsv4 : R.sv ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hgc4 : ContinuousOn R.x (Icc 0 4) := hgc.mono (Icc_subset_Icc le_rfl hgt.le)
    have hgd4 : ∀ t ∈ Ioo (0 : ℝ) 4,
        HasDerivAt R.x (dressedRsField ψ₀ d t (flatControl t) (R.x t)) t :=
      fun t ht ↦ hgd t ⟨ht.1, ht.2.trans hgt⟩
    obtain ⟨-, -, -, henv, -, hcoast⟩ :=
      flat_preCrossingRun_exists_dressed_env_aux (T := 4) hψ hψ' hψc
      heps hΛ hη (by norm_num) le_rfl R.init hgc4 hgd4
    obtain ⟨-, h4⟩ := hcoast 4 ⟨by norm_num, le_rfl⟩
    obtain ⟨-, -, h1lo, -⟩ := henv 1 ⟨by norm_num, by norm_num⟩
    have hβ4 := R.before 4 ⟨by norm_num, hgt⟩
    unfold overTilt at hβ4
    rw [show flatControl 4 = 1 from flatStep_of_one_le 4 (by norm_num), mul_one] at hβ4
    have hC4 : (R.x 4).C < 1 := by
      have : (R.x 4).C * (tan ψ₀ / ψ₀) < 1 := by rw [← mul_div_assoc]; exact hβ4
      by_contra hge1; push Not at hge1
      have := mul_le_mul hge1 hτ1 zero_le_one (by linarith)
      linarith
    norm_num at h4 h1lo
    nlinarith [hψc.1, hk1, hC4]
  obtain ⟨hΦm, hΦ0, hC0, henv, hC1, hcoast⟩ :=
    flat_preCrossingRun_exists_dressed_env_aux (T := R.sv) hψ hψ'
    hψc heps hΛ hη hsv1.le hsv4 R.init hgc hgd
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) R.sv := left_mem_Icc.mpr hsvpos.le
  have hsvI : R.sv ∈ Icc (0 : ℝ) R.sv := right_mem_Icc.mpr hsvpos.le
  have hHsv : flatControl R.sv = 1 := flatStep_of_one_le R.sv hsv1.le
  have hCsv_ub : (R.x R.sv).C ≤ 1 := by
    rw [hHsv, mul_one] at hcross
    have e : (R.x R.sv).C * (tan ψ₀ / ψ₀) = 1 := by rw [← hcross]; ring
    by_contra hgt; push Not at hgt
    have h2 : (R.x R.sv).C * 1 ≤ (R.x R.sv).C * (tan ψ₀ / ψ₀) :=
      mul_le_mul_of_nonneg_left hτ1 (by linarith)
    linarith
  have hCabs : ∀ s ∈ Icc 0 R.sv, |(R.x s).C| ≤ 1 := by
    intro s hs
    obtain ⟨-, -, hlo, hup⟩ := henv s hs
    have hlo' : -0.04 ≤ (R.x s).C := by norm_num at hlo ⊢; nlinarith [hψc.1, hs.2, hsv4]
    have hup' : (R.x s).C ≤ 1 := by
      rcases lt_or_ge s 1 with hs1 | hs1
      · have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1]
        norm_num at hup; nlinarith [hψc.2, hs.1]
      · rcases eq_or_lt_of_le hs.2 with h | h
        · rw [h]; exact hCsv_ub
        · have hβ := R.before s ⟨hs.1, h⟩
          unfold overTilt at hβ
          rw [show flatControl s = 1 from flatStep_of_one_le s hs1, mul_one] at hβ
          by_contra hgt; push Not at hgt
          have : (R.x s).C * (tan ψ₀ / ψ₀) < 1 := by rw [← mul_div_assoc]; exact hβ
          have := mul_le_mul hgt.le hτ1 zero_le_one (by linarith)
          linarith
    rw [abs_le]; exact ⟨by linarith, hup'⟩
  refine ⟨hsv4, fun s hs ↦ ⟨hCabs s hs, (henv s hs).1, hΦm hs hsvI hs.2⟩, ?_⟩
  have hΦ1 := flat_preCrossingRun_exists_dressed_phi1_aux hψ hψ' heps hsv1.le R.init hgc hgd
  have hΦnn : ∀ t ∈ Icc (0 : ℝ) R.sv, 0 ≤ (R.x t).Φ := fun t ht ↦ (henv t ht).1
  have hE := flat_preCrossingRun_exists_dressed_energy_up_aux (T := R.sv) hψ hψ'
      ⟨hsv1, hsv4⟩ heps hΛ hη
    hgc hgd hΦm hΦnn (fun t ht ↦ hCabs t ⟨by linarith [ht.1], ht.2⟩)
  obtain ⟨-, hΦsv4, -, -⟩ := henv R.sv hsvI
  obtain ⟨-, -, h1lo, -⟩ := henv 1 ⟨by norm_num, hsv1.le⟩
  have hΦsv0 := hΦnn R.sv hsvI
  have hΦ1nn := hΦnn 1 ⟨by norm_num, hsv1.le⟩
  have t1 : (R.x 1).Φ ^ 2 ≤ (1.0015 / 2) ^ 2 := pow_le_pow_left₀ hΦ1nn hΦ1 2
  have t3 : 2 * (sin ψ₀ / ψ₀) * (R.sv - 1) * (0.0015 * (R.x R.sv).Φ + 0.00232)
      ≤ 2 * 1 * 3 * (0.0015 * (1.0015 * 4) + 0.00232) := by
    apply mul_le_mul
    · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    · nlinarith
    · nlinarith
    · norm_num
  nlinarith

/-- Every `C^1` dressing with `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|ηadd| ≤ 0.002` has a
pre-crossing run from each box point with `Θ₀ > 0`. The run has crossing time `sv > 1`, crosses at
`C = ψ₀ / tan ψ₀`, and has `Θ > 0`, `V > 0`, `Φ ≥ 1` and positive dressed coast rate at the
crossing.

The crossing time is the first time after `1` at which `C` reaches `ψ₀ / tan ψ₀`. The envelopes put
it in `(1, 4]` and the energy inequality gives `Φ ≥ 1` there. -/
theorem flat_preCrossingRun_exists_dressed (ψ₀ c₀ Θ₀ w : ℝ) (hbox : InBox ψ₀ c₀ w) (hΘ : 0 < Θ₀)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) :
    ∃ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      1 < R.sv ∧ (R.x R.sv).C = ψ₀ / tan ψ₀ ∧ 0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V ∧
      1 ≤ (R.x R.sv).Φ ∧ 0 < dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by
  have hψ := hbox.ψ₀_pos
  have hψ' := hbox.ψ₀_le
  obtain ⟨hc₀0, hc₀1⟩ := hbox.c₀_mem
  obtain ⟨hw0, _⟩ := hbox.w_mem
  have hψc : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100 :=
    ⟨mul_nonneg hψ.le hc₀0, (mul_le_mul hψ' hc₀1 hc₀0 (by norm_num)).trans (by norm_num)⟩
  obtain ⟨g, hg0, hgc, hgd⟩ := flat_preCrossingRun_exists_ode_aux (L := 4) hψ hd heps hΛ hη
    (by norm_num) (rsInit ψ₀ c₀ Θ₀ (w * Θ₀))
  obtain ⟨hΦm, _, _, henv, hC1, hcoast⟩ :=
    flat_preCrossingRun_exists_dressed_env_aux (T := 4) hψ hψ' hψc heps hΛ hη (by norm_num)
      le_rfl hg0 hgc hgd
  obtain ⟨htan, hτ1, hτ2, hk1, hk2⟩ := flat_preCrossingRun_exists_num_aux hψ hψ'
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Cv, hCv_def⟩ : ∃ Cv : ℝ, Cv = ψ₀ / tan ψ₀ := ⟨_, rfl⟩
  have hCvτ : Cv * (tan ψ₀ / ψ₀) = 1 := by rw [hCv_def]; field_simp
  have hCvpos : 0 < Cv := by rw [hCv_def]; positivity
  have hCv1 : Cv ≤ 1 := by nlinarith
  have hCv0 : 0.9999 ≤ Cv := by nlinarith
  have hC1' : (g 1).C ≤ 0.33 := by norm_num at hC1 ⊢; linarith [hψc.2]
  have hC1lt : (g 1).C < Cv := by linarith
  have hC4 : Cv ≤ (g 4).C := by
    have hcoast4 := (hcoast 4 ⟨by norm_num, le_rfl⟩).2
    have hC1lo := (henv 1 h1I).2.2.1
    norm_num at hcoast4
    linarith only [hcoast4, hC1lo, hψc.1, hk1, hCv1]
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 0 4) := (continuous_apply 0).comp_continuousOn hgc
  have hCc14 : ContinuousOn (fun s ↦ (g s).C) (Icc 1 4) :=
    hCc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  set S : Set ℝ := {s | s ∈ Icc (1 : ℝ) 4 ∧ Cv ≤ (g s).C} with hS
  have hSclosed : IsClosed S := by
    have := hCc14.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := Cv))
    convert this using 1
    ext s; simp only [hS, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
  have h4S : (4 : ℝ) ∈ S := ⟨⟨by norm_num, le_rfl⟩, hC4⟩
  have hSbdd : BddBelow S := ⟨1, fun s hs ↦ hs.1.1⟩
  obtain ⟨⟨hsv1', hsv4⟩, hsvC⟩ := hSclosed.csInf_mem ⟨4, h4S⟩ hSbdd
  set sv := sInf S
  have hlt_of_lt : ∀ s ∈ Icc (1 : ℝ) 4, s < sv → (g s).C < Cv := by
    intro s hs hssv
    by_contra hge
    push Not at hge
    have : sv ≤ s := csInf_le hSbdd ⟨hs, hge⟩
    linarith
  have hsv1 : 1 < sv := by grind
  have hsvC' : (g sv).C = Cv := by
    obtain ⟨c, hc, hcC⟩ := intermediate_value_Icc hsv1.le (hCc14.mono (Icc_subset_Icc le_rfl hsv4))
      ⟨hC1lt.le, hsvC⟩
    have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans hsv4⟩, le_of_eq hcC.symm⟩
    have hle : sv ≤ c := csInf_le hSbdd hcS
    have hceq : c = sv := le_antisymm hc.2 hle
    rw [← hceq]; exact hcC
  have hHsv : flatControl sv = 1 := flatStep_of_one_le sv hsv1.le
  have hbefore : ∀ s ∈ Ico 0 sv, overTilt ψ₀ (flatControl s) (g s).C < 1 := by
    intro s hs
    unfold overTilt
    rcases le_or_gt s 1 with hs1 | hs1
    · have hsI : s ∈ Icc (0 : ℝ) 4 := ⟨hs.1, by linarith⟩
      obtain ⟨-, -, -, hCs⟩ := henv s hsI
      have hCs1 : (g s).C ≤ 0.521 := by norm_num at hCs ⊢; nlinarith [hψc.2, hs.1]
      obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s
      have hle : ψ₀ * flatStep s ≤ ψ₀ := mul_le_of_le_one_right hψ.le hH1
      have hge : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le hH0
      have hpi := Real.pi_gt_three
      have harg : ψ₀ * flatControl s ∈ Ioo (-(π / 2)) (π / 2) := by
        change ψ₀ * flatStep s ∈ _
        constructor <;> linarith
      have hψI : ψ₀ ∈ Ioo (-(π / 2)) (π / 2) := by constructor <;> linarith
      have htanH : tan (ψ₀ * flatControl s) ≤ tan ψ₀ :=
        Real.strictMonoOn_tan.monotoneOn harg hψI hle
      have htanH0 : 0 ≤ tan (ψ₀ * flatControl s) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hge (by change ψ₀ * flatStep s ≤ π / 2; linarith)
      rw [show (g s).C * tan (ψ₀ * flatControl s) / ψ₀ =
          (g s).C * (tan (ψ₀ * flatControl s) / ψ₀) by ring]
      have h1 : tan (ψ₀ * flatControl s) / ψ₀ ≤ tan ψ₀ / ψ₀ :=
        div_le_div_of_nonneg_right htanH hψ.le
      have h2 : 0 ≤ tan (ψ₀ * flatControl s) / ψ₀ := div_nonneg htanH0 hψ.le
      rcases le_or_gt ((g s).C) 0 with hC | _
      · have : (g s).C * (tan (ψ₀ * flatControl s) / ψ₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC h2
        linarith
      · have h3 : (0.521 : ℝ) * (tan ψ₀ / ψ₀) ≤ 0.521 * 1.0001 := by nlinarith
        calc (g s).C * (tan (ψ₀ * flatControl s) / ψ₀) ≤ 0.521 * (tan ψ₀ / ψ₀) :=
              mul_le_mul hCs1 h1 h2 (by norm_num)
          _ < 1 := by linarith
    · rw [show flatControl s = 1 from flatStep_of_one_le s hs1.le, mul_one]
      have hlt : (g s).C < Cv := hlt_of_lt s ⟨hs1.le, by linarith [hs.2]⟩ hs.2
      calc (g s).C * tan ψ₀ / ψ₀ = (g s).C * (tan ψ₀ / ψ₀) := by ring
        _ < Cv * (tan ψ₀ / ψ₀) := mul_lt_mul_of_pos_right hlt (div_pos htan hψ)
        _ = 1 := hCvτ
  have hcross : overTilt ψ₀ (flatControl sv) (g sv).C = 1 := by
    unfold overTilt; rw [hHsv, mul_one, hsvC', ← hCvτ]; ring
  obtain ⟨hpos, hVsv⟩ := flat_preCrossingRun_exists_dressed_pos_aux (T := sv) hψ hψ' hΘ hw0
    ⟨by linarith, hsv4⟩ heps hg0 hgc hgd hbefore
  have hΦnn : ∀ t ∈ Icc (0 : ℝ) 4, 0 ≤ (g t).Φ := fun t ht ↦ (henv t ht).1
  have hCabs : ∀ t ∈ Icc 1 sv, |(g t).C| ≤ 1 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 4 := ⟨by linarith [ht.1], ht.2.trans hsv4⟩
    obtain ⟨-, -, hlo, -⟩ := henv t htI
    have hup : (g t).C ≤ Cv := by grind
    rw [abs_le]; constructor <;> nlinarith [hψc.1, htI.2]
  have hE := flat_preCrossingRun_exists_dressed_energy_aux (T := sv) hψ hψ' ⟨hsv1, hsv4⟩ heps hΛ hη
    hgc hgd hΦm hΦnn hCabs
  rw [hsvC'] at hE
  obtain ⟨-, hΦsv4, -, -⟩ := henv sv ⟨by linarith, hsv4⟩
  have hΦsv0 := hΦnn sv ⟨by linarith, hsv4⟩
  have hlo : 1 ≤ (g sv).Φ ^ 2 := by
    have h1 : 2 * 0.99997 * (0.9999 - 0.33) ≤ 2 * (sin ψ₀ / ψ₀) * (Cv - (g 1).C) :=
      mul_le_mul (by linarith only [hk1]) (by linarith only [hCv0, hC1']) (by norm_num)
        (by linarith only [hk1])
    have h2 : 2 * (sin ψ₀ / ψ₀) * (sv - 1) * (0.0015 * (g sv).Φ + 0.00232)
        ≤ 2 * 1 * 3 * (0.0015 * (1.0015 * 4) + 0.00232) := by
      apply mul_le_mul
      · apply mul_le_mul (by linarith only [hk2]) (by linarith only [hsv4])
            (by linarith only [hsv1])
          (by norm_num)
      · nlinarith only [hΦsv4, hsv4]
      · nlinarith only [hΦsv0]
      · norm_num
    have h3 : 0 ≤ (g 1).Φ ^ 2 := sq_nonneg _
    norm_num at h1 h2
    linarith
  have hΦsv1 : 1 ≤ (g sv).Φ := by nlinarith only [hlo, hΦsv0]
  refine ⟨⟨g, sv, hΘ, by linarith, ⟨hgc.mono (Icc_subset_Icc le_rfl hsv4),
    fun s hs ↦ hgd s ⟨hs.1, lt_of_lt_of_le hs.2 hsv4⟩⟩, hg0, hbefore, hcross⟩,
    hsv1, hsvC'.trans hCv_def, (hpos sv (right_mem_Icc.mpr (by linarith))).1, hVsv, hΦsv1, ?_⟩
  change 0 < ((g sv).Φ + Dressing.η d sv (g sv).C) * tan ψ₀ / ψ₀
  unfold Dressing.η
  rw [hsvC']
  have h1 : |d.Λ sv * Cv| ≤ 0.00032 * 1 := by
    rw [abs_mul, abs_of_pos hCvpos]; exact mul_le_mul (hΛ sv) hCv1 hCvpos.le (by norm_num)
  have h2 := (abs_le.mp h1).1
  have h3 := (abs_le.mp (hη sv)).1
  have h4 : 0 < (g sv).Φ + (d.Λ sv * Cv + d.ηadd sv) := by linarith
  positivity

open Filter Topology

/-- A `C^∞` function on an open set `U` has its derivatives up to order `n` bounded on any compact
`K ⊆ U` by one constant. -/
theorem flatRealizedControl_derivs_bounded_aux_cpt {f : ℝ → ℝ} {U K : Set ℝ} (hU : IsOpen U)
    (hK : IsCompact K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i f U x‖ ≤ M := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (m := 0)
        (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU)
    exact ⟨max C 0, le_max_right _ _, fun i hi x hx ↦ by
      rw [Nat.le_zero.1 hi]; exact (hC x hx).trans (le_max_left _ _)⟩
  | succ n ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (m := n + 1)
        (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU)
    refine ⟨max M C, hM0.trans (le_max_left _ _), fun i hi x hx ↦ ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (hM i (by omega) x hx).trans (le_max_left _ _)
    · have : i = n + 1 := by omega
      subst this; exact (hC x hx).trans (le_max_right _ _)

end ReducedSystem
end BoussinesqBlowup
