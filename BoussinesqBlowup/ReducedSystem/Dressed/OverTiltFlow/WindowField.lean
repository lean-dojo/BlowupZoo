/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ODE
import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre

/-!
# The dressed over-tilt window field

Writes out the four components of the dressed window field and its denominator
`otDen ψ₀ (β - 1) C`, and proves the estimates behind existence, uniqueness and continuity of the
over-tilt flow (`flatOverTiltField_lipschitz`). With a priori bounds on window solutions, local
existence after the crossing and existence on the rest of the window, trajectories exist for all
hump lengths up to `Dhi` with uniform bounds (`flatOverTilt_endState_continuous_exists_aux`). The
smooth step, the cut-off hump and the dressed window field are Lipschitz in the hump length
(`flatOverTilt_endState_continuous_fieldD_aux`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup
namespace ReducedSystem

/-- The four components of the dressed window field, written out: `C' = Φ + Λ C + ηadd`,
`Φ' = (1 + ε₁) β / ρ`, `Θ' = (1 + ε₂) V / (ψ₀ ^ 2 + C ^ 2)` and `V' = (1 + ε₃) C (1 - β) Θ / ρ`. -/
theorem flatOverTiltField_lipschitz_apply_aux (ψ₀ σv D sv : ℝ) (d : Dressing) (s : ℝ) (x : St) :
    flatOverTiltField ψ₀ σv D sv d s x 0 = x.Φ + (d.Λ s * x.C + d.ηadd s) ∧
    flatOverTiltField ψ₀ σv D sv d s x 1 = (1 + d.ε₁ s) *
      (flatBeta ψ₀ σv D (s - sv) x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C) ∧
    flatOverTiltField ψ₀ σv D sv d s x 2 = (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C) ∧
    flatOverTiltField ψ₀ σv D sv d s x 3 = (1 + d.ε₃ s) *
      (x.C * (1 - flatBeta ψ₀ σv D (s - sv) x.C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C * x.Θ) := by
  simp [flatOverTiltField, Dressing.η]

/-- The window denominator `otDen ψ₀ (β - 1) C` is `ρ = √(C ^ 2 + (ψ₀ β) ^ 2)`, and both `|C|` and
`|ψ₀ β|` are at most `ρ`. -/
theorem flatOverTiltField_lipschitz_den_aux (ψ₀ β C : ℝ) :
    otDen ψ₀ (β - 1) C = Real.sqrt (C ^ 2 + (ψ₀ * β) ^ 2) ∧ |C| ≤ otDen ψ₀ (β - 1) C ∧
      |ψ₀ * β| ≤ otDen ψ₀ (β - 1) C := by
  have e : otDen ψ₀ (β - 1) C = Real.sqrt (C ^ 2 + (ψ₀ * β) ^ 2) := by
    unfold otDen; congr 1; ring
  refine ⟨e, ?_, ?_⟩
  · rw [e, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ψ₀ * β)])
  · rw [e, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg C])

/-- The window denominator `otDen ψ₀ b C` is at least `|C|`. -/
theorem flatOverTiltField_lipschitz_absC_aux (ψ₀ b C : ℝ) : |C| ≤ otDen ψ₀ b C := by
  simpa only [otDen, sq_abs] using flat_E1g_smallD_den_aux (ψ₀ := ψ₀) (b := b) (abs_nonneg C)

/-- The unit vector `(p, q) / √(p ^ 2 + q ^ 2)` is Lipschitz away from the origin. If both vectors
have length at least `m > 0`, each component moves by at most `2 / m * (|p - p'| + |q - q'|)`, and
each component is at most `1` in absolute value. -/
theorem flatOverTiltField_lipschitz_unit_aux {p q p' q' m : ℝ} (hm : 0 < m)
    (h1 : m ≤ Real.sqrt (p ^ 2 + q ^ 2)) (h2 : m ≤ Real.sqrt (p' ^ 2 + q' ^ 2)) :
    |p / Real.sqrt (p ^ 2 + q ^ 2) - p' / Real.sqrt (p' ^ 2 + q' ^ 2)| ≤
        2 / m * (|p - p'| + |q - q'|) ∧
    |q / Real.sqrt (p ^ 2 + q ^ 2) - q' / Real.sqrt (p' ^ 2 + q' ^ 2)| ≤
        2 / m * (|p - p'| + |q - q'|) ∧
    |p / Real.sqrt (p ^ 2 + q ^ 2)| ≤ 1 ∧ |q / Real.sqrt (p ^ 2 + q ^ 2)| ≤ 1 := by
  set r := Real.sqrt (p ^ 2 + q ^ 2) with hr
  set r' := Real.sqrt (p' ^ 2 + q' ^ 2) with hr'
  have hr0 : 0 < r := lt_of_lt_of_le hm h1
  have hr'0 : 0 < r' := lt_of_lt_of_le hm h2
  have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hr'2 : r' ^ 2 = p' ^ 2 + q' ^ 2 := Real.sq_sqrt (by positivity)
  have hpr : |p| ≤ r := by rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hqr : |q| ≤ r := by rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hpr' : |p'| ≤ r' := by
    rw [hr', ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hqr' : |q'| ≤ r' := by
    rw [hr', ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hcs : p * p' + q * q' ≤ r * r' := by
    have h := Real.abs_le_sqrt (show (p * p' + q * q') ^ 2 ≤ (p ^ 2 + q ^ 2) * (p' ^ 2 + q' ^ 2) by
      nlinarith [sq_nonneg (p * q' - q * p')])
    rw [Real.sqrt_mul (by positivity)] at h
    exact (le_abs_self _).trans h
  have hrr : |r - r'| ≤ |p - p'| + |q - q'| := by
    have h1 : (r - r') ^ 2 ≤ (p - p') ^ 2 + (q - q') ^ 2 := by nlinarith
    have h2 : |r - r'| ≤ Real.sqrt ((p - p') ^ 2 + (q - q') ^ 2) := Real.abs_le_sqrt h1
    have h3 : Real.sqrt ((p - p') ^ 2 + (q - q') ^ 2) ≤ |p - p'| + |q - q'| := by
      rw [show |p - p'| + |q - q'| = Real.sqrt ((|p - p'| + |q - q'|) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      nlinarith [abs_nonneg (p - p'), abs_nonneg (q - q'), sq_abs (p - p'), sq_abs (q - q')]
    exact h2.trans h3
  have key : ∀ a a' : ℝ, |a'| ≤ r' → |a / r - a' / r'| ≤ (|a - a'| + |r - r'|) / m := by
    intro a a' ha'
    have e : a / r - a' / r' = (a - a') / r + a' * (r' - r) / (r * r') := by grind
    rw [e]
    have t1 : |(a - a') / r| ≤ |a - a'| / m := by
      rw [abs_div, abs_of_pos hr0]; exact div_le_div_of_nonneg_left (abs_nonneg _) hm h1
    have t2 : |a' * (r' - r) / (r * r')| ≤ |r - r'| / m := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hr0 hr'0), abs_sub_comm]
      calc |a'| * |r - r'| / (r * r') ≤ r' * |r - r'| / (r * r') := by gcongr
        _ = |r - r'| / r := by field_simp
        _ ≤ |r - r'| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm h1
    calc _ ≤ |(a - a') / r| + |a' * (r' - r) / (r * r')| := abs_add_le _ _
      _ ≤ |a - a'| / m + |r - r'| / m := add_le_add t1 t2
      _ = (|a - a'| + |r - r'|) / m := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ ≤ (|p - p'| + |r - r'|) / m := key p p' hpr'
      _ ≤ (|p - p'| + (|p - p'| + |q - q'|)) / m := by gcongr
      _ ≤ (2 * (|p - p'| + |q - q'|)) / m :=
          div_le_div_of_nonneg_right (by linarith [abs_nonneg (q - q')]) hm.le
      _ = 2 / m * (|p - p'| + |q - q'|) := by ring
  · calc _ ≤ (|q - q'| + |r - r'|) / m := key q q' hqr'
      _ ≤ (|q - q'| + (|p - p'| + |q - q'|)) / m := by gcongr
      _ ≤ (2 * (|p - p'| + |q - q'|)) / m :=
          div_le_div_of_nonneg_right (by linarith [abs_nonneg (p - p')]) hm.le
      _ = 2 / m * (|p - p'| + |q - q'|) := by ring
  · rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hpr
  · rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hqr

/-- For `u ∈ [0, D]` the over-tilt target is Lipschitz in `C` with constant `tan ψ₀ / ψ₀`, and
`|flatBeta| ≤ (tan ψ₀ / ψ₀) |C| + 1 + 4 σv D / 27`. -/
theorem flatOverTiltField_lipschitz_beta_aux {ψ₀ σv D u : ℝ} (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv)
    (hD : 0 < D) (hu0 : 0 ≤ u) (huD : u ≤ D) (C₁ C₂ : ℝ) :
    |flatBeta ψ₀ σv D u C₁ - flatBeta ψ₀ σv D u C₂| ≤ tan ψ₀ / ψ₀ * |C₁ - C₂| ∧
    |flatBeta ψ₀ σv D u C₁| ≤ tan ψ₀ / ψ₀ * |C₁| + (1 + 4 * σv * D / 27) := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h0', h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ hu0
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ hD hu0 huD
  have hh0 : 0 ≤ bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) :=
    mul_nonneg hb0 (by linarith)
  have hh1 : bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) ≤ 4 * σv * D / 27 :=
    (mul_le_of_le_one_right hb0 (by linarith)).trans hb1
  have e : ∀ C, flatBeta ψ₀ σv D u C = C * (tan ψ₀ / ψ₀ * (1 - flatStep (u / u0)))
      + (1 + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))) * flatStep (u / u0) := by
    intro C; unfold flatBeta flatHump; ring
  constructor
  · rw [e C₁, e C₂, show C₁ * (tan ψ₀ / ψ₀ * (1 - flatStep (u / u0)))
      + (1 + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))) * flatStep (u / u0)
      - (C₂ * (tan ψ₀ / ψ₀ * (1 - flatStep (u / u0)))
      + (1 + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))) * flatStep (u / u0))
      = (C₁ - C₂) * (tan ψ₀ / ψ₀ * (1 - flatStep (u / u0))) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hτ0 (by linarith)), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hτ0 (by linarith)) (abs_nonneg _)
  · rw [e C₁]
    calc _ ≤ |C₁ * (tan ψ₀ / ψ₀ * (1 - flatStep (u / u0)))|
          + |(1 + bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))) * flatStep (u / u0)| :=
          abs_add_le _ _
      _ ≤ tan ψ₀ / ψ₀ * |C₁| + (1 + 4 * σv * D / 27) := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg (mul_nonneg hτ0 (by linarith)), mul_comm]
            exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right hτ0 (by linarith)) (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
            calc _ ≤ (1 + 4 * σv * D / 27) * 1 := mul_le_mul (by linarith) h1 h0 (by positivity)
              _ = _ := mul_one _

/-- The smooth step is positive at every positive argument. -/
theorem flatOverTiltField_lipschitz_step_pos_aux {x : ℝ} (hx : 0 < x) : 0 < flatStep x := by
  rcases le_or_gt 1 x with h1 | h1
  · rw [flatStep_of_one_le x h1]; exact one_pos
  · have hsm : StrictMonoOn flatStep (Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) flatStep_contDiff.continuous.continuousOn
      rw [interior_Icc]
      intro y hy
      rw [(flatStep_hasDerivAt y hy).deriv]
      exact div_pos (Real.exp_pos _) flatZ_pos
    have := hsm (left_mem_Icc.mpr zero_le_one) ⟨hx.le, h1.le⟩ hx
    rwa [flatStep_of_nonpos 0 le_rfl] at this

/-- The window denominator is positive at times `s ∈ [a', sv + D]` when `C ≠ 0` or `a' > sv`. In the
second case the blend has started, so `β > 0` even at `C = 0`. -/
private theorem flatOverTiltField_lipschitz_denpos_aux {ψ₀ σv D sv a' s C : ℝ} (hψ : 0 < ψ₀)
    (hσ : 0 ≤ σv) (hs : s ∈ Icc a' (sv + D))
    (h : C ≠ 0 ∨ sv < a') : 0 < otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) C - 1) C := by
  obtain ⟨e, hC, hβ⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ (flatBeta ψ₀ σv D (s - sv) C) C
  rcases h with hC0 | hsv
  · exact lt_of_lt_of_le (abs_pos.mpr hC0) hC
  · rcases ne_or_eq C 0 with hC0 | hC0
    · exact lt_of_lt_of_le (abs_pos.mpr hC0) hC
    · subst hC0
      have hu : 0 < s - sv := by linarith [hs.1]
      have hH : 0 < flatStep ((s - sv) / u0) :=
        flatOverTiltField_lipschitz_step_pos_aux (div_pos hu (by unfold u0; norm_num))
      obtain ⟨_, h1'⟩ := flatRealizedControl_smooth_step_aux ((s - sv - D + u0) / u0)
      have hb : 0 ≤ bProfile σv D (s - sv) := bProfile_nonneg hσ hu.le
      have hβpos : 0 < flatBeta ψ₀ σv D (s - sv) 0 := by
        unfold flatBeta flatHump
        simp only [zero_mul, zero_div, zero_add]
        exact mul_pos
            (by nlinarith [mul_nonneg hb
                 (by linarith : (0 : ℝ) ≤ 1 - flatStep ((s - sv - D + u0) / u0))]) hH
      refine lt_of_lt_of_le ?_ hβ
      rw [abs_of_pos (mul_pos hψ hβpos)]; positivity

/-- For a `C^1` dressing and a fixed state, the window field is continuous in time on `[a', sv + D]`
when `C ≠ 0` or `a' > sv`. -/
private theorem flatOverTiltField_lipschitz_cont_aux {ψ₀ σv D sv : ℝ} {d : Dressing}
    (hd : d.IsC1) (hψ : 0 < ψ₀)
    (hσ : 0 ≤ σv) (x : St) {a' : ℝ}
    (h : x.C ≠ 0 ∨ sv < a') :
    ContinuousOn (fun s ↦ flatOverTiltField ψ₀ σv D sv d s x) (Icc a' (sv + D)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have hH : Continuous flatStep := flatStep_contDiff.continuous
  have hβ : Continuous fun s : ℝ ↦ flatBeta ψ₀ σv D (s - sv) x.C := by
    unfold flatBeta flatHump bProfile; fun_prop
  have hden : Continuous fun s : ℝ ↦ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C := by
    unfold otDen; fun_prop
  have hden0 : ∀ s ∈ Icc a' (sv + D), otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C ≠ 0 :=
    fun s hs ↦ (flatOverTiltField_lipschitz_denpos_aux hψ hσ hs h).ne'
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · have e : (fun s ↦ flatOverTiltField ψ₀ σv D sv d s x 0) =
        fun s ↦ x.Φ + (d.Λ s * x.C + d.ηadd s) :=
      funext fun s ↦ (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x).1
    simp only [Fin.zero_eta, e]
    exact (continuous_const.add
        ((h4.continuous.mul continuous_const).add h5.continuous)).continuousOn
  · have e : (fun s ↦ flatOverTiltField ψ₀ σv D sv d s x 1) = fun s ↦ (1 + d.ε₁ s) *
        (flatBeta ψ₀ σv D (s - sv) x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C) :=
      funext fun s ↦ (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x).2.1
    simp only [Fin.mk_one, e]
    exact (continuous_const.add h1.continuous).continuousOn.mul
      (hβ.continuousOn.div hden.continuousOn hden0)
  · have e : (fun s ↦ flatOverTiltField ψ₀ σv D sv d s x 2) =
        fun s ↦ (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C) :=
      funext fun s ↦ (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x).2.2.1
    simp only [Fin.reduceFinMk, e]
    exact ((continuous_const.add h2.continuous).mul continuous_const).continuousOn
  · have e : (fun s ↦ flatOverTiltField ψ₀ σv D sv d s x 3) = fun s ↦ (1 + d.ε₃ s) *
        (x.C * (1 - flatBeta ψ₀ σv D (s - sv) x.C) /
          otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C * x.Θ) :=
      funext fun s ↦ (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x).2.2.2
    simp only [Fin.reduceFinMk, e]
    exact (continuous_const.add h3.continuous).continuousOn.mul
      ((((continuous_const.mul (continuous_const.sub hβ)).continuousOn).div
        hden.continuousOn hden0).mul
        continuousOn_const)

/-- The quotients of the dressed window field by its denominator, a step of
`flatOverTiltField_lipschitzOn`: on states with denominator at least `m > 0` they are Lipschitz
in `C` and at most `1`. -/
private theorem flatOverTiltField_lipschitzOn_unit_aux {ψ₀ σv D sv s m τ : ℝ}
    (hτ : τ = tan ψ₀ / ψ₀) (hψ : 0 < ψ₀) (hσ : 0 ≤ σv) (hD : 0 < D) (hτ0 : 0 ≤ τ)
    (hu0 : 0 ≤ s - sv) (huD : s - sv ≤ D) (hm : 0 < m) {x y : St}
    (hmx : m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C)
    (hmy : m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) y.C - 1) y.C) :
    |x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C
      - y.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) y.C - 1) y.C| ≤
        2 / m * (1 + ψ₀ * τ) * |x.C - y.C| ∧
    |(ψ₀ * flatBeta ψ₀ σv D (s - sv) x.C) / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C
      - (ψ₀ * flatBeta ψ₀ σv D (s - sv) y.C) / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) y.C - 1) y.C|
        ≤ 2 / m * (1 + ψ₀ * τ) * |x.C - y.C| ∧
    |x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C| ≤ 1 ∧
    |(ψ₀ * flatBeta ψ₀ σv D (s - sv) x.C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C| ≤ 1 := by
  subst hτ
  obtain ⟨ex, -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C) x.C
  obtain ⟨ey, -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ (flatBeta ψ₀ σv D (s - sv) y.C) y.C
  rw [ex] at hmx ⊢
  rw [ey] at hmy ⊢
  obtain ⟨u1, u2, u3, u4⟩ := flatOverTiltField_lipschitz_unit_aux hm hmx hmy
  have hdβ : |ψ₀ * flatBeta ψ₀ σv D (s - sv) x.C - ψ₀ * flatBeta ψ₀ σv D (s - sv) y.C|
      ≤ ψ₀ * (tan ψ₀ / ψ₀) * |x.C - y.C| := by
    rw [← mul_sub, abs_mul, abs_of_pos hψ, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (flatOverTiltField_lipschitz_beta_aux hτ0 hσ hD hu0 huD x.C y.C).1 hψ.le
  have hsum : |x.C - y.C| + |ψ₀ * flatBeta ψ₀ σv D (s - sv) x.C -
      ψ₀ * flatBeta ψ₀ σv D (s - sv) y.C|
      ≤ (1 + ψ₀ * (tan ψ₀ / ψ₀)) * |x.C - y.C| := by linarith
  have hm2 : 0 ≤ 2 / m := by positivity
  refine ⟨u1.trans ?_, u2.trans ?_, u3, u4⟩ <;>
  · calc 2 / m * _ ≤ 2 / m * ((1 + ψ₀ * (tan ψ₀ / ψ₀)) * |x.C - y.C|) :=
        mul_le_mul_of_nonneg_left hsum hm2
      _ = _ := by ring

/-- The dressed window field is Lipschitz and bounded on a set of states. At a time `s` of the
window, take a set `S` of states with norm at most `M` and denominator at least `m > 0`, and bounds
`E` on `|1 + εᵢ|`, `Λb` on `|Λ|` and `ηb` on `|ηadd|`. On `S` the field is Lipschitz with an
explicit constant and bounded in norm by an explicit constant. -/
private theorem flatOverTiltField_lipschitzOn (ψ₀ σv D sv : ℝ) (d : Dressing) (hψ : 0 < ψ₀)
    (hψ' : ψ₀ < π / 2) (hσ : 0 ≤ σv) (hD : 0 < D) :
    ∀ s ∈ Icc sv (sv + D), ∀ (M m E Λb ηb : ℝ), 0 ≤ M → 0 < m →
      |1 + d.ε₁ s| ≤ E → |1 + d.ε₂ s| ≤ E → |1 + d.ε₃ s| ≤ E → |d.Λ s| ≤ Λb → |d.ηadd s| ≤ ηb →
      ∀ S : Set St, (∀ x ∈ S, ‖x‖ ≤ M ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C) →
        LipschitzOnWith (Real.toNNReal
          ((1 + Λb) + E * (2 / (m * ψ₀) * (1 + ψ₀ * (tan ψ₀ / ψ₀)))
            + E * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4)
            + E * (2 / m * (1 + ψ₀ * (tan ψ₀ / ψ₀)) * (2 + tan ψ₀ / ψ₀ * M + 4 * σv * D / 27) * M
              + tan ψ₀ / ψ₀ * M + (2 + tan ψ₀ / ψ₀ * M + 4 * σv * D / 27))))
          (flatOverTiltField ψ₀ σv D sv d s) S ∧
        ∀ x ∈ S, ‖flatOverTiltField ψ₀ σv D sv d s x‖ ≤
          (M + Λb * M + ηb) + E / ψ₀ + E * M / ψ₀ ^ 2
            + E * (2 + tan ψ₀ / ψ₀ * M + 4 * σv * D / 27) * M := by
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
    div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψ'.le) hψ.le
  intro s hs M m E Λb ηb hM hm hE1 hE2 hE3 hΛb hηb S hS
  set τ := tan ψ₀ / ψ₀
  set B := 2 + τ * M + 4 * σv * D / 27
  have hu0 : 0 ≤ s - sv := by linarith [hs.1]
  have huD : s - sv ≤ D := by linarith [hs.2]
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE1
  have hΛb0 : 0 ≤ Λb := (abs_nonneg _).trans hΛb
  have hηb0 : 0 ≤ ηb := (abs_nonneg _).trans hηb
  have hβC : ∀ x ∈ S, |flatBeta ψ₀ σv D (s - sv) x.C| ≤ τ * M + (1 + 4 * σv * D / 27) := by
    intro x hx
    have := (flatOverTiltField_lipschitz_beta_aux hτ0 hσ hD hu0 huD x.C x.C).2
    have hC : |x.C| ≤ M := (norm_le_pi_norm x 0).trans (hS x hx).1
    nlinarith
  have h1β : ∀ x ∈ S, |1 - flatBeta ψ₀ σv D (s - sv) x.C| ≤ B := by grind
  have hunit := fun x (hx : x ∈ S) y (hy : y ∈ S) ↦
    flatOverTiltField_lipschitzOn_unit_aux (τ := τ) rfl hψ hσ hD hτ0 hu0 huD hm (hS x hx).2
      (hS y hy).2
  constructor
  · set Kr := (1 + Λb) + E * (2 / (m * ψ₀) * (1 + ψ₀ * τ)) + E * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4)
      + E * (2 / m * (1 + ψ₀ * τ) * B * M + τ * M + B) with hKr
    have p1 : 0 ≤ E * (2 / (m * ψ₀) * (1 + ψ₀ * τ)) := by positivity
    have p2 : 0 ≤ E * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) := by positivity
    have p3 : 0 ≤ E * (2 / m * (1 + ψ₀ * τ) * B * M + τ * M + B) := by positivity
    have hK0 : 0 ≤ Kr := by rw [hKr]; linarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ hK0]
    have hd0 : 0 ≤ dist x y := dist_nonneg
    have hcd : ∀ i, |x i - y i| ≤ dist x y := fun i ↦ dist_le_pi_dist x y i
    have xb : ∀ i, |x i| ≤ M := fun i ↦ (norm_le_pi_norm x i).trans (hS x hx).1
    have yb : ∀ i, |y i| ≤ M := fun i ↦ (norm_le_pi_norm y i).trans (hS y hy).1
    obtain ⟨f0, f1, f2, f3⟩ := flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x
    obtain ⟨g0, g1, g2, g3⟩ := flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s y
    obtain ⟨ua, ub, uc, _⟩ := hunit x hx y hy
    obtain ⟨-, -, uc', _⟩ := hunit y hy x hx
    have hcd0 : |x.C - y.C| ≤ dist x y := hcd 0
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [f0, g0]
      simp only [St.Φ, St.C]
      rw [show x 1 + (d.Λ s * x 0 + d.ηadd s) - (y 1 + (d.Λ s * y 0 + d.ηadd s))
        = (x 1 - y 1) + d.Λ s * (x 0 - y 0) by ring]
      calc _ ≤ |x 1 - y 1| + |d.Λ s * (x 0 - y 0)| := abs_add_le _ _
        _ ≤ dist x y + Λb * dist x y := by
            rw [abs_mul]; exact add_le_add (hcd 1) (mul_le_mul hΛb (hcd 0) (abs_nonneg _) hΛb0)
        _ = (1 + Λb) * dist x y := by ring
        _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
    · simp only [Fin.mk_one]
      rw [f1, g1, ← mul_sub, abs_mul]
      have e : ∀ z : St, flatBeta ψ₀ σv D (s - sv) z.C /
          otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) z.C - 1) z.C
          = (1 / ψ₀) * ((ψ₀ * flatBeta ψ₀ σv D (s - sv) z.C) /
            otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) z.C - 1) z.C) := by
        intro z; field_simp
      rw [e x, e y, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ψ₀)]
      calc |1 + d.ε₁ s| * (1 / ψ₀ * _) ≤
            E * (1 / ψ₀ * (2 / m * (1 + ψ₀ * τ) * |x.C - y.C|)) := by gcongr
        _ ≤ E * (1 / ψ₀ * (2 / m * (1 + ψ₀ * τ) * dist x y)) := by gcongr
        _ = E * (2 / (m * ψ₀) * (1 + ψ₀ * τ)) * dist x y := by field_simp
        _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
    · simp only [Fin.reduceFinMk]
      rw [f2, g2]
      simp only [St.V, St.C]
      rw [← mul_sub, abs_mul]
      have := (flatOverTiltField_lipschitz_comp2_aux (V₂ := y 3) hψ (xb 0) (yb 0) (xb 3)).1
      calc |1 + d.ε₂ s| * |x 3 / feedDen ψ₀ (x 0) - y 3 / feedDen ψ₀ (y 0)|
          ≤ E * ((1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * max |x 0 - y 0| |x 3 - y 3|) := by gcongr
        _ ≤ E * ((1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * dist x y) := by
            gcongr; exact max_le (hcd 0) (hcd 3)
        _ = E * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4) * dist x y := by ring
        _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
    · simp only [Fin.reduceFinMk]
      rw [f3, g3, ← mul_sub, abs_mul]
      set A₁ := x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C
      set A₂ := y.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) y.C - 1) y.C
      set B₁ := 1 - flatBeta ψ₀ σv D (s - sv) x.C with hB₁
      set B₂ := 1 - flatBeta ψ₀ σv D (s - sv) y.C with hB₂
      have hΘx : |x.Θ| ≤ M := xb 2
      have hΘd : |x.Θ - y.Θ| ≤ dist x y := hcd 2
      have hB12 : |B₁ - B₂| ≤ τ * dist x y := by
        rw [hB₁, hB₂, show (1 - flatBeta ψ₀ σv D (s - sv) x.C) - (1 - flatBeta ψ₀ σv D (s - sv) y.C)
          = -(flatBeta ψ₀ σv D (s - sv) x.C - flatBeta ψ₀ σv D (s - sv) y.C) by ring, abs_neg]
        exact (flatOverTiltField_lipschitz_beta_aux hτ0 hσ hD hu0 huD x.C y.C).1.trans
          (mul_le_mul_of_nonneg_left hcd0 hτ0)
      have e : x.C * B₁ / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C * x.Θ
          - y.C * B₂ / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) y.C - 1) y.C * y.Θ
          = (A₁ - A₂) * B₁ * x.Θ + A₂ * (B₁ - B₂) * x.Θ + A₂ * B₂ * (x.Θ - y.Θ) := by ring
      rw [e]
      have t1 : |(A₁ - A₂) * B₁ * x.Θ| ≤ (2 / m * (1 + ψ₀ * τ) * dist x y) * B * M := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (ua.trans (by gcongr)) (h1β x hx)
            (abs_nonneg _) (by positivity))
          hΘx (abs_nonneg _) (by positivity)
      have t2 : |A₂ * (B₁ - B₂) * x.Θ| ≤ 1 * (τ * dist x y) * M := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul uc' hB12 (abs_nonneg _) zero_le_one) hΘx (abs_nonneg _)
          (by positivity)
      have t3 : |A₂ * B₂ * (x.Θ - y.Θ)| ≤ 1 * B * dist x y := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul uc' (h1β y hy) (abs_nonneg _) zero_le_one) hΘd (abs_nonneg _)
          (by positivity)
      have hsum : |(A₁ - A₂) * B₁ * x.Θ + A₂ * (B₁ - B₂) * x.Θ + A₂ * B₂ * (x.Θ - y.Θ)|
          ≤ (2 / m * (1 + ψ₀ * τ) * B * M + τ * M + B) * dist x y := by
        calc _ ≤ |(A₁ - A₂) * B₁ * x.Θ + A₂ * (B₁ - B₂) * x.Θ| +
              |A₂ * B₂ * (x.Θ - y.Θ)| := abs_add_le _ _
          _ ≤ (|(A₁ - A₂) * B₁ * x.Θ| + |A₂ * (B₁ - B₂) * x.Θ|) + |A₂ * B₂ * (x.Θ - y.Θ)| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((2 / m * (1 + ψ₀ * τ) * dist x y) * B * M + 1 * (τ * dist x y) * M) +
              1 * B * dist x y :=
              add_le_add (add_le_add t1 t2) t3
          _ = _ := by ring
      calc |1 + d.ε₃ s| * _ ≤ E * ((2 / m * (1 + ψ₀ * τ) * B * M + τ * M + B) * dist x y) :=
            mul_le_mul hE3 hsum (abs_nonneg _) hE0
        _ = E * (2 / m * (1 + ψ₀ * τ) * B * M + τ * M + B) * dist x y := by ring
        _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
  · intro x hx
    have xb : ∀ i, |x i| ≤ M := fun i ↦ (norm_le_pi_norm x i).trans (hS x hx).1
    obtain ⟨f0, f1, f2, f3⟩ := flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x
    obtain ⟨-, -, uc, ud⟩ := hunit x hx x hx
    have p1 : (0 : ℝ) ≤ E / ψ₀ := by positivity
    have p2 : (0 : ℝ) ≤ E * M / ψ₀ ^ 2 := by positivity
    have p3 : (0 : ℝ) ≤ E * B * M := by positivity
    have p4 : (0 : ℝ) ≤ M + Λb * M + ηb := by positivity
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [f0]
      simp only [St.Φ, St.C]
      calc |x 1 + (d.Λ s * x 0 + d.ηadd s)| ≤ |x 1| + (|d.Λ s * x 0| + |d.ηadd s|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ M + (Λb * M + ηb) := by
            rw [abs_mul]
            exact add_le_add (xb 1) (add_le_add (mul_le_mul hΛb (xb 0) (abs_nonneg _) hΛb0) hηb)
        _ = M + Λb * M + ηb := by ring
        _ ≤ _ := by linarith
    · simp only [Fin.mk_one]
      rw [f1, abs_mul]
      have e : flatBeta ψ₀ σv D (s - sv) x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C
          = (1 / ψ₀) * ((ψ₀ * flatBeta ψ₀ σv D (s - sv) x.C) /
            otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C) := by field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ψ₀)]
      calc |1 + d.ε₁ s| * (1 / ψ₀ * _) ≤ E * (1 / ψ₀ * 1) := by gcongr
        _ = E / ψ₀ := by ring
        _ ≤ _ := by linarith
    · simp only [Fin.reduceFinMk]
      rw [f2]
      simp only [St.V, St.C]
      rw [abs_mul]
      have := (flatOverTiltField_lipschitz_comp2_aux (C₂ := x 0)
          (V₂ := x 3) hψ (xb 0) (xb 0) (xb 3)).2
      calc |1 + d.ε₂ s| * |x 3 / feedDen ψ₀ (x 0)| ≤ E * (|x 3| / ψ₀ ^ 2) := by gcongr
        _ ≤ E * (M / ψ₀ ^ 2) := by gcongr; exact xb 3
        _ = E * M / ψ₀ ^ 2 := by ring
        _ ≤ _ := by linarith
    · simp only [Fin.reduceFinMk]
      rw [f3, abs_mul]
      have e : x.C * (1 - flatBeta ψ₀ σv D (s - sv) x.C) /
            otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C * x.Θ
          = (x.C / otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C)
            * (1 - flatBeta ψ₀ σv D (s - sv) x.C) * x.Θ := by ring
      rw [e, abs_mul, abs_mul]
      calc |1 + d.ε₃ s| * (_ * |1 - flatBeta ψ₀ σv D (s - sv) x.C| * |x.Θ|) ≤ E * (1 * B * M) :=
            mul_le_mul hE3 (mul_le_mul (mul_le_mul uc (h1β x hx) (abs_nonneg _) zero_le_one) (xb 2)
              (abs_nonneg _) (by positivity)) (by positivity) hE0
        _ = E * B * M := by ring
        _ ≤ _ := by linarith

/-- The estimates on the dressed window field behind the existence, uniqueness and continuity of the
over-tilt flow: the denominator is at least `|C|`, the field is continuous in time for a fixed
state as in `flatOverTiltField_lipschitz_cont_aux`, and on a set of states with norm at most `M`
and denominator at least `m > 0` it is Lipschitz and bounded (`flatOverTiltField_lipschitzOn`). -/
theorem flatOverTiltField_lipschitz (ψ₀ σv D sv : ℝ) (d : Dressing) (hd : d.IsC1) (hψ : 0 < ψ₀)
    (hψ' : ψ₀ < π / 2) (hσ : 0 ≤ σv) (hD : 0 < D) :
    (∀ b C : ℝ, |C| ≤ otDen ψ₀ b C) ∧
    (∀ x : St, ∀ a' ∈ Icc sv (sv + D), (x.C ≠ 0 ∨ sv < a') →
      ContinuousOn (fun s ↦ flatOverTiltField ψ₀ σv D sv d s x) (Icc a' (sv + D))) ∧
    ∀ s ∈ Icc sv (sv + D), ∀ (M m E Λb ηb : ℝ), 0 ≤ M → 0 < m →
      |1 + d.ε₁ s| ≤ E → |1 + d.ε₂ s| ≤ E → |1 + d.ε₃ s| ≤ E → |d.Λ s| ≤ Λb → |d.ηadd s| ≤ ηb →
      ∀ S : Set St, (∀ x ∈ S, ‖x‖ ≤ M ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C) →
        LipschitzOnWith (Real.toNNReal
          ((1 + Λb) + E * (2 / (m * ψ₀) * (1 + ψ₀ * (tan ψ₀ / ψ₀)))
            + E * (1 / ψ₀ ^ 2 + 2 * M ^ 2 / ψ₀ ^ 4)
            + E * (2 / m * (1 + ψ₀ * (tan ψ₀ / ψ₀)) * (2 + tan ψ₀ / ψ₀ * M + 4 * σv * D / 27) * M
              + tan ψ₀ / ψ₀ * M + (2 + tan ψ₀ / ψ₀ * M + 4 * σv * D / 27))))
          (flatOverTiltField ψ₀ σv D sv d s) S ∧
        ∀ x ∈ S, ‖flatOverTiltField ψ₀ σv D sv d s x‖ ≤
          (M + Λb * M + ηb) + E / ψ₀ + E * M / ψ₀ ^ 2
            + E * (2 + tan ψ₀ / ψ₀ * M + 4 * σv * D / 27) * M :=
  ⟨fun b C ↦ flatOverTiltField_lipschitz_absC_aux ψ₀ b C,
    fun x _ _ h ↦ flatOverTiltField_lipschitz_cont_aux hd hψ hσ x h,
    flatOverTiltField_lipschitzOn ψ₀ σv D sv d hψ hψ' hσ hD⟩

/-- Once the blend has started the window denominator is bounded below whatever `C` is: for
`0 ≤ u₁ ≤ u` it is at least `ψ₀ flatStep (u₁ / u0) / √(1 + ψ₀ ^ 2 (tan ψ₀ / ψ₀) ^ 2)`. -/
theorem flatOverTilt_endState_continuous_dengen_aux {ψ₀ σv D u u₁ : ℝ} (hψ : 0 < ψ₀)
    (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u) (C : ℝ) :
    ψ₀ * flatStep (u₁ / u0) / Real.sqrt (1 + ψ₀ ^ 2 * (tan ψ₀ / ψ₀) ^ 2)
      ≤ otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C := by
  obtain ⟨e, -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ (flatBeta ψ₀ σv D u C) C
  rw [e]
  set τ := tan ψ₀ / ψ₀
  set a := τ * (1 - flatStep (u / u0)) with ha
  set b := (1 + flatHump σv D u) * flatStep (u / u0) with hb
  have hβ : flatBeta ψ₀ σv D u C = a * C + b := by rw [ha, hb]; unfold flatBeta; ring
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨_, h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hu0' : 0 ≤ u := hu₁.trans hu
  have hhump : 0 ≤ flatHump σv D u := by
    unfold flatHump; exact mul_nonneg (bProfile_nonneg hσ hu0') (by linarith)
  have ha0 : 0 ≤ a := mul_nonneg hτ0 (by linarith)
  have haτ : a ≤ τ := mul_le_of_le_one_right hτ0 (by linarith)
  have hH₁ : flatStep (u₁ / u0) ≤ flatStep (u / u0) :=
    flatStep_monotone.1 (div_le_div_of_nonneg_right hu (by unfold u0; norm_num))
  have hH₁0 : 0 ≤ flatStep (u₁ / u0) := (flatRealizedControl_smooth_step_aux _).1
  have hb : flatStep (u₁ / u0) ≤ b := by nlinarith
  have key : (ψ₀ * b) ^ 2 ≤ (1 + ψ₀ ^ 2 * a ^ 2) * (C ^ 2 + (ψ₀ * (a * C + b)) ^ 2) := by
    nlinarith [sq_nonneg ((1 + ψ₀ ^ 2 * a ^ 2) * C + ψ₀ ^ 2 * a * b)]
  have key2 : (ψ₀ * flatStep (u₁ / u0) / Real.sqrt (1 + ψ₀ ^ 2 * τ ^ 2)) ^ 2
      ≤ C ^ 2 + (ψ₀ * (a * C + b)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (ψ₀ * flatStep (u₁ / u0)) ^ 2 ≤ (ψ₀ * b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hψ.le) 2
    have h2 : (1 + ψ₀ ^ 2 * a ^ 2) ≤ (1 + ψ₀ ^ 2 * τ ^ 2) := by
      nlinarith [mul_le_mul haτ haτ ha0 hτ0, sq_nonneg ψ₀]
    have h3 : 0 ≤ C ^ 2 + (ψ₀ * (a * C + b)) ^ 2 := by positivity
    calc (ψ₀ * flatStep (u₁ / u0)) ^ 2 ≤ (ψ₀ * b) ^ 2 := h1
      _ ≤ (1 + ψ₀ ^ 2 * a ^ 2) * (C ^ 2 + (ψ₀ * (a * C + b)) ^ 2) := key
      _ ≤ (C ^ 2 + (ψ₀ * (a * C + b)) ^ 2) * (1 + ψ₀ ^ 2 * τ ^ 2) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 h3
  rw [hβ]
  calc ψ₀ * flatStep (u₁ / u0) / Real.sqrt (1 + ψ₀ ^ 2 * τ ^ 2)
      = Real.sqrt ((ψ₀ * flatStep (u₁ / u0) / Real.sqrt (1 + ψ₀ ^ 2 * τ ^ 2)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (C ^ 2 + (ψ₀ * (a * C + b)) ^ 2) := Real.sqrt_le_sqrt key2

/-- Pointwise bounds on the window coefficients for `u ∈ [0, D]`: `|β / ρ| ≤ 1 / ψ₀` and
`|C (1 - β) / ρ| ≤ 2 + (tan ψ₀ / ψ₀) |C| + 4 σv D / 27`. -/
private theorem flatOverTilt_endState_continuous_ptw_aux {ψ₀ σv D u : ℝ} (hψ : 0 < ψ₀)
    (hτ0 : 0 ≤ tan ψ₀ / ψ₀)
    (hσ : 0 ≤ σv) (hD : 0 < D) (hu0 : 0 ≤ u) (huD : u ≤ D) (C : ℝ) :
    |flatBeta ψ₀ σv D u C / otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C| ≤ 1 / ψ₀ ∧
    |C * (1 - flatBeta ψ₀ σv D u C) / otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C|
      ≤ 2 + tan ψ₀ / ψ₀ * |C| + 4 * σv * D / 27 := by
  set β := flatBeta ψ₀ σv D u C with hβ
  obtain ⟨-, hCden, hβden⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β C
  have hβb := (flatOverTiltField_lipschitz_beta_aux hτ0 hσ hD hu0 huD C C).2
  rw [← hβ] at hβb
  have h1β : |1 - β| ≤ 2 + tan ψ₀ / ψ₀ * |C| + 4 * σv * D / 27 := by grind
  have hden0 : 0 ≤ otDen ψ₀ (β - 1) C := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hden0 with h0 | hpos
  · rw [← h0]; simp only [div_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  constructor
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [abs_mul, abs_of_pos hψ] at hβden
    calc |β| = 1 / ψ₀ * (ψ₀ * |β|) := by field_simp
      _ ≤ 1 / ψ₀ * otDen ψ₀ (β - 1) C := mul_le_mul_of_nonneg_left hβden (by positivity)
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul]
    calc |C| * |1 - β| ≤ otDen ψ₀ (β - 1) C * (2 + tan ψ₀ / ψ₀ * |C| + 4 * σv * D / 27) :=
          mul_le_mul hCden h1β (abs_nonneg _) hden0
      _ = _ := by ring

/-- The coefficient of the energy of a dressed window solution, a step of
`flatOverTilt_endState_continuous_apriori_aux`. -/
private theorem flatOverTilt_endState_continuous_coef_aux {ψ₀ σv D Dhi E CB C ε₂ ε₃ u : ℝ}
    (hψ : 0 < ψ₀) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hD : 0 < D) (hDhi : D ≤ Dhi)
    (hE0 : 0 ≤ E) (hu0 : 0 ≤ u) (huD : u ≤ D) (hε₂ : |1 + ε₂| ≤ E) (hε₃ : |1 + ε₃| ≤ E)
    (hC : |C| ≤ CB) :
    |(1 + ε₂) * (1 / feedDen ψ₀ C) + (1 + ε₃) * (C * (1 - flatBeta ψ₀ σv D u C) /
        otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C)| ≤
      E * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ * CB + 4 * σv * Dhi / 27)) := by
  have hm : ψ₀ ^ 2 ≤ feedDen ψ₀ C := by unfold feedDen; nlinarith
  have hmpos : 0 < feedDen ψ₀ C := lt_of_lt_of_le (pow_pos hψ 2) hm
  have t1 : |(1 + ε₂) * (1 / feedDen ψ₀ C)| ≤ E * (1 / ψ₀ ^ 2) := by
    rw [abs_mul, abs_of_pos (div_pos one_pos hmpos)]
    exact mul_le_mul hε₂ (one_div_le_one_div_of_le (pow_pos hψ 2) hm) (by positivity) hE0
  have t2 : |(1 + ε₃) * (C * (1 - flatBeta ψ₀ σv D u C) / otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C)|
      ≤ E * (2 + tan ψ₀ / ψ₀ * CB + 4 * σv * Dhi / 27) := by
    rw [abs_mul]
    have h := (flatOverTilt_endState_continuous_ptw_aux hψ hτ0 hσ hD hu0 huD C).2
    refine mul_le_mul hε₃ (h.trans ?_) (abs_nonneg _) hE0
    have : tan ψ₀ / ψ₀ * |C| ≤ tan ψ₀ / ψ₀ * CB := mul_le_mul_of_nonneg_left hC hτ0
    have : 4 * σv * D / 27 ≤ 4 * σv * Dhi / 27 := by nlinarith
    linarith
  calc _ ≤ |(1 + ε₂) * (1 / feedDen ψ₀ C)| + |(1 + ε₃) * (C * (1 - flatBeta ψ₀ σv D u C) /
        otDen ψ₀ (flatBeta ψ₀ σv D u C - 1) C)| := abs_add_le _ _
    _ ≤ E * (1 / ψ₀ ^ 2) + E * (2 + tan ψ₀ / ψ₀ * CB + 4 * σv * Dhi / 27) := add_le_add t1 t2
    _ = _ := by ring

/-- A Grönwall bound for a rotation-like system, a step of
`flatOverTilt_endState_continuous_apriori_aux`: if `Θ' = p V` and `V' = q Θ` on `(a, c)` with
`|p + q| ≤ κ`, then `Θ² + V²` grows at most like `exp (κ (t - a))`. -/
private theorem sq_add_sq_le_mul_exp_of_hasDerivAt {a c κ : ℝ} {Θ V p q : ℝ → ℝ}
    (hac : a ≤ c) (hΘc : ContinuousOn Θ (Icc a c)) (hVc : ContinuousOn V (Icc a c))
    (hΘd : ∀ t ∈ Ioo a c, HasDerivAt Θ (p t * V t) t)
    (hVd : ∀ t ∈ Ioo a c, HasDerivAt V (q t * Θ t) t) (hpq : ∀ t ∈ Ioo a c, |p t + q t| ≤ κ) :
    ∀ t ∈ Icc a c, Θ t ^ 2 + V t ^ 2 ≤ (Θ a ^ 2 + V a ^ 2) * Real.exp (κ * (t - a)) := by
  have hEd : ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ (Θ s ^ 2 + V s ^ 2) * Real.exp (-κ * (s - a)))
      ((2 * Θ t * V t * (p t + q t) - κ * (Θ t ^ 2 + V t ^ 2)) * Real.exp (-κ * (t - a))) t := by
    intro t ht
    have h := (((hΘd t ht).pow 2).add ((hVd t ht).pow 2)).mul
      ((((hasDerivAt_id t).sub_const a).const_mul (-κ)).exp)
    refine h.congr_deriv ?_
    norm_num [id]
    ring
  have hEm : MonotoneOn (fun s ↦ -((Θ s ^ 2 + V s ^ 2) * Real.exp (-κ * (s - a)))) (Icc a c) := by
    refine monotoneOn_of_hasDerivAt_nonneg (((hΘc.pow 2).add (hVc.pow 2)).mul (by fun_prop)).neg
      (fun s hs ↦ (hEd s hs).neg) ?_
    intro s hs
    have hexp : 0 < Real.exp (-κ * (s - a)) := Real.exp_pos _
    have key : 2 * Θ s * V s * (p s + q s) ≤ κ * (Θ s ^ 2 + V s ^ 2) := by
      have h2 : |2 * Θ s * V s| ≤ Θ s ^ 2 + V s ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Θ s + V s), sq_nonneg (Θ s - V s)]
      calc _ ≤ |2 * Θ s * V s * (p s + q s)| := le_abs_self _
        _ = |2 * Θ s * V s| * |p s + q s| := abs_mul _ _
        _ ≤ (Θ s ^ 2 + V s ^ 2) * κ := mul_le_mul h2 (hpq s hs) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_right (sub_nonpos.mpr key) hexp.le
    rw [zero_mul] at this
    linarith
  intro t ht
  have h := hEm (left_mem_Icc.mpr hac) ht ht.1
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, neg_le_neg_iff] at h
  have hexp : Real.exp (-κ * (t - a)) * Real.exp (κ * (t - a)) = 1 := by
    rw [← Real.exp_add, show -κ * (t - a) + κ * (t - a) = 0 by ring, Real.exp_zero]
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (κ * (t - a))).le
  rw [mul_assoc, hexp, mul_one] at this
  exact this

/-- A priori bounds for a dressed window solution on `[a, c]` with `sv ≤ a`, `c ≤ sv + D` and
`D ≤ Dhi`, started from `x₀` with `‖x₀‖ ≤ N`. The dressing is bounded on `[sv, sv + Dhi]` by `E`,
`Λb` and `ηb`. Along the solution `|Φ| ≤ ΦB`, `|C| ≤ CB` and `Θ ^ 2 + V ^ 2 ≤ EB`, with explicit
`ΦB`, `CB` and `EB`, and `C` falls at rate at most `R₁` from its starting value. -/
theorem flatOverTilt_endState_continuous_apriori_aux {ψ₀ σv D sv a c E Λb ηb N Dhi : ℝ}
    {d : Dressing}
    {x₀ : St} {y : ℝ → St} (hψ : 0 < ψ₀) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hD : 0 < D)
    (hDhi : D ≤ Dhi) (ha : sv ≤ a) (hc : c ∈ Icc a (sv + D))
    (hE : ∀ s ∈ Icc sv (sv + Dhi), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb) (hE0 : 0 ≤ E) (hΛb0 : 0 ≤ Λb) (hηb0 : 0 ≤ ηb)
    (hN : ‖x₀‖ ≤ N) (hy0 : y a = x₀) (hyc : ContinuousOn y (Icc a c))
    (hyd : ∀ t ∈ Ioo a c, HasDerivAt y (flatOverTiltField ψ₀ σv D sv d t (y t)) t) :
    let ΦB := N + E / ψ₀ * Dhi
    let A := N + ΦB + Λb + ηb + 1
    let CB := A * Real.exp ((Λb + 1) * Dhi)
    let κ := E * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ * CB + 4 * σv * Dhi / 27))
    let EB := 2 * N ^ 2 * Real.exp (κ * Dhi)
    let R₁ := ΦB + Λb * CB + ηb
    ∀ t ∈ Icc a c, |(y t).Φ| ≤ ΦB ∧ |(y t).C| ≤ CB ∧ (y t).Θ ^ 2 + (y t).V ^ 2 ≤ EB ∧
      x₀.C - R₁ * (t - a) ≤ (y t).C := by
  intro ΦB A CB κ EB R₁
  have hac : a ≤ c := hc.1
  have hcD : c - a ≤ Dhi := by linarith [hc.2]
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hx₀ : ∀ i, |x₀ i| ≤ N := fun i ↦ (norm_le_pi_norm x₀ i).trans hN
  have hIoo : ∀ t ∈ Ioo a c, t ∈ Icc sv (sv + Dhi) ∧ 0 ≤ t - sv ∧ t - sv ≤ D := fun t ht ↦
    ⟨⟨by linarith [ht.1], by linarith [ht.2, hc.2]⟩, by linarith [ht.1], by linarith [ht.2, hc.2]⟩
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc a c) := (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc a c) := (continuous_apply 1).comp_continuousOn hyc
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc a c) := (continuous_apply 2).comp_continuousOn hyc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc a c) := (continuous_apply 3).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo a c,
      HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + (d.Λ t * (y t).C + d.ηadd t)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hyd t ht)) 0).congr_deriv
      (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).1
  have hΦd : ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ (y s).Φ) ((1 + d.ε₁ t) *
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hyd t ht)) 1).congr_deriv
      (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).2.1
  have hΘd : ∀ t ∈ Ioo a c,
      HasDerivAt (fun s ↦ (y s).Θ) ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hyd t ht)) 2).congr_deriv
      (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).2.2.1
  have hVd : ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ (y s).V) ((1 + d.ε₃ t) *
      ((y t).C * (1 - flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C * (y t).Θ)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hyd t ht)) 3).congr_deriv
      (flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).2.2.2
  have hyS : ∀ i, y a i = x₀ i := fun i ↦ by rw [hy0]
  have hΦ' : ∀ t ∈ Ioo a c, |(1 + d.ε₁ t) * (flatBeta ψ₀ σv D (t - sv) (y t).C /
      otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)| ≤ E / ψ₀ := by
    intro t ht
    obtain ⟨htI, hu0, huD⟩ := hIoo t ht
    rw [abs_mul]
    calc _ ≤ E * (1 / ψ₀) := mul_le_mul (hE t htI).1
          (flatOverTilt_endState_continuous_ptw_aux hψ hτ0 hσ hD hu0 huD _).1 (abs_nonneg _) hE0
      _ = E / ψ₀ := by ring
  have hm1 : MonotoneOn (fun s ↦ x₀.Φ + E / ψ₀ * (s - a) - (y s).Φ) (Icc a c) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub hΦc)
      (fun s hs ↦
        (((hasDerivAt_id s).sub_const a).const_mul (E / ψ₀) |>.const_add x₀.Φ).sub (hΦd s hs))
      (fun s hs ↦ by have := (abs_le.mp (hΦ' s hs)).2; simp only [mul_one]; linarith)
  have hm2 : MonotoneOn (fun s ↦ (y s).Φ + E / ψ₀ * (s - a) - x₀.Φ) (Icc a c) :=
    monotoneOn_of_hasDerivAt_nonneg ((hΦc.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub continuousOn_const)
      (fun s hs ↦
        ((hΦd s hs).add (((hasDerivAt_id s).sub_const a).const_mul (E / ψ₀))).sub_const x₀.Φ)
      (fun s hs ↦ by have := (abs_le.mp (hΦ' s hs)).1; simp only [mul_one]; linarith)
  have hEψ : 0 ≤ E / ψ₀ := by positivity
  have hΦB : ∀ t ∈ Icc a c, |(y t).Φ| ≤ ΦB := by
    intro t ht
    have h1 := hm1 (left_mem_Icc.mpr hac) ht ht.1
    have h2 := hm2 (left_mem_Icc.mpr hac) ht ht.1
    have h0 : (y a).Φ = x₀.Φ := hyS 1
    simp only [sub_self, mul_zero, add_zero, h0] at h1 h2
    have hta : E / ψ₀ * (t - a) ≤ E / ψ₀ * Dhi := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hEψ
    have hΦ0' : |x₀.Φ| ≤ N := hx₀ 1
    have hΦ0 := abs_le.mp hΦ0'
    change |(y t).Φ| ≤ N + E / ψ₀ * Dhi
    rw [abs_le]; constructor <;> linarith
  have hΦB0 : 0 ≤ ΦB := by change 0 ≤ N + E / ψ₀ * Dhi; nlinarith [hD.le.trans hDhi]
  have hApos : 0 < A := by change 0 < N + ΦB + Λb + ηb + 1; linarith
  have hwc : ContinuousOn (fun s ↦ A * Real.exp ((Λb + 1) * (s - a))) (Icc a c) := by fun_prop
  have hwd : ∀ s, HasDerivAt (fun s ↦ A * Real.exp ((Λb + 1) * (s - a)))
      (A * (Real.exp ((Λb + 1) * (s - a)) * ((Λb + 1) * 1))) s := fun s ↦
    ((((hasDerivAt_id s).sub_const a).const_mul (Λb + 1)).exp).const_mul A
  have hshell : ∀ t ∈ Ioo a c, ∀ Cv : ℝ, |Cv| < A * Real.exp ((Λb + 1) * (t - a)) + 1 →
      |(y t).Φ + (d.Λ t * Cv + d.ηadd t)| -
          A * (Real.exp ((Λb + 1) * (t - a)) * ((Λb + 1) * 1)) ≤ 0 := by
    intro t ht Cv hCv
    obtain ⟨htI, -, -⟩ := hIoo t ht
    set w := Real.exp ((Λb + 1) * (t - a))
    have hw1 : 1 ≤ w := Real.one_le_exp (by nlinarith [ht.1])
    have hΦt := hΦB t ⟨ht.1.le, ht.2.le⟩
    have hΛC : |d.Λ t * Cv| ≤ Λb * (A * w + 1) := by
      rw [abs_mul]; exact mul_le_mul (hE t htI).2.2.2.1 hCv.le (abs_nonneg _) hΛb0
    have h1 : |(y t).Φ + (d.Λ t * Cv + d.ηadd t)| ≤ ΦB + (Λb * (A * w + 1) + ηb) :=
      (abs_add_le _ _).trans (add_le_add hΦt
        ((abs_add_le _ _).trans (add_le_add hΛC (hE t htI).2.2.2.2)))
    have hAw : A ≤ A * w := le_mul_of_one_le_right hApos.le hw1
    have h2 : ΦB + (Λb * (A * w + 1) + ηb) ≤ A * (w * ((Λb + 1) * 1)) := by linarith
    linarith
  have hup : ∀ t ∈ Icc a c, (y t).C - A * Real.exp ((Λb + 1) * (t - a)) ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((y s).Φ + (d.Λ s * (y s).C + d.ηadd s))
        - A * (Real.exp ((Λb + 1) * (s - a)) * ((Λb + 1) * 1)))
      one_pos (hCc.sub hwc) ?_ ?_
    · have h0 : (y a).C = x₀.C := hyS 0
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, h0]
      have h1 := le_abs_self x₀.C
      have h2 : |x₀.C| ≤ N := hx₀ 0
      change x₀.C - (N + ΦB + Λb + ηb + 1) ≤ 0
      linarith only [h1, h2, hΦB0, hΛb0, hηb0]
    · intro t ht hP hP1
      refine ⟨(hCd t ht).sub (hwd t), ?_⟩
      have hC : |(y t).C| < A * Real.exp ((Λb + 1) * (t - a)) + 1 := by
        have hpos : 0 < A * Real.exp ((Λb + 1) * (t - a)) := by positivity
        rw [abs_of_pos (by linarith)]; linarith
      have := hshell t ht (y t).C hC
      linarith [le_abs_self ((y t).Φ + (d.Λ t * (y t).C + d.ηadd t))]
  have hlo : ∀ t ∈ Icc a c, -(y t).C - A * Real.exp ((Λb + 1) * (t - a)) ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ -((y s).Φ + (d.Λ s * (y s).C + d.ηadd s))
        - A * (Real.exp ((Λb + 1) * (s - a)) * ((Λb + 1) * 1)))
      one_pos (hCc.neg.sub hwc) ?_ ?_
    · have h0 : (y a).C = x₀.C := hyS 0
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, h0]
      have h1 := neg_abs_le x₀.C
      have h2 : |x₀.C| ≤ N := hx₀ 0
      change -x₀.C - (N + ΦB + Λb + ηb + 1) ≤ 0
      linarith only [h1, h2, hΦB0, hΛb0, hηb0]
    · intro t ht hP hP1
      refine ⟨(hCd t ht).neg.sub (hwd t), ?_⟩
      have hC : |(y t).C| < A * Real.exp ((Λb + 1) * (t - a)) + 1 := by
        have hpos : 0 < A * Real.exp ((Λb + 1) * (t - a)) := by positivity
        rw [abs_of_neg (by linarith)]; linarith
      have := hshell t ht (y t).C hC
      linarith [neg_abs_le ((y t).Φ + (d.Λ t * (y t).C + d.ηadd t))]
  have hCB : ∀ t ∈ Icc a c, |(y t).C| ≤ CB := by
    intro t ht
    have h1 := hup t ht
    have h2 := hlo t ht
    have hexp : Real.exp ((Λb + 1) * (t - a)) ≤ Real.exp ((Λb + 1) * Dhi) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith))
    have h3 : A * Real.exp ((Λb + 1) * (t - a)) ≤ CB := mul_le_mul_of_nonneg_left hexp hApos.le
    rw [abs_le]; constructor <;> linarith
  have hκ0 : 0 ≤ κ := by
    change 0 ≤ E * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ * CB + 4 * σv * Dhi / 27))
    have : 0 ≤ 4 * σv * Dhi / 27 := by nlinarith [hD.le.trans hDhi]
    positivity
  have hcoef : ∀ t ∈ Ioo a c, |(1 + d.ε₂ t) * (1 / feedDen ψ₀ (y t).C)
      + (1 + d.ε₃ t) * ((y t).C * (1 - flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)| ≤ κ := fun t ht ↦
    flatOverTilt_endState_continuous_coef_aux hψ hτ0 hσ hD hDhi hE0 (hIoo t ht).2.1
      (hIoo t ht).2.2 (hE t (hIoo t ht).1).2.1 (hE t (hIoo t ht).1).2.2.1 (hCB t ⟨ht.1.le, ht.2.le⟩)
  have hEB : ∀ t ∈ Icc a c, (y t).Θ ^ 2 + (y t).V ^ 2 ≤ EB := by
    intro t ht
    have h2 := sq_add_sq_le_mul_exp_of_hasDerivAt (Θ := fun s ↦ (y s).Θ) (V := fun s ↦ (y s).V)
      hac hΘc hVc (fun t ht ↦ (hΘd t ht).congr_deriv (by ring))
      (fun t ht ↦ (hVd t ht).congr_deriv (by ring)) hcoef t ht
    have h0Θ : (y a).Θ = x₀.Θ := hyS 2
    have h0V : (y a).V = x₀.V := hyS 3
    simp only [h0Θ, h0V] at h2
    have h3 : Real.exp (κ * (t - a)) ≤ Real.exp (κ * Dhi) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hκ0)
    have hE0' : x₀.Θ ^ 2 + x₀.V ^ 2 ≤ 2 * N ^ 2 := by
      have h1 := abs_le.mp (hx₀ 2); have h2 := abs_le.mp (hx₀ 3)
      have : x₀.Θ ^ 2 ≤ N ^ 2 := by
        change (x₀ 2) ^ 2 ≤ N ^ 2; nlinarith
      have : x₀.V ^ 2 ≤ N ^ 2 := by
        change (x₀ 3) ^ 2 ≤ N ^ 2; nlinarith
      linarith
    calc _ ≤ (x₀.Θ ^ 2 + x₀.V ^ 2) * Real.exp (κ * (t - a)) := h2
      _ ≤ (2 * N ^ 2) * Real.exp (κ * Dhi) :=
          mul_le_mul hE0' h3 (Real.exp_pos _).le (by positivity)
      _ = EB := rfl
  have hm3 : MonotoneOn (fun s ↦ (y s).C + R₁ * (s - a)) (Icc a c) :=
    monotoneOn_of_hasDerivAt_nonneg (hCc.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun s hs ↦ (hCd s hs).add (((hasDerivAt_id s).sub_const a).const_mul R₁))
      (fun s hs ↦ by
        obtain ⟨htI, -, -⟩ := hIoo s hs
        have hΦs := (abs_le.mp (hΦB s ⟨hs.1.le, hs.2.le⟩)).1
        have hΛC : |d.Λ s * (y s).C| ≤ Λb * CB := by
          rw [abs_mul]
          exact mul_le_mul (hE s htI).2.2.2.1 (hCB s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _) hΛb0
        have h1 := (abs_le.mp hΛC).1
        have h2 := (abs_le.mp (hE s htI).2.2.2.2).1
        change 0 ≤ (y s).Φ + (d.Λ s * (y s).C + d.ηadd s) + (ΦB + Λb * CB + ηb) * 1
        linarith)
  intro t ht
  refine ⟨hΦB t ht, hCB t ht, hEB t ht, ?_⟩
  have h := hm3 (left_mem_Icc.mpr hac) ht ht.1
  have h0 : (y a).C = x₀.C := hyS 0
  simp only [sub_self, mul_zero, add_zero, h0] at h
  linarith

/-- A state whose four coordinates are at most `B` in absolute value has norm at most `B`. -/
theorem flatOverTilt_endState_continuous_norm4_aux {x : St} {B : ℝ} (hB : 0 ≤ B) (h0 : |x.C| ≤ B)
    (h1 : |x.Φ| ≤ B) (h2 : |x.Θ| ≤ B) (h3 : |x.V| ≤ B) : ‖x‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3]

/-- Uniqueness for the dressed window field. Two solutions on `[a', c']` inside the window that
agree at `a'` agree on the whole interval, if both stay in norm at most `M` with denominator at
least `m > 0`. -/
theorem flatOverTilt_endState_continuous_uniq_aux {ψ₀ σv D sv a' c' M m E Λb ηb : ℝ} {d : Dressing}
    {f g : ℝ → St} (hψ : 0 < ψ₀) (hψ' : ψ₀ < π / 2) (hσ : 0 ≤ σv) (hD : 0 < D)
    (ha' : sv ≤ a') (hc' : c' ≤ sv + D) (hm : 0 < m)
    (hE : ∀ s ∈ Icc sv (sv + D), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb)
    (hfc : ContinuousOn f (Icc a' c')) (hgc : ContinuousOn g (Icc a' c'))
    (hfd : ∀ t ∈ Ioo a' c', HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t)
    (hgd : ∀ t ∈ Ioo a' c', HasDerivAt g (flatOverTiltField ψ₀ σv D sv d t (g t)) t)
    (hfS : ∀ t ∈ Ioo a' c', ‖f t‖ ≤ M ∧
          m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (f t).C - 1) (f t).C)
    (hgS : ∀ t ∈ Ioo a' c', ‖g t‖ ≤ M ∧
          m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (g t).C - 1) (g t).C)
    (h0 : f a' = g a') : EqOn f g (Icc a' c') := by
  obtain hM | hM := lt_or_ge M 0
  · intro t ht
    obtain rfl | hat := ht.1.eq_or_lt
    · exact h0
    · have hmid : (a' + t) / 2 ∈ Ioo a' c' := ⟨by linarith, by linarith [ht.2]⟩
      exact absurd ((norm_nonneg _).trans (hfS _ hmid).1) (not_le.2 hM)
  have hlip := flatOverTiltField_lipschitzOn ψ₀ σv D sv d hψ hψ' hσ hD
  exact BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t x ↦
      flatOverTiltField ψ₀ σv D sv d t x)
    (s := fun t ↦ {x : St | ‖x‖ ≤ M ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C})
    (fun t ht ↦ (hlip t ⟨by linarith [ht.1], by linarith [ht.2]⟩ M m E Λb ηb hM hm
      (hE t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
        (hE t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1
      (hE t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.1
        (hE t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2.1
      (hE t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2.2 _ (fun x hx ↦ hx)).1)
    hfc hgc hfd hgd hfS hgS h0

/-- Local existence just after the crossing. Given a priori bounds on `[sv, sv + δ₁]` in which `C`
falls at rate at most `R₁`, with `R₁ δ₁ ≤ C(sv) / 2`, some window solution from `xv` exists on
`[sv, sv + δ₁]`. It is bounded in norm by `ΦB + CB + √EB` and keeps `C ≥ C(sv) / 2`, so its
denominator stays away from zero. -/
private theorem flatOverTilt_endState_continuous_phase1_aux {ψ₀ σv D sv E Λb ηb δ₁ ΦB CB EB R₁ : ℝ}
    {d : Dressing} {xv : St} (hd : d.IsC1) (hψ : 0 < ψ₀) (hψ' : ψ₀ < π / 2) (hσ : 0 ≤ σv)
    (hD : 0 < D) (hC : 0 < xv.C)
    (hE : ∀ s ∈ Icc sv (sv + D), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb) (hE0 : 0 ≤ E) (hΛb0 : 0 ≤ Λb) (hηb0 : 0 ≤ ηb)
    (hδ₁ : 0 < δ₁) (hδ₁D : δ₁ ≤ D) (hΦB : 0 ≤ ΦB) (hCB : 0 ≤ CB) (hR₁ : 0 ≤ R₁)
    (hδR : R₁ * δ₁ ≤ xv.C / 2)
    (hAP : ∀ c ∈ Icc sv (sv + δ₁), ∀ f : ℝ → St, f sv = xv → ContinuousOn f (Icc sv c) →
      (∀ t ∈ Ioo sv c, HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t) →
      ∀ t ∈ Icc sv c, |(f t).Φ| ≤ ΦB ∧ |(f t).C| ≤ CB ∧ (f t).Θ ^ 2 + (f t).V ^ 2 ≤ EB ∧
        xv.C - R₁ * (t - sv) ≤ (f t).C) :
    ∃ y : ℝ → St, y sv = xv ∧ ContinuousOn y (Icc sv (sv + δ₁)) ∧
      (∀ t ∈ Ioo sv (sv + δ₁), HasDerivAt y (flatOverTiltField ψ₀ σv D sv d t (y t)) t) ∧
      ∀ t ∈ Icc sv (sv + δ₁), ‖y t‖ ≤ ΦB + CB + Real.sqrt EB ∧ xv.C / 2 ≤ (y t).C := by
  obtain ⟨habsC, hcont, hlip⟩ := flatOverTiltField_lipschitz ψ₀ σv D sv d hd hψ hψ' hσ hD
  set M₁ := ΦB + CB + Real.sqrt EB
  have hsq : 0 ≤ Real.sqrt EB := Real.sqrt_nonneg _
  have hM₁0 : 0 ≤ M₁ := by positivity
  set S₀ : Set St := {x | ‖x‖ ≤ M₁ ∧ xv.C / 2 ≤ x.C}
  set S : Set St := {x | ‖x‖ ≤ M₁ + 1 ∧ xv.C / 4 ≤ x.C}
  set R := min 1 (xv.C / 4)
  have hRpos : 0 < R := lt_min one_pos (by linarith)
  have hmargin : ∀ x ∈ S₀, Metric.closedBall x R ⊆ S := by
    intro x hx z hz
    rw [Metric.mem_closedBall] at hz
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨?_, ?_⟩
    · calc ‖z‖ = ‖x + (z - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
        _ = ‖x‖ + dist z x := by rw [dist_eq_norm]
        _ ≤ M₁ + 1 := add_le_add hx1 (hz.trans (min_le_left _ _))
    · have : |z 0 - x 0| ≤ dist z x := dist_le_pi_dist z x 0
      have hR1 : R ≤ xv.C / 4 := min_le_right _ _
      have h := abs_le.mp (this.trans hz)
      change xv.C / 4 ≤ z 0
      have hx0 : xv.C / 2 ≤ x 0 := hx2
      linarith [h.1]
  have hSden : ∀ t, ∀ x ∈ S, ‖x‖ ≤ M₁ + 1 ∧
      xv.C / 4 ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C := by
    intro t x hx
    refine ⟨hx.1, le_trans ?_ (habsC _ x.C)⟩
    have : xv.C / 4 ≤ x.C := hx.2
    exact this.trans (le_abs_self _)
  have hsub : Icc sv (sv + δ₁) ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl (by linarith)
  have hL0 : 0 ≤ ((M₁ + 1) + Λb * (M₁ + 1) + ηb) + E / ψ₀ + E * (M₁ + 1) / ψ₀ ^ 2
      + E * (2 + tan ψ₀ / ψ₀ * (M₁ + 1) + 4 * σv * D / 27) * (M₁ + 1) := by
    have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
      div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψ'.le) hψ.le
    positivity
  have hapr : ∀ c ∈ Icc sv (sv + δ₁), ∀ f : ℝ → St, f sv = xv → ContinuousOn f (Icc sv c) →
      (∀ t ∈ Ioo sv c, HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t) →
      ∀ t ∈ Icc sv c, f t ∈ S₀ := by
    intro c hc f hf0 hfc hfd t ht
    obtain ⟨h1, h2, h3, h4⟩ := hAP c hc f hf0 hfc hfd t ht
    refine ⟨?_, ?_⟩
    · have hΘ : |(f t).Θ| ≤ Real.sqrt EB := Real.abs_le_sqrt (by nlinarith [sq_nonneg (f t).V])
      have hV : |(f t).V| ≤ Real.sqrt EB := Real.abs_le_sqrt (by nlinarith [sq_nonneg (f t).Θ])
      exact flatOverTilt_endState_continuous_norm4_aux hM₁0 (by linarith) (by linarith)
        (by linarith) (by linarith)
    · have ht' : t - sv ≤ δ₁ := by linarith [ht.2, hc.2]
      have := mul_le_mul_of_nonneg_left ht' hR₁
      change xv.C / 2 ≤ (f t).C
      linarith
  obtain ⟨y, hy0, hyc, hyd, hyS⟩ := BoussinesqBlowup.Kit.ode_exists_global (E := St)
    (v := fun t x ↦ flatOverTiltField ψ₀ σv D sv d t x) (S := S) (S₀ := S₀)
    (L := Real.toNNReal (((M₁ + 1) + Λb * (M₁ + 1) + ηb) + E / ψ₀ + E * (M₁ + 1) / ψ₀ ^ 2
      + E * (2 + tan ψ₀ / ψ₀ * (M₁ + 1) + 4 * σv * D / 27) * (M₁ + 1)))
    (R := R) (a := sv) (b := sv + δ₁) (x₀ := xv) (by linarith) hRpos hmargin
    (fun t ht ↦ (hlip t (hsub ht) (M₁ + 1) (xv.C / 4) E Λb ηb (by linarith) (by linarith)
      (hE t (hsub ht)).1 (hE t (hsub ht)).2.1 (hE t (hsub ht)).2.2.1 (hE t (hsub ht)).2.2.2.1
      (hE t (hsub ht)).2.2.2.2 S (hSden t)).1)
    (fun x hx ↦ (hcont x sv (left_mem_Icc.mpr (by linarith)) (Or.inl (by grind))).mono hsub)
    (fun t ht x hx ↦ by
      rw [Real.coe_toNNReal _ hL0]
      exact (hlip t (hsub ht) (M₁ + 1) (xv.C / 4) E Λb ηb (by linarith) (by linarith)
        (hE t (hsub ht)).1 (hE t (hsub ht)).2.1 (hE t (hsub ht)).2.2.1 (hE t (hsub ht)).2.2.2.1
        (hE t (hsub ht)).2.2.2.2 S (hSden t)).2 x hx)
    hapr
  exact ⟨y, hy0, hyc, hyd, fun t ht ↦ hyS t ht⟩

/-- Existence on the rest of the window. From a state `x₁` at a time `a₂ > sv`, where the
denominator is at least `m₂ > 0` for every `C` on `[a₂, sv + D]`, some window solution exists up to
`sv + D`, bounded in norm by `ΦB + CB + √EB` given the a priori bounds. -/
private theorem flatOverTilt_endState_continuous_phase2_aux {ψ₀ σv D sv a₂ E Λb ηb m₂ ΦB CB EB : ℝ}
    {d : Dressing} {x₁ : St} (hd : d.IsC1) (hψ : 0 < ψ₀) (hψ' : ψ₀ < π / 2) (hσ : 0 ≤ σv)
    (hD : 0 < D) (ha₂ : sv < a₂) (ha₂' : a₂ ≤ sv + D)
    (hE : ∀ s ∈ Icc sv (sv + D), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb) (hE0 : 0 ≤ E) (hΛb0 : 0 ≤ Λb) (hηb0 : 0 ≤ ηb)
    (hm₂ : 0 < m₂) (hden : ∀ t ∈ Icc a₂ (sv + D), ∀ C, m₂ ≤
          otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) C - 1) C)
    (hΦB : 0 ≤ ΦB) (hCB : 0 ≤ CB)
    (hAP : ∀ c ∈ Icc a₂ (sv + D), ∀ f : ℝ → St, f a₂ = x₁ → ContinuousOn f (Icc a₂ c) →
      (∀ t ∈ Ioo a₂ c, HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t) →
      ∀ t ∈ Icc a₂ c, |(f t).Φ| ≤ ΦB ∧ |(f t).C| ≤ CB ∧ (f t).Θ ^ 2 + (f t).V ^ 2 ≤ EB) :
    ∃ y : ℝ → St, y a₂ = x₁ ∧ ContinuousOn y (Icc a₂ (sv + D)) ∧
      (∀ t ∈ Ioo a₂ (sv + D), HasDerivAt y (flatOverTiltField ψ₀ σv D sv d t (y t)) t) ∧
      ∀ t ∈ Icc a₂ (sv + D), ‖y t‖ ≤ ΦB + CB + Real.sqrt EB := by
  obtain ⟨_, hcont, hlip⟩ := flatOverTiltField_lipschitz ψ₀ σv D sv d hd hψ hψ' hσ hD
  set M := ΦB + CB + Real.sqrt EB
  have hsq : 0 ≤ Real.sqrt EB := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := by positivity
  set S₀ : Set St := {x | ‖x‖ ≤ M}
  set S : Set St := {x | ‖x‖ ≤ M + 1}
  have hmargin : ∀ x ∈ S₀, Metric.closedBall x 1 ⊆ S := by
    intro x hx z hz
    rw [Metric.mem_closedBall] at hz
    have hx1 : ‖x‖ ≤ M := hx
    calc ‖z‖ = ‖x + (z - x)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
      _ = ‖x‖ + dist z x := by rw [dist_eq_norm]
      _ ≤ M + 1 := add_le_add hx1 hz
  have hsub : Icc a₂ (sv + D) ⊆ Icc sv (sv + D) := Icc_subset_Icc ha₂.le le_rfl
  have hSden : ∀ t ∈ Icc a₂ (sv + D), ∀ x ∈ S,
      ‖x‖ ≤ M + 1 ∧ m₂ ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C :=
    fun t ht x hx ↦ ⟨hx, hden t ht x.C⟩
  have hL0 : 0 ≤ ((M + 1) + Λb * (M + 1) + ηb) + E / ψ₀ + E * (M + 1) / ψ₀ ^ 2
      + E * (2 + tan ψ₀ / ψ₀ * (M + 1) + 4 * σv * D / 27) * (M + 1) := by
    have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
      div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψ'.le) hψ.le
    positivity
  have hapr : ∀ c ∈ Icc a₂ (sv + D), ∀ f : ℝ → St, f a₂ = x₁ → ContinuousOn f (Icc a₂ c) →
      (∀ t ∈ Ioo a₂ c, HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t) →
      ∀ t ∈ Icc a₂ c, f t ∈ S₀ := by
    intro c hc f hf0 hfc hfd t ht
    obtain ⟨h1, h2, h3⟩ := hAP c hc f hf0 hfc hfd t ht
    have hΘ : |(f t).Θ| ≤ Real.sqrt EB := Real.abs_le_sqrt (by nlinarith [sq_nonneg (f t).V])
    have hV : |(f t).V| ≤ Real.sqrt EB := Real.abs_le_sqrt (by nlinarith [sq_nonneg (f t).Θ])
    exact flatOverTilt_endState_continuous_norm4_aux hM0 (by linarith) (by linarith)
      (by linarith) (by linarith)
  obtain ⟨y, hy0, hyc, hyd, hyS⟩ := BoussinesqBlowup.Kit.ode_exists_global (E := St)
    (v := fun t x ↦ flatOverTiltField ψ₀ σv D sv d t x) (S := S) (S₀ := S₀)
    (L := Real.toNNReal (((M + 1) + Λb * (M + 1) + ηb) + E / ψ₀ + E * (M + 1) / ψ₀ ^ 2
      + E * (2 + tan ψ₀ / ψ₀ * (M + 1) + 4 * σv * D / 27) * (M + 1)))
    (R := 1) (a := a₂) (b := sv + D) (x₀ := x₁) ha₂' one_pos hmargin
    (fun t ht ↦ (hlip t (hsub ht) (M + 1) m₂ E Λb ηb (by linarith) hm₂
      (hE t (hsub ht)).1 (hE t (hsub ht)).2.1 (hE t (hsub ht)).2.2.1 (hE t (hsub ht)).2.2.2.1
      (hE t (hsub ht)).2.2.2.2 S (hSden t ht)).1)
    (fun x _ ↦ hcont x a₂ ⟨ha₂.le, ha₂'⟩ (Or.inr ha₂))
    (fun t ht x hx ↦ by
      rw [Real.coe_toNNReal _ hL0]
      exact (hlip t (hsub ht) (M + 1) m₂ E Λb ηb (by linarith) hm₂
        (hE t (hsub ht)).1 (hE t (hsub ht)).2.1 (hE t (hsub ht)).2.2.1 (hE t (hsub ht)).2.2.2.1
        (hE t (hsub ht)).2.2.2.2 S (hSden t ht)).2 x hx)
    hapr
  exact ⟨y, hy0, hyc, hyd, fun t ht ↦ hyS t ht⟩

/-- Window trajectories exist for all hump lengths up to `Dhi`, with uniform bounds. Some `δ > 0`
and `Mtot` have the following property. For every `D ∈ (0, Dhi]` there is a window trajectory from
`xv` bounded in norm by `Mtot` with `C ≥ C(sv) / 2` on `[sv, sv + min δ D]`. -/
theorem flatOverTilt_endState_continuous_exists_aux {ψ₀ σv sv Dhi E Λb ηb : ℝ}
    {d : Dressing} {xv : St}
    (hd : d.IsC1) (hψ : 0 < ψ₀) (hψ' : ψ₀ < π / 2) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv)
    (hC : 0 < xv.C) (hDhi : 0 < Dhi)
    (hE : ∀ s ∈ Icc sv (sv + Dhi), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb) (hE0 : 0 ≤ E) (hΛb0 : 0 ≤ Λb) (hηb0 : 0 ≤ ηb) :
    ∃ δ > 0, ∃ Mtot : ℝ, ∀ D ∈ Ioc 0 Dhi, ∃ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧
      (∀ s ∈ Icc sv (sv + D), ‖y s‖ ≤ Mtot) ∧ ∀ s ∈ Icc sv (sv + min δ D), xv.C / 2 ≤ (y s).C := by
  set ΦB₁ := ‖xv‖ + E / ψ₀ * Dhi
  set CB₁ := (‖xv‖ + ΦB₁ + Λb + ηb + 1) * Real.exp ((Λb + 1) * Dhi)
  set κ₁ := E * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ * CB₁ + 4 * σv * Dhi / 27))
  set EB₁ := 2 * ‖xv‖ ^ 2 * Real.exp (κ₁ * Dhi)
  set R₁ := ΦB₁ + Λb * CB₁ + ηb
  set M₁ := ΦB₁ + CB₁ + Real.sqrt EB₁
  have hΦB₁0 : 0 ≤ ΦB₁ := by positivity
  have hCB₁0 : 0 ≤ CB₁ := by positivity
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hM₁0 : 0 ≤ M₁ := by positivity
  set ΦB₂ := M₁ + E / ψ₀ * Dhi
  set CB₂ := (M₁ + ΦB₂ + Λb + ηb + 1) * Real.exp ((Λb + 1) * Dhi)
  set κ₂ := E * (1 / ψ₀ ^ 2 + (2 + tan ψ₀ / ψ₀ * CB₂ + 4 * σv * Dhi / 27))
  set EB₂ := 2 * M₁ ^ 2 * Real.exp (κ₂ * Dhi)
  set M₂ := ΦB₂ + CB₂ + Real.sqrt EB₂
  have hΦB₂0 : 0 ≤ ΦB₂ := by positivity
  have hCB₂0 : 0 ≤ CB₂ := by positivity
  have hM₂0 : 0 ≤ M₂ := by positivity
  set δ := xv.C / (2 * (R₁ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδR : R₁ * δ ≤ xv.C / 2 := by
    rw [hδ, show R₁ * (xv.C / (2 * (R₁ + 1))) = (R₁ / (R₁ + 1)) * (xv.C / 2) by field_simp]
    exact mul_le_of_le_one_left (by linarith) ((div_le_one (by linarith)).mpr (by linarith))
  refine ⟨δ, hδpos, M₁ + M₂, ?_⟩
  intro D hD
  obtain ⟨hD0, hDDhi⟩ := hD
  have hE' : ∀ s ∈ Icc sv (sv + D), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb := fun s hs ↦ hE s ⟨hs.1, by linarith [hs.2]⟩
  set δ₁ := min δ D
  have hδ₁pos : 0 < δ₁ := lt_min hδpos hD0
  have hδ₁D : δ₁ ≤ D := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have hAP1 : ∀ c ∈ Icc sv (sv + δ₁), ∀ f : ℝ → St, f sv = xv → ContinuousOn f (Icc sv c) →
      (∀ t ∈ Ioo sv c, HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t) →
      ∀ t ∈ Icc sv c, |(f t).Φ| ≤ ΦB₁ ∧ |(f t).C| ≤ CB₁ ∧ (f t).Θ ^ 2 + (f t).V ^ 2 ≤ EB₁ ∧
        xv.C - R₁ * (t - sv) ≤ (f t).C := fun c hc f hf0 hfc hfd ↦
    flatOverTilt_endState_continuous_apriori_aux (N := ‖xv‖) (Dhi := Dhi) hψ hτ0 hσ hD0 hDDhi le_rfl
      ⟨hc.1, by linarith [hc.2]⟩ hE hE0 hΛb0 hηb0 le_rfl hf0 hfc hfd
  obtain ⟨y₁, hy₁0, hy₁c, hy₁d, hy₁S⟩ :=
    flatOverTilt_endState_continuous_phase1_aux hd hψ hψ' hσ hD0 hC
    hE' hE0 hΛb0 hηb0 hδ₁pos hδ₁D hΦB₁0 hCB₁0 hR₁0
    ((mul_le_mul_of_nonneg_left hδ₁δ hR₁0).trans hδR) hAP1
  set a₂ := sv + δ₁ / 2 with ha₂
  have ha₂sv : sv < a₂ := by linarith
  have ha₂D : a₂ ≤ sv + D := by linarith
  have ha₂I : a₂ ∈ Icc sv (sv + δ₁) := ⟨by linarith, by linarith⟩
  have hx₁M : ‖y₁ a₂‖ ≤ M₁ := (hy₁S a₂ ha₂I).1
  set m₂ := ψ₀ * flatStep ((δ₁ / 2) / u0) / Real.sqrt (1 + ψ₀ ^ 2 * (tan ψ₀ / ψ₀) ^ 2)
  have hm₂pos : 0 < m₂ := by
    have h1 : 0 < flatStep ((δ₁ / 2) / u0) :=
      flatOverTiltField_lipschitz_step_pos_aux (div_pos (by linarith) (by unfold u0; norm_num))
    positivity
  have hden : ∀ t ∈ Icc a₂ (sv + D), ∀ C, m₂ ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) C - 1) C :=
    fun t ht C ↦ flatOverTilt_endState_continuous_dengen_aux hψ hτ0 hσ (by linarith)
      (by linarith [ht.1]) C
  have hAP2 : ∀ c ∈ Icc a₂ (sv + D), ∀ f : ℝ → St, f a₂ = y₁ a₂ → ContinuousOn f (Icc a₂ c) →
      (∀ t ∈ Ioo a₂ c, HasDerivAt f (flatOverTiltField ψ₀ σv D sv d t (f t)) t) →
      ∀ t ∈ Icc a₂ c, |(f t).Φ| ≤ ΦB₂ ∧ |(f t).C| ≤ CB₂ ∧ (f t).Θ ^ 2 + (f t).V ^ 2 ≤ EB₂ := by
    intro c hc f hf0 hfc hfd t ht
    obtain ⟨h1, h2, h3, -⟩ := flatOverTilt_endState_continuous_apriori_aux (N := M₁)
        (Dhi := Dhi) hψ hτ0
      hσ hD0 hDDhi ha₂sv.le hc hE hE0 hΛb0 hηb0 hx₁M hf0 hfc hfd t ht
    exact ⟨h1, h2, h3⟩
  obtain ⟨y₂, hy₂0, hy₂c, hy₂d, hy₂S⟩ :=
    flatOverTilt_endState_continuous_phase2_aux hd hψ hψ' hσ hD0
    ha₂sv ha₂D hE' hE0 hΛb0 hηb0 hm₂pos hden hΦB₂0 hCB₂0 hAP2
  have hagree : EqOn y₁ y₂ (Icc a₂ (sv + δ₁)) :=
    flatOverTilt_endState_continuous_uniq_aux (M := M₁ + M₂) hψ hψ' hσ hD0 ha₂sv.le (by linarith)
      hm₂pos hE' (hy₁c.mono (Icc_subset_Icc (by linarith) le_rfl))
      (hy₂c.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht ↦ hy₁d t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ hy₂d t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht ↦ ⟨(hy₁S t ⟨by linarith [ht.1], ht.2.le⟩).1.trans (by linarith),
        hden t ⟨ht.1.le, by linarith [ht.2]⟩ _⟩)
      (fun t ht ↦ ⟨(hy₂S t ⟨ht.1.le, by linarith [ht.2]⟩).trans (by linarith),
        hden t ⟨ht.1.le, by linarith [ht.2]⟩ _⟩)
      hy₂0.symm
  classical
  set y : ℝ → St := fun s ↦ if s ≤ sv + δ₁ then y₁ s else y₂ s with hy
  have hy_1 : EqOn y y₁ (Icc sv (sv + δ₁)) := fun s hs ↦ by simp only [hy, ite_eq_left hs.2]
  have hy_2 : EqOn y y₂ (Icc a₂ (sv + D)) := by
    intro s hs
    by_cases h : s ≤ sv + δ₁
    · simp only [hy, ite_eq_left h]; exact hagree ⟨hs.1, h⟩
    · simp only [hy, ite_eq_right h]
  refine ⟨y, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hy_1 (left_mem_Icc.mpr (by linarith)), hy₁0]
  · have hunion : Icc sv (sv + D) = Icc sv (sv + δ₁) ∪ Icc a₂ (sv + D) := by
      ext s; simp only [mem_Icc, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : s ≤ sv + δ₁
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨by push Not at h; linarith, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith, h2⟩
    rw [hunion]
    exact (hy₁c.congr hy_1).union_of_isClosed (hy₂c.congr hy_2) isClosed_Icc isClosed_Icc
  · intro t ht
    rcases lt_or_ge t (sv + δ₁) with h | h
    · have hev : y =ᶠ[nhds t] y₁ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 h) (fun s hs ↦ hy_1 ⟨hs.1.le, hs.2.le⟩)
      have := (hy₁d t ⟨ht.1, h⟩).congr_of_eventuallyEq hev
      rwa [← hy_1 ⟨ht.1.le, h.le⟩] at this
    · have hta₂ : a₂ < t := by linarith
      have hev : y =ᶠ[nhds t] y₂ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hta₂ ht.2) (fun s hs ↦ hy_2 ⟨hs.1.le, hs.2.le⟩)
      have := (hy₂d t ⟨hta₂, ht.2⟩).congr_of_eventuallyEq hev
      rwa [← hy_2 ⟨hta₂.le, ht.2.le⟩] at this
  · intro s hs
    by_cases h : s ≤ sv + δ₁
    · rw [hy_1 ⟨hs.1, h⟩]; exact (hy₁S s ⟨hs.1, h⟩).1.trans (by linarith)
    · push Not at h
      rw [hy_2 ⟨by linarith, hs.2⟩]; exact (hy₂S s ⟨by linarith, hs.2⟩).trans (by linarith)
  · intro s hs
    have hs' : s ∈ Icc sv (sv + δ₁) := ⟨hs.1, hs.2⟩
    rw [hy_1 hs']; exact (hy₁S s hs').2

/-- The smooth step is Lipschitz with constant `exp (-4) / flatZ`. -/
private theorem flatOverTilt_endState_continuous_stepLip_aux (a b : ℝ) :
    |flatStep a - flatStep b| ≤ Real.exp (-4) / flatZ * |a - b| := by
  have key : ∀ t : ℝ, ‖deriv flatStep t‖ ≤ Real.exp (-4) / flatZ := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (flatStep_monotone.2 t)]
    exact flatStep_deriv_le t
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := flatStep) (s := Set.univ)
    (fun t _ ↦ (flatStep_hasDerivAt_aux t).differentiableAt) (fun t _ ↦ key t) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- The cut-off hump is Lipschitz in the hump length. For `D, D' ∈ [Dlo, Dup]` and `u` at most both,
the two humps at `u` differ by at most
`σv Dup (2 Dup / Dlo ^ 2 + exp (-4) / flatZ / u0) |D - D'|`. -/
theorem flatOverTilt_endState_continuous_hump_aux {σv D D' u Dlo Dup : ℝ} (hσ : 0 ≤ σv)
    (hDlo : 0 < Dlo)
    (hD : Dlo ≤ D) (hD' : Dlo ≤ D') (hDu : D ≤ Dup) (hu0 : 0 ≤ u) (huD : u ≤ D)
    (huD' : u ≤ D') :
    |flatHump σv D u - flatHump σv D' u| ≤
      σv * Dup * (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0) * |D - D'| := by
  have hDpos : 0 < D := by linarith
  have hD'pos : 0 < D' := by linarith
  have hDup : 0 < Dup := by linarith
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hr : 0 ≤ 1 - u / D ∧ 1 - u / D ≤ 1 :=
    ⟨by rw [sub_nonneg, div_le_one hDpos]; exact huD, by linarith [div_nonneg hu0 hDpos.le]⟩
  have hr' : 0 ≤ 1 - u / D' ∧ 1 - u / D' ≤ 1 :=
    ⟨by rw [sub_nonneg, div_le_one hD'pos]; exact huD', by linarith [div_nonneg hu0 hD'pos.le]⟩
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have t1 : |(1 - u / D) ^ 2 - (1 - u / D') ^ 2| ≤ 2 * Dup / Dlo ^ 2 * |D - D'| := by
    have e : (1 - u / D) ^ 2 - (1 - u / D') ^ 2 =
        (u / D' - u / D) * ((1 - u / D) + (1 - u / D')) := by ring
    rw [e, abs_mul]
    have h2 : |(1 - u / D) + (1 - u / D')| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hr.1, hr'.1]
    have h3 : |u / D' - u / D| ≤ Dup / Dlo ^ 2 * |D - D'| := by
      rw [div_sub_div _ _ hD'pos.ne' hDpos.ne', abs_div, abs_of_pos (mul_pos hD'pos hDpos),
        show u * D - D' * u = u * (D - D') by ring, abs_mul, abs_of_nonneg hu0]
      rw [div_le_iff₀ (mul_pos hD'pos hDpos)]
      have hDD : Dlo ^ 2 ≤ D' * D := by nlinarith
      have : u * |D - D'| ≤ Dup * |D - D'| :=
        mul_le_mul_of_nonneg_right (huD.trans hDu) (abs_nonneg _)
      calc u * |D - D'| ≤ Dup * |D - D'| := this
        _ = Dup / Dlo ^ 2 * |D - D'| * Dlo ^ 2 := by field_simp
        _ ≤ Dup / Dlo ^ 2 * |D - D'| * (D' * D) := by
            apply mul_le_mul_of_nonneg_left hDD; positivity
    calc |u / D' - u / D| * |(1 - u / D) + (1 - u / D')| ≤ (Dup / Dlo ^ 2 * |D - D'|) * 2 :=
          mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have t2 : |flatStep ((u - D + u0) / u0) - flatStep ((u - D' + u0) / u0)| ≤
      Real.exp (-4) / flatZ / u0 * |D - D'| := by
    calc _ ≤ Real.exp (-4) / flatZ * |(u - D + u0) / u0 - (u - D' + u0) / u0| :=
          flatOverTilt_endState_continuous_stepLip_aux _ _
      _ = Real.exp (-4) / flatZ / u0 * |D - D'| := by
          rw [show (u - D + u0) / u0 - (u - D' + u0) / u0 = -((D - D') / u0) by field_simp; ring,
            abs_neg, abs_div, abs_of_pos hu0pos]
          field_simp
  unfold flatHump bProfile
  have e : σv * u * (1 - u / D) ^ 2 * (1 - flatStep ((u - D + u0) / u0))
      - σv * u * (1 - u / D') ^ 2 * (1 - flatStep ((u - D' + u0) / u0))
      = σv * u * (((1 - u / D) ^ 2 - (1 - u / D') ^ 2) * (1 - flatStep ((u - D + u0) / u0))
        + (1 - u / D') ^ 2 * (flatStep ((u - D' + u0) / u0) -
          flatStep ((u - D + u0) / u0))) := by ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hσ hu0)]
  have hin : |((1 - u / D) ^ 2 - (1 - u / D') ^ 2) * (1 - flatStep ((u - D + u0) / u0))
      + (1 - u / D') ^ 2 * (flatStep ((u - D' + u0) / u0) - flatStep ((u - D + u0) / u0))|
      ≤ (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0) * |D - D'| := by
    calc _ ≤ |((1 - u / D) ^ 2 - (1 - u / D') ^ 2) * (1 - flatStep ((u - D + u0) / u0))|
          + |(1 - u / D') ^ 2 * (flatStep ((u - D' + u0) / u0) - flatStep ((u - D + u0) / u0))| :=
          abs_add_le _ _
      _ ≤ 2 * Dup / Dlo ^ 2 * |D - D'| * 1 + 1 * (Real.exp (-4) / flatZ / u0 * |D - D'|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg
              (by linarith : (0 : ℝ) ≤ 1 - flatStep ((u - D + u0) / u0)),
            abs_of_nonneg (sq_nonneg (1 - u / D')), abs_sub_comm (flatStep ((u - D' + u0) / u0))]
          refine add_le_add (mul_le_mul t1 (by linarith) (by linarith) (by positivity))
            (mul_le_mul (by nlinarith [hr'.1, hr'.2]) t2 (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  calc σv * u * _ ≤ σv * Dup * ((2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0) * |D - D'|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (huD.trans hDu) hσ) hin (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The dressed window field is Lipschitz in the hump length. At a state with `‖x‖ ≤ M` and both
denominators at least `m > 0`, the fields for `D, D' ∈ [Dlo, Dup]` differ by at most an explicit
constant times `|D - D'|`. -/
theorem flatOverTilt_endState_continuous_fieldD_aux {ψ₀ σv D D' sv s M m E Dlo Dup : ℝ}
    {d : Dressing}
    {x : St} (hψ : 0 < ψ₀) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hDlo : 0 < Dlo) (hD : Dlo ≤ D)
    (hD' : Dlo ≤ D') (hDu : D ≤ Dup) (hDu' : D' ≤ Dup) (hM : 0 ≤ M) (hm : 0 < m)
    (hs : sv ≤ s) (hsD : s ≤ sv + D) (hsD' : s ≤ sv + D')
    (hE1 : |1 + d.ε₁ s| ≤ E) (hE3 : |1 + d.ε₃ s| ≤ E) (hx : ‖x‖ ≤ M)
    (hden : m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) x.C - 1) x.C)
    (hden' : m ≤ otDen ψ₀ (flatBeta ψ₀ σv D' (s - sv) x.C - 1) x.C) :
    ‖flatOverTiltField ψ₀ σv D sv d s x - flatOverTiltField ψ₀ σv D' sv d s x‖ ≤
      E * (2 / m + 2 / m * ψ₀ * (2 + tan ψ₀ / ψ₀ * M + 4 * σv * Dup / 27) * M + M)
        * (σv * Dup * (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)) * |D - D'| := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE1
  have hu0 : 0 ≤ s - sv := by linarith
  set Lb := σv * Dup * (2 * Dup / Dlo ^ 2 + Real.exp (-4) / flatZ / u0) with hLb
  have hDup : 0 < Dup := by linarith
  have hu0pos : (0 : ℝ) < u0 := by unfold u0; norm_num
  have hLb0 : 0 ≤ Lb := by
    have := flatZ_pos
    rw [hLb]; positivity
  set B := 2 + tan ψ₀ / ψ₀ * M + 4 * σv * Dup / 27 with hB
  set β := flatBeta ψ₀ σv D (s - sv) x.C with hβ
  set β' := flatBeta ψ₀ σv D' (s - sv) x.C with hβ'
  have hΔβ : |β - β'| ≤ Lb * |D - D'| := by
    obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux ((s - sv) / u0)
    have e : β - β' = (flatHump σv D (s - sv) - flatHump σv D' (s - sv)) *
        flatStep ((s - sv) / u0) := by
      rw [hβ, hβ']; unfold flatBeta; ring
    rw [e, abs_mul, abs_of_nonneg hH0]
    calc _ ≤ (Lb * |D - D'|) *
          1 := mul_le_mul (flatOverTilt_endState_continuous_hump_aux hσ hDlo hD hD'
          hDu hu0 (by linarith) (by linarith)) hH1 hH0 (by positivity)
      _ = _ := mul_one _
  have hC : |x.C| ≤ M := (norm_le_pi_norm x 0).trans hx
  have hΘ : |x.Θ| ≤ M := (norm_le_pi_norm x 2).trans hx
  have h1β' : |1 - β'| ≤ B := by
    have :=
      (flatOverTiltField_lipschitz_beta_aux hτ0 hσ (by linarith : (0 : ℝ) < D') hu0
          (by linarith) x.C x.C).2
    rw [← hβ'] at this
    calc |1 - β'| ≤ |(1 : ℝ)| + |β'| := abs_sub _ _
      _ ≤ 1 + (tan ψ₀ / ψ₀ * |x.C| + (1 + 4 * σv * D' / 27)) := by rw [abs_one]; linarith
      _ ≤ B := by
          rw [hB]
          have : tan ψ₀ / ψ₀ * |x.C| ≤ tan ψ₀ / ψ₀ * M := mul_le_mul_of_nonneg_left hC hτ0
          have : 4 * σv * D' / 27 ≤ 4 * σv * Dup / 27 := by nlinarith
          linarith
  obtain ⟨ex, -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β x.C
  obtain ⟨ex', -, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β' x.C
  rw [ex] at hden; rw [ex'] at hden'
  obtain ⟨u1, u2, u3, _⟩ := flatOverTiltField_lipschitz_unit_aux (p' := x.C)
      (q' := ψ₀ * β') hm hden hden'
  obtain ⟨-, -, u3', -⟩ := flatOverTiltField_lipschitz_unit_aux hm hden' hden'
  simp only [sub_self, abs_zero, zero_add] at u1 u2
  have hψΔ : |ψ₀ * β - ψ₀ * β'| ≤ ψ₀ * (Lb * |D - D'|) := by
    rw [← mul_sub, abs_mul, abs_of_pos hψ]; exact mul_le_mul_of_nonneg_left hΔβ hψ.le
  obtain ⟨f0, f1, f2, f3⟩ := flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d s x
  obtain ⟨g0, g1, g2, g3⟩ := flatOverTiltField_lipschitz_apply_aux ψ₀ σv D' sv d s x
  rw [← hβ] at f1 f3; rw [← hβ'] at g1 g3
  rw [ex] at f1 f3; rw [ex'] at g1 g3
  have hK0 : 0 ≤ E * (2 / m + 2 / m * ψ₀ * B * M + M) * Lb * |D - D'| := by positivity
  rw [pi_norm_le_iff_of_nonneg hK0]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta, Pi.sub_apply]; rw [f0, g0, sub_self, abs_zero]; exact hK0
  · simp only [Fin.mk_one, Pi.sub_apply]
    rw [f1, g1, ← mul_sub, abs_mul]
    have e : β / Real.sqrt (x.C ^ 2 + (ψ₀ * β) ^ 2) - β' / Real.sqrt (x.C ^ 2 + (ψ₀ * β') ^ 2)
        = (1 / ψ₀) * (ψ₀ * β / Real.sqrt (x.C ^ 2 + (ψ₀ * β) ^ 2)
          - ψ₀ * β' / Real.sqrt (x.C ^ 2 + (ψ₀ * β') ^ 2)) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ψ₀)]
    calc |1 + d.ε₁ s| * (1 / ψ₀ * _) ≤ E * (1 / ψ₀ * (2 / m * (ψ₀ * (Lb * |D - D'|)))) := by
          gcongr; exact u2.trans (by gcongr)
      _ = E * (2 / m) * Lb * |D - D'| := by field_simp
      _ ≤ _ := by
          have : E * (2 / m) ≤ E * (2 / m + 2 / m * ψ₀ * B * M + M) :=
            mul_le_mul_of_nonneg_left (by
              have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / m * ψ₀ * B) hM
              linarith) hE0
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hLb0)
              (abs_nonneg (D - D'))
          linarith
  · simp only [Fin.reduceFinMk, Pi.sub_apply]; rw [f2, g2, sub_self, abs_zero]; exact hK0
  · simp only [Fin.reduceFinMk, Pi.sub_apply]
    rw [f3, g3, ← mul_sub, abs_mul]
    set A₁ := x.C / Real.sqrt (x.C ^ 2 + (ψ₀ * β) ^ 2) with hA₁
    set A₂ := x.C / Real.sqrt (x.C ^ 2 + (ψ₀ * β') ^ 2) with hA₂
    have e : x.C * (1 - β) / Real.sqrt (x.C ^ 2 + (ψ₀ * β) ^ 2) * x.Θ
        - x.C * (1 - β') / Real.sqrt (x.C ^ 2 + (ψ₀ * β') ^ 2) * x.Θ
        = (A₁ - A₂) * (1 - β') * x.Θ + A₁ * (β' - β) * x.Θ := by rw [hA₁, hA₂]; ring
    rw [e]
    have t1 : |(A₁ - A₂) * (1 - β') * x.Θ| ≤ (2 / m * (ψ₀ * (Lb * |D - D'|))) * B * M := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (u1.trans (by gcongr)) h1β' (abs_nonneg _) (by positivity)) hΘ
        (abs_nonneg _) (by positivity)
    have t2 : |A₁ * (β' - β) * x.Θ| ≤ 1 * (Lb * |D - D'|) * M := by
      rw [abs_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul (mul_le_mul u3 hΔβ (abs_nonneg _) zero_le_one) hΘ (abs_nonneg _)
          (by positivity)
    calc |1 + d.ε₃ s| * _ ≤ E * ((2 / m * (ψ₀ * (Lb * |D - D'|))) * B * M +
          1 * (Lb * |D - D'|) * M) :=
          mul_le_mul hE3 ((abs_add_le _ _).trans (add_le_add t1 t2)) (abs_nonneg _) hE0
      _ = E * (2 / m * ψ₀ * B * M + M) * Lb * |D - D'| := by ring
      _ ≤ _ := by
          have : E * (2 / m * ψ₀ * B * M + M) ≤ E * (2 / m + 2 / m * ψ₀ * B * M + M) :=
            mul_le_mul_of_nonneg_left (by linarith [(by positivity : (0 : ℝ) ≤ 2 / m)]) hE0
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hLb0)
              (abs_nonneg (D - D'))
          linarith

end ReducedSystem
end BoussinesqBlowup
