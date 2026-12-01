/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.InstanceFacts
import CAS.CEGA
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.14 (R0), the recovered angles and lengths of the steer

`SteerReductionAnglesStatement.proof` proves `SteerReductionAnglesStatement`: under the hypotheses
of Lemma 4.14 and the narrow steer bootstrap `bootBS_rec`, at every time of the steer of a later
stage `m` the polar angles `|φ_m|` and `|φ_{m-1}|` stay below `(1 + kPhiSteer εs)` times multiples
of `ϖ_m`, the relative tilt stays in `(0, (1 + kVarthetaHi εs) s_m]`, the vertical component of
`ζ_m` stays above `1 - kZeta2 εs` and `log |ζ_m|` stays in
`[-kRhoSteer εs, log(3/2) + kRhoSteer εs]`.

The helpers in the namespace `SteerReductionAnglesStatement` are elementary inequalities for `log`,
`arcsin` and `1/x`, the scalar bounds that turn the bands of `χ`, `κ` and the steer prescription
into the four clauses, the schedule facts read at stage `m`, and the chart facts of the newest two
layers along the kick family.
-/

public section

noncomputable section

open Set Real
open BoussinesqBlowup

namespace AffineCore
namespace StageAnalysis

namespace SteerReductionAnglesStatement

/-- For `1/4 ≤ x ≤ 1`, `4 (x - 1) ≤ log x`. -/
private theorem log_ge {x : ℝ} (hx : 1 / 4 ≤ x) (h1 : x ≤ 1) :
    4 * (x - 1) ≤ Real.log x := by
  cas

/-- For `x ≥ 1/4` with `x ≥ 1 - a` and `a ≥ 0`, `log x ≥ -4a`. -/
private theorem log_ge' {x a : ℝ} (hx : 1 / 4 ≤ x) (ha : 0 ≤ a) (hxa : 1 - a ≤ x) :
    -(4 * a) ≤ Real.log x := by
  rcases le_or_gt x 1 with h1 | h1
  · have := log_ge hx h1; linarith
  · have := Real.log_nonneg h1.le; linarith

/-- For `0 < x ≤ c + b` with `c > 0` and `b ≥ 0`, `log x ≤ log c + b/c`. -/
private theorem log_le {x b c : ℝ} (hx : 0 < x) (hc : 0 < c) (hb : 0 ≤ b)
    (hxb : x ≤ c + b) :
    Real.log x ≤ Real.log c + b / c := by
  have h1 : Real.log x ≤ Real.log (c + b) := Real.log_le_log hx hxb
  have h2 : Real.log (c + b) = Real.log c + Real.log (1 + b / c) := by
    rw [← Real.log_mul hc.ne' (by positivity)]; congr 1; field_simp
  have h3 : Real.log (1 + b / c) ≤ b / c := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + b / c by positivity); linarith
  linarith

/-- For `y ≥ 0`, `arcsin y ≤ 2y`, from Jordan's inequality `(2/π) x ≤ sin x` on `[0, π/2]`. -/
private theorem arcsin_le_two_mul {y : ℝ} (hy : 0 ≤ y) : Real.arcsin y ≤ 2 * y := by
  have hx0 : 0 ≤ Real.arcsin y := Real.arcsin_nonneg.2 hy
  have hx1 : Real.arcsin y ≤ π / 2 := Real.arcsin_le_pi_div_two y
  have hj := Real.mul_le_sin hx0 hx1
  rcases le_or_gt y 1 with h1 | h1
  · rw [Real.sin_arcsin (by linarith) h1] at hj
    have hπ : 2 / π * Real.arcsin y ≤ y := hj
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hπ
    nlinarith [Real.pi_le_four, hx0]
  · have := Real.arcsin_le_pi_div_two y
    nlinarith [Real.pi_le_four]

/-- For every real `y`, `|arcsin y| ≤ 2 |y|`. -/
private theorem abs_arcsin_le_two_mul (y : ℝ) : |Real.arcsin y| ≤ 2 * |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg (Real.arcsin_nonneg.2 hy), abs_of_nonneg hy]
    exact arcsin_le_two_mul hy
  · rw [abs_of_neg (Real.arcsin_lt_zero.2 hy), abs_of_neg hy, ← Real.arcsin_neg]
    exact arcsin_le_two_mul (by linarith)

/-- For `0 ≤ y ≤ 3/4`, `arcsin y ≤ y (1 + y²)`, from `x ≤ tan x` and
`tan (arcsin y) = y / √(1 - y²)`. -/
private theorem arcsin_le_cubic {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 3 / 4) :
    Real.arcsin y ≤ y * (1 + y ^ 2) := by
  have hx0 : 0 ≤ Real.arcsin y := Real.arcsin_nonneg.2 hy
  have hlt : Real.arcsin y < π / 2 := by cega
  have h1 : Real.arcsin y ≤ Real.tan (Real.arcsin y) := Real.le_tan hx0 hlt
  rw [Real.tan_arcsin] at h1
  have hs : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h2 : y / Real.sqrt (1 - y ^ 2) ≤ y * (1 + y ^ 2) := by
    rw [div_le_iff₀ hs]
    have h3 : 1 ≤ (1 + y ^ 2) * Real.sqrt (1 - y ^ 2) := by
      have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
      have hu : y ^ 2 ≤ 9 / 16 := by nlinarith
      have h4 : 1 ≤ ((1 + y ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        have e1 := mul_nonneg hu0 (sub_nonneg.2 hu)
        have e2 := mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu)
        nlinarith
      have h5 : 0 ≤ (1 + y ^ 2) * Real.sqrt (1 - y ^ 2) := by positivity
      nlinarith
    nlinarith
  linarith

/-- For `|y| ≤ 3/4`, `|arcsin y| ≤ |y| (1 + y²)`. -/
private theorem abs_arcsin_le_cubic {y : ℝ} (hy : |y| ≤ 3 / 4) :
    |Real.arcsin y| ≤ |y| * (1 + y ^ 2) := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg (Real.arcsin_nonneg.2 h), abs_of_nonneg h]
    exact arcsin_le_cubic h (by rwa [abs_of_nonneg h] at hy)
  · rw [abs_of_neg (Real.arcsin_lt_zero.2 h), abs_of_neg h, ← Real.arcsin_neg]
    have := arcsin_le_cubic (y := -y) (by linarith) (by rwa [abs_of_neg h] at hy)
    simpa using this

/-- For `x ≥ 1/4` with `x ≥ 1 - a` and `a ≥ 0`, `1/x ≤ 1 + 6a`. -/
private theorem inv_le {x a : ℝ} (hx : 1 / 4 ≤ x) (ha : 0 ≤ a) (hxa : 1 - a ≤ x) :
    x⁻¹ ≤ 1 + 6 * a := by
  have hx0 : 0 < x := by linarith
  rw [inv_le_iff_one_le_mul₀' hx0]
  rcases le_or_gt a (1 / 2) with _ | h
  · nlinarith
  · nlinarith

/-- The arithmetic `A + 2 (3/2 (1 + c))² ≤ A + 5 (1 + c)²` behind the domination of `kZeta2`. -/
private theorem zeta2_const (A c : ℝ) :
    A + 2 * (3 / 2 * (1 + c)) ^ 2 ≤ A + 5 * (1 + c) ^ 2 := by nlinarith

/-- For `c ≠ 0`, `(4Kc + 6)/c = 4K + 6/c`. -/
private theorem K0_div (K c : ℝ) (hc : c ≠ 0) : (4 * K * c + 6) / c = 4 * K + 6 / c := by
  grind

/-- Floor of the covector length in the steer. If `χ₁ ≥ 1 - K₁ ε` with `K₁ ε ≤ 1/2`, and `χ` is at
least `χ₁/2` and `(1 - 2 Kχ ε) χ₁`, then `χ ≥ 1/4` and `χ ≥ 1 - (2 Kχ + K₁) ε`. -/
private theorem chi_floor {χ χ₁ Kχ K₁ ε : ℝ} (hε : 0 ≤ ε) (hKχ : 0 ≤ Kχ) (hK₁ : 0 ≤ K₁)
    (h1 : K₁ * ε ≤ 1 / 2) (hχ₁ : 1 - K₁ * ε ≤ χ₁) (hhalf : χ₁ / 2 ≤ χ)
    (hrec : (1 - 2 * Kχ * ε) * χ₁ ≤ χ) :
    1 / 4 ≤ χ ∧ 1 - (2 * Kχ + K₁) * ε ≤ χ := by
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt (2 * Kχ * ε) 1 with h | h
  · have h2 : (1 - 2 * Kχ * ε) * (1 - K₁ * ε) ≤ (1 - 2 * Kχ * ε) * χ₁ :=
      mul_le_mul_of_nonneg_left hχ₁ (by linarith)
    have h3 : 1 - (2 * Kχ + K₁) * ε ≤ (1 - 2 * Kχ * ε) * (1 - K₁ * ε) := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hKχ hε))
          (mul_nonneg hK₁ hε)
      nlinarith
    linarith
  · nlinarith

/-- Ceiling of the covector length in the steer: from `χ₁ ≤ 1 + K₁ ε`, `Kχ ε ≤ 1/2` and
`χ ≤ (3/2 + 2 Kχ ε) χ₁`, `χ ≤ 3/2 + (2 Kχ + 5/2 K₁) ε`. -/
private theorem chi_ceiling {χ χ₁ Kχ K₁ ε : ℝ} (hε : 0 ≤ ε) (hKχ : 0 ≤ Kχ) (hK₁ : 0 ≤ K₁)
    (hχe : Kχ * ε ≤ 1 / 2) (hχ₁ : χ₁ ≤ 1 + K₁ * ε) (hrec : χ ≤ (3 / 2 + 2 * Kχ * ε) * χ₁) :
    χ ≤ 3 / 2 + (2 * Kχ + 5 / 2 * K₁) * ε := by
  have : (3 / 2 + 2 * Kχ * ε) * χ₁ ≤ (3 / 2 + 2 * Kχ * ε) * (1 + K₁ * ε) :=
    mul_le_mul_of_nonneg_left hχ₁ (by positivity)
  nlinarith [mul_nonneg hKχ hε, mul_nonneg hK₁ hε]

/-- The length clause of R0 in scalar form. Under the bands of `χ₁` and `χ` used by `chi_floor` and
`chi_ceiling`, `log χ` lies in `[-(8 Kχ + 4 K₁) ε, log(3/2) + (8 Kχ + 4 K₁) ε]`. -/
private theorem rho_bounds {χ χ₁ Kχ K₁ ε : ℝ} (hε : 0 ≤ ε) (hKχ : 0 ≤ Kχ) (hK₁ : 0 ≤ K₁)
    (hχe : Kχ * ε ≤ 1 / 2) (h1 : K₁ * ε ≤ 1 / 2) (hχ₁lo : 1 - K₁ * ε ≤ χ₁) (hχ₁hi : χ₁ ≤ 1 + K₁ * ε)
    (hhalf : χ₁ / 2 ≤ χ) (hreclo : (1 - 2 * Kχ * ε) * χ₁ ≤ χ)
    (hrechi : χ ≤ (3 / 2 + 2 * Kχ * ε) * χ₁) :
    -((8 * Kχ + 4 * K₁) * ε) ≤ Real.log χ ∧
    Real.log χ ≤ Real.log (3 / 2) + (8 * Kχ + 4 * K₁) * ε := by
  obtain ⟨hq, hfl⟩ := chi_floor hε hKχ hK₁ h1 hχ₁lo hhalf hreclo
  have hce := chi_ceiling hε hKχ hK₁ hχe hχ₁hi hrechi
  constructor
  · have := log_ge' (a := (2 * Kχ + K₁) * ε) hq (by positivity) hfl
    nlinarith [mul_nonneg hKχ hε, mul_nonneg hK₁ hε]
  · have := log_le (b := (2 * Kχ + 5 / 2 * K₁) * ε) (c := 3 / 2) (by linarith)
      (by norm_num) (by positivity) hce
    have hb : (2 * Kχ + 5 / 2 * K₁) * ε / (3 / 2) ≤ (8 * Kχ + 4 * K₁) * ε := by nlinarith
    linarith

/-- The vertical component clause of R0 in scalar form. If `z ≥ 0` and `z² + Z² = χ²` with
`|Z| ≤ Bε`, `χ ≥ 1/4`, `χ ≥ 1 - Aε` and `ε ≤ 1/2`, then `z ≥ 1 - (A + 2B²) ε`. -/
private theorem zeta2_lower {z Z χ A B ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2)
    (hq : 1 / 4 ≤ χ) (hfl : 1 - A * ε ≤ χ) (hz : 0 ≤ z) (hsq : z ^ 2 + Z ^ 2 = χ ^ 2)
    (hZ : |Z| ≤ B * ε) : 1 - (A + 2 * B ^ 2) * ε ≤ z := by
  have hχ0 : 0 < χ := by linarith
  have hZ2 : Z ^ 2 ≤ (B * ε) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
  have h1 : χ - Z ^ 2 / χ ≤ z := by
    rcases le_or_gt (χ - Z ^ 2 / χ) 0 with h | h
    · linarith
    · have h2 : (χ - Z ^ 2 / χ) ^ 2 ≤ z ^ 2 := by
        have e1 : (χ - Z ^ 2 / χ) ^ 2 = χ ^ 2 - 2 * Z ^ 2 + Z ^ 4 / χ ^ 2 := by field_simp; ring
        have h3 : Z ^ 4 / χ ^ 2 ≤ Z ^ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      exact (sq_le_sq₀ h.le hz).1 h2
  have h4 : Z ^ 2 / χ ≤ 4 * Z ^ 2 := by
    rw [div_le_iff₀ hχ0]; nlinarith
  nlinarith [mul_nonneg (sq_nonneg B) hε]

/-- From `χ ≥ χ₁/2` and `χ ≥ (1 - 2 Kχ ε) χ₁` with `χ₁ > 0`, the ratio `χ₁/χ` is at most
`1 + 4 Kχ ε`. -/
private theorem ratio_le {χ χ₁ Kχ ε : ℝ} (hε : 0 ≤ ε) (hKχ : 0 ≤ Kχ) (hχ₁ : 0 < χ₁)
    (hhalf : χ₁ / 2 ≤ χ) (hrec : (1 - 2 * Kχ * ε) * χ₁ ≤ χ) : χ₁ / χ ≤ 1 + 4 * Kχ * ε := by
  have hχ0 : 0 < χ := by linarith
  rw [div_le_iff₀ hχ0]
  rcases le_or_gt (2 * Kχ * ε) (1 / 2) with _ | h
  · nlinarith [mul_nonneg hKχ hε]
  · nlinarith

/-- The tilt clause of R0 in scalar form. If `sin ϑ = κ/χ` with `0 < κ ≤ sin s`, `0 ≤ ϑ ≤ ε ≤ 1/2`,
`χ ≥ 1/4` and `χ ≥ 1 - Aε`, then `0 < ϑ ≤ (1 + (8A + 1) ε) s`. -/
private theorem vartheta_bounds {ϑ κ χ s A ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hA : 0 ≤ A) (hq : 1 / 4 ≤ χ) (hfl : 1 - A * ε ≤ χ) (hκ : 0 < κ) (hκs : κ ≤ Real.sin s)
    (hs : 0 ≤ s) (hsin : Real.sin ϑ = κ / χ) (hϑ0 : 0 ≤ ϑ) (hϑε : ϑ ≤ ε) :
    0 < ϑ ∧ ϑ ≤ (1 + (8 * A + 1) * ε) * s := by
  have hε : 0 ≤ ε := by linarith
  have hχ0 : 0 < χ := by linarith
  have hsinpos : 0 < Real.sin ϑ := by rw [hsin]; positivity
  have hϑpos : 0 < ϑ := by
    rcases hϑ0.eq_or_lt with h | h
    · rw [← h, Real.sin_zero] at hsinpos; exact absurd hsinpos (lt_irrefl 0)
    · exact h
  refine ⟨hϑpos, ?_⟩
  have hlt : ϑ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : ϑ ≤ Real.tan ϑ := Real.le_tan hϑ0 hlt
  have hcos : 1 - ϑ ^ 2 / 2 ≤ Real.cos ϑ := Real.one_sub_sq_div_two_le_cos
  have hcos' : 7 / 8 ≤ Real.cos ϑ := by nlinarith
  have hinv := inv_le (a := A * ε) hq (mul_nonneg hA hε) hfl
  have hsinle : Real.sin ϑ ≤ Real.sin s * (1 + 6 * (A * ε)) := by
    rw [hsin, div_eq_mul_inv]
    exact mul_le_mul hκs hinv (inv_nonneg.2 hχ0.le) (hκ.le.trans hκs)
  have hss : Real.sin s ≤ s := Real.sin_le hs
  have htan' : Real.tan ϑ * Real.cos ϑ = Real.sin ϑ := Real.tan_mul_cos (by linarith)
  have h1 : ϑ * Real.cos ϑ ≤ s * (1 + 6 * (A * ε)) := by
    have : ϑ * Real.cos ϑ ≤ Real.tan ϑ * Real.cos ϑ := mul_le_mul_of_nonneg_right htan (by linarith)
    nlinarith [mul_nonneg hs (mul_nonneg hA hε)]
  have hcos2 : 1 - ε / 4 ≤ Real.cos ϑ := by nlinarith
  have h2 : ϑ * (1 - ε / 4) ≤ s * (1 + 6 * (A * ε)) :=
    le_trans (mul_le_mul_of_nonneg_left hcos2 hϑ0) h1
  have h3 : s * (1 + 6 * (A * ε)) ≤ (1 + (8 * A + 1) * ε) * s * (1 - ε / 4) := by
    have e1 : 0 ≤ s * ε := mul_nonneg hs hε
    have e2 : 0 ≤ s * ε * A := mul_nonneg e1 hA
    have e3 : ε * ε ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left hε2 hε
    nlinarith [mul_nonneg e1 hε, mul_nonneg e2 hε, mul_le_mul_of_nonneg_left e3 hs,
      mul_le_mul_of_nonneg_left e3 (mul_nonneg hs hA)]
  have hpos : 0 < 1 - ε / 4 := by linarith
  exact le_of_mul_le_mul_right (h2.trans h3) hpos

/-- The polar angle clauses of R0 in scalar form. For `φ ∈ [-π/2, π/2]` with
`|sin φ| ≤ ϖ (c + K₀ ε)`, `0 ≤ ϖ ≤ ε ≤ 1/2` and `c > 0`, the angle satisfies
`|φ| ≤ c (1 + (1 + K₀/c)(2 + 2c + K₀) ε) ϖ`. The two cases `|sin φ| ≤ 3/4` and `> 3/4` use the cubic
and the linear bound on `arcsin`. -/
private theorem phi_bound {φ ϖ c K₀ ε : ℝ} (hε2 : ε ≤ 1 / 2) (hc : 0 < c)
    (hK₀ : 0 ≤ K₀) (hϖ0 : 0 ≤ ϖ) (hϖ : ϖ ≤ ε) (hφ1 : -(π / 2) ≤ φ) (hφ2 : φ ≤ π / 2)
    (hsin : |Real.sin φ| ≤ ϖ * (c + K₀ * ε)) :
    |φ| ≤ c * (1 + (1 + K₀ / c) * (2 + 2 * c + K₀) * ε) * ϖ := by
  have hε : 0 ≤ ε := by linarith
  have hφ : φ = Real.arcsin (Real.sin φ) := (Real.arcsin_sin hφ1 hφ2).symm
  set y := Real.sin φ
  have hY0 : 0 ≤ ϖ * (c + K₀ * ε) := by positivity
  have hYe : ϖ * (c + K₀ * ε) ≤ ε * (c + K₀ / 2) := by
    have : c + K₀ * ε ≤ c + K₀ / 2 := by nlinarith
    exact mul_le_mul hϖ this (by positivity) hε
  have hKc : 0 ≤ K₀ / c := by positivity
  have hce : 0 ≤ c * ε := by positivity
  rw [hφ]
  rcases le_or_gt |y| (3 / 4) with h | h
  · have h1 := abs_arcsin_le_cubic h
    have hy2 : y ^ 2 ≤ 3 / 4 * (ϖ * (c + K₀ * ε)) := by
      have : y ^ 2 = |y| * |y| := by rw [← sq_abs]; ring
      rw [this]; nlinarith [abs_nonneg y]
    have h2 : |Real.arcsin y| ≤ ϖ * (c + K₀ * ε) * (1 + 3 / 4 * (ε * (c + K₀ / 2))) := by nlinarith
    have h3 : ϖ * (c + K₀ * ε) * (1 + 3 / 4 * (ε * (c + K₀ / 2))) ≤
        c * (1 + (1 + K₀ / c) * (2 + 2 * c + K₀) * ε) * ϖ := by
      have hcK : c + K₀ * ε = c * (1 + K₀ / c * ε) := by field_simp
      rw [hcK]
      have inner : (1 + K₀ / c * ε) * (1 + 3 / 4 * (ε * (c + K₀ / 2))) ≤
          1 + (1 + K₀ / c) * (2 + 2 * c + K₀) * ε := by
        have e1 : 0 ≤ K₀ / c * ε := by positivity
        nlinarith [mul_nonneg e1 hce, mul_nonneg e1 (mul_nonneg hK₀ hε), mul_nonneg hKc hε,
          mul_nonneg hK₀ hε, hce]
      have := mul_le_mul_of_nonneg_left inner (mul_nonneg hc.le hϖ0)
      nlinarith
    exact h2.trans h3
  · have h1 := abs_arcsin_le_two_mul y
    have h3 : 2 * (ϖ * (c + K₀ * ε)) ≤ c * (1 + (1 + K₀ / c) * (2 + 2 * c + K₀) * ε) * ϖ := by
      have hcK : c + K₀ * ε = c * (1 + K₀ / c * ε) := by field_simp
      rw [hcK]
      have inner : 2 * (1 + K₀ / c * ε) ≤ 1 + (1 + K₀ / c) * (2 + 2 * c + K₀) * ε := by nlinarith
      have := mul_le_mul_of_nonneg_left inner (mul_nonneg hc.le hϖ0)
      nlinarith
    linarith [h1.trans (by linarith : 2 * |y| ≤ 2 * (ϖ * (c + K₀ * ε)))]

/-- The steer prescription with kick `λ ≥ 0` is bounded by its two parts:
`|ZsteerAt| ≤ |ζ_{m,0}(t₁)| + λ |ζ_m(t₁)| H2`, since `0 ≤ η ≤ 1` and `|η₂| ≤ H2`. -/
private theorem Z_abs_le (S : SkeletonReadout) {P : DesignParams}
    (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    |S.ZsteerAt P N1 k m lam t| ≤ |(S.zeta m (S.tOne m)) 0| +
        lam * ‖S.zeta m (S.tOne m)‖ * P.H2 := by
  unfold SkeletonReadout.ZsteerAt
  set u := S.Gam P N1 k m * (t - S.tOne m)
  set w := SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m * (t - S.tOne m - (S.Gam P N1 k m)⁻¹)
  have hη0 : 0 ≤ P.eta u := by
    rcases le_or_gt u 0 with h | h
    · rw [hP.eta_zero u h]
    · rw [← hP.eta_zero 0 le_rfl]; exact hP.eta_mono h.le
  have hη1 : P.eta u ≤ 1 := by
    rcases le_or_gt 1 u with h | h
    · rw [hP.eta_one u h]
    · rw [← hP.eta_one 1 le_rfl]; exact hP.eta_mono h.le
  have h2 : |P.eta2 w| ≤ P.H2 := hP.eta2_bound w
  calc |(S.zeta m (S.tOne m)) 0 * (1 - P.eta u) - lam * ‖S.zeta m (S.tOne m)‖ * P.eta2 w|
      ≤ |(S.zeta m (S.tOne m)) 0 * (1 - P.eta u)| + |lam * ‖S.zeta m (S.tOne m)‖ * P.eta2 w| :=
        abs_sub _ _
    _ = |(S.zeta m (S.tOne m)) 0| * (1 - P.eta u) + lam * ‖S.zeta m (S.tOne m)‖ * |P.eta2 w| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - P.eta u by linarith), abs_mul, abs_mul,
            abs_of_nonneg hlam,
          abs_norm]
    _ ≤ |(S.zeta m (S.tOne m)) 0| * 1 + lam * ‖S.zeta m (S.tOne m)‖ * P.H2 := by
        gcongr
        · linarith
    _ = _ := by ring

/-- The schedule facts used by R0, read at a stage `m ≥ 2` whose gradient scales obey the clock law:
`0 < s_m ≤ εs`, `ϖ_m = L_m s_m ≤ εs`, `2 Cϑ s_m` and `(Cφ + 2 Cϑ) ϖ_m` at most `εs s_*`, `L_m > 0`,
`1 ≤ εs L_m` and `Γ_m > 0`. -/
theorem sched {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hsf : ScheduleFacts W P εs N1 k S.sigma) {m : ℕ} (hm : 2 ≤ m)
    (hclk : SchedClockLaw W P N1 S.sigma (m - 1)) :
    0 < S.sTilt P N1 k m ∧ S.sTilt P N1 k m ≤ εs ∧
    S.varpi P N1 k m = logGain P N1 k m * S.sTilt P N1 k m ∧ S.varpi P N1 k m ≤ εs ∧
    2 * W.Cvth * S.sTilt P N1 k m ≤ εs * P.sStar ∧
    (W.Cphi + 2 * W.Cvth) * S.varpi P N1 k m ≤ εs * P.sStar ∧
    0 < logGain P N1 k m ∧ 1 ≤ εs * logGain P N1 k m ∧ 0 < S.Gam P N1 k m := by
  have h := hsf m hclk
  obtain ⟨h3a, -, -⟩ := h.2.2.1
  obtain ⟨hs0, hsε, hϖ, hϖε, -, h2C, hCϖ⟩ := h3a m hm le_rfl
  obtain ⟨hL, hεL, -⟩ := h.2.2.2.2.1.1 m (by omega) le_rfl
  obtain ⟨hΓ, -⟩ := h.2.2.2.2.2.2.2.2.2.1.2 m (by omega) le_rfl
  exact ⟨hs0, hsε, hϖ, hϖε, h2C, hCϖ, hL, hεL, hΓ⟩

/-- Hypothesis (H) at stage `m`, with clock constants equal to `cSig` and `CSig` of the windows,
gives the clock law `SchedClockLaw` of the gradient scales up to `m - 1`. -/
private theorem clockLaw {W : StageWindows} {C : HypConsts} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hH : HypH C P N1 k S m)
    (hlo : C.clockLo = W.cSig) (hhi : C.clockHi = W.CSig) :
    SchedClockLaw W P N1 S.sigma (m - 1) := by
  refine ⟨hH.sigma_zero, fun j hj hjm ↦ ⟨hH.sigma_pos j (by omega), ?_, ?_⟩⟩
  · have := (hH.clock_all j hj hjm).1; rwa [hlo] at this
  · have := (hH.clock_all j hj hjm).2; rwa [hhi] at this

/-- A zero frequency stays zero up the tower: if `N_{i+1} = 0` then `N_{i+d+1} = 0` for every `d`,
because each frequency is a positive power of the previous one. -/
private theorem N_eq_zero_up (P : DesignParams) (N1 : ℝ) (i : ℕ)
    (h : N P N1 (i + 1) = 0) :
    ∀ d : ℕ, N P N1 (i + d + 1) = 0
  | 0 => h
  | d + 1 => by
      have ih := N_eq_zero_up P N1 i h d
      change N P N1 (i + d + 1) ^ Q P (i + d + 2) = 0
      have hQ : Q P (i + d + 2) ≠ 0 := by unfold Q; omega
      rw [ih, zero_pow hQ]

/-- If the log gain `L_{n+1}` is positive then every frequency `N_{i+1}` with `i ≤ n` is nonzero. -/
theorem N_ne_zero (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ}
    (hL : 0 < logGain P N1 k (n + 1)) {i : ℕ} (hi : i ≤ n) : N P N1 (i + 1) ≠ 0 := by
  intro h
  have hz := N_eq_zero_up P N1 i h (n - i)
  rw [show i + (n - i) + 1 = n + 1 by omega] at hz
  unfold logGain at hL
  rw [hz, Real.log_zero, mul_zero] at hL
  exact lt_irrefl 0 hL

/-- For `n ≥ 1`, a positive log gain `L_{n+1}` and a positive rate `Γ_{n+1}`, the setup of stage
index `n` of the protocol data has regular inputs: the profile facts, nonnegative thresholds,
nonzero frequencies of the layers, nonnegative rates and blend length. -/
private theorem regularInputs (W : StageWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (hL : 0 < logGain P N1 k (n + 1))
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 1)) :
    Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n) := by
  have hGam : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [← Skeleton.ReadoutDict.readout_Gam_succ]; exact hΓ
  have hLam : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by
    rw [← Skeleton.ReadoutDict.readout_Lam_succ]
    change 0 < steerRate P (n + 1) (logGain P N1 k (n + 1))
    rw [Skeleton.StageAux.ScheduleAux.steerRate_eq P (n + 1) (by omega)]
    exact hL
  refine ⟨Protocol.profileFacts_of_admissible hP, Protocol.thresholdsOfRecord_nonneg,
      fun i ↦ ?_, hGam.le,
    hLam.le, ?_⟩
  · change (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) n).P.Nlay
        ⟨i.val, i.isLt⟩ ≠ 0
    rw [Skeleton.ReadoutDict.stageOut_P_Nlay_eq' W P N1 k n i.val i.isLt]
    exact N_ne_zero P N1 k hL (by omega)
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).blendLen /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam
    rw [Skeleton.ReadoutDict.inputs_blendLen]
    positivity

/-- For a setup with regular inputs and a kick `l` for which the stage field is solvable up to
`t_b`, the member of the kick family stays in the open set `U` of the stage on `[t_in, t_b]`. -/
private theorem family_mem {pr : SteerProfiles} {th : StageField.Thresholds} {n : ℕ}
    {Sset : Protocol.StageSetup n} (H : Protocol.StageSetup.RegularInputs pr th Sset) {l : ℝ}
    (hsolv : ODE.Solvable (Sset.fieldAt pr th l) (Sset.U th) Sset.tin Sset.x0 (Sset.tb pr th))
    {t : ℝ} (ht : t ∈ Icc Sset.tin (Sset.tb pr th)) :
    Sset.family pr th l t ∈ Sset.U th :=
  (ODE.flow_solvesOn (Skeleton.StageAux.RunGlue.uniqueSolutions_fieldAt H l _ _) hsolv).mem t ht

/-- The chart of the newest two layers along the kick family. At a time of the window `[t_in, t_b]`
where the state lies in `U`, the covector `ζ_{j+1}` of layer `j + 1 ∈ {n, n + 1}` has positive
length and positive vertical component, its polar angle `φ_{j+1}` lies in `[-π/2, π/2]`, and
`sin φ_{j+1}` and `cos φ_{j+1}` are its two components divided by its length. -/
private theorem chart (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)
    (hU : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t ∈
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
    (j : ℕ) (hjn : j < n + 1) (hj : n + 1 ≤ j + 2) :
    0 < ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t‖ ∧
    0 < ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t) 1 ∧
    Real.sin ((Protocol.familyReadout W P N1 k (n + 1) l).phi (j + 1) t) =
      ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t) 0 /
        ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t‖ ∧
    Real.cos ((Protocol.familyReadout W P N1 k (n + 1) l).phi (j + 1) t) =
      ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t) 1 /
        ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t‖ ∧
    -(π / 2) ≤ (Protocol.familyReadout W P N1 k (n + 1) l).phi (j + 1) t ∧
    (Protocol.familyReadout W P N1 k (n + 1) l).phi (j + 1) t ≤ π / 2 := by
  set x := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t with hx
  set v :=
    Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x ⟨j, hjn⟩
    with hv
  have hz : (Protocol.familyReadout W P N1 k (n + 1) l).zeta (j + 1) t = v := by
    rw [hv, hx]; exact Skeleton.StageAux.Bridge.familyReadout_zeta_eq W P N1 k l hw ⟨j, hjn⟩
  have hφ : (Protocol.familyReadout W P N1 k (n + 1) l).phi (j + 1) t =
      Real.arcsin ((Mat2.unitVec v) 0) := by
    rw [hv, hx]; exact Skeleton.StageAux.Bridge.familyReadout_phi_eq W P N1 k l hw ⟨j, hjn⟩
  have hlen : 0 < ‖v‖ :=
    lt_of_le_of_lt Protocol.thresholdsOfRecord_nonneg.len (hU ⟨j, hjn⟩).2.1
  have hpos : 0 < v 1 := lt_of_le_of_lt Protocol.thresholdsOfRecord_nonneg.z2 ((hU ⟨j, hjn⟩).2.2 hj)
  have hua := Skeleton.ReadoutDict.unitAt_arcsin_unitVec hpos
  rw [hz, hφ]
  refine ⟨hlen, hpos, ?_, ?_, Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  · have h := congrArg (fun w : R2 ↦ w 0) hua
    simp only at h
    rw [(Mat2.unitAt_coord _).1] at h
    rw [h, Skeleton.ReadoutDict.unitVec_apply v 0]
  · have h := congrArg (fun w : R2 ↦ w 1) hua
    simp only at h
    rw [(Mat2.unitAt_coord _).2, Skeleton.ReadoutDict.unitVec_apply v 1] at h
    exact h

end SteerReductionAnglesStatement

open StageAnalysis.SteerReductionAnglesStatement in
/-- Part `R0` of Lemma 4.14 holds along every member of the kick family of every later stage. At
each time of the steer the proof reads the bands of `χ`, `κ`, `ϑ` and the prescription off the
hypotheses and feeds them to the scalar bounds `chi_floor`, `rho_bounds`, `zeta2_lower`,
`vartheta_bounds` and `phi_bound`. -/
theorem SteerReductionAnglesStatement.proof : SteerReductionAnglesStatement := by
  intro W L P ε εs N1 k hW hL hLD hP _ _ _ hεs hSE _ hsf m lam t' hnd hhyp hrec t ht
  obtain ⟨-, hm2, hH, hB, hBJ, ht1, ht'B, hBS, hlam0, hlamle, hZid, hχ1, -, -, hκ1,
      hζ1, he4, -, -, hbox⟩ :=
    hhyp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set S := Protocol.familyReadout W P N1 k (n + 1) lam with hS
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  have hεs0 : 0 ≤ εs := hεs.le
  have hεh : εs ≤ 1 / 2 := hSE.epss_le_half
  have hclk : SchedClockLaw W P N1 S.sigma (n + 1 - 1) := clockLaw hH.1 rfl rfl
  have hsf' : ScheduleFacts W P εs N1 k S.sigma := hsf
  obtain ⟨hs0, hsε, hϖeq, hϖε, h2C, hCϖ, hL0, hεL, hΓ0⟩ := sched hsf' hm2 hclk
  have hreg : Protocol.StageSetup.RegularInputs pd.pr pd.th (Protocol.Readout.stageSetup pd n) :=
    regularInputs W hP N1 k hn hL0 hΓ0
  have hlamMax : (Protocol.Readout.stageSetup pd n).inp.lamMax = S.lamMax P N1 k (n + 1) :=
    (Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k n).symm
  have hlam : lam ∈ Icc 0 (Protocol.Readout.stageSetup pd n).inp.lamMax := ⟨hlam0, hlamMax ▸ hlamle⟩
  have htIn : S.tIn (n + 1) = Protocol.Readout.tIn pd n :=
    Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k n
  have htOne : S.tOne (n + 1) = Protocol.Readout.tOne pd n :=
    Skeleton.StageAux.Bridge.readout_tOne_succ W P N1 k n
  have htB : S.tB (n + 1) = Protocol.Readout.tB pd n :=
    Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k n
  have hΓinp : 0 < (Protocol.Readout.inputs pd n).Gam := by
    rw [← Skeleton.ReadoutDict.readout_Gam_succ]; exact hΓ0
  have hLinp : (Protocol.Readout.inputs pd n).Lam = logGain P N1 k (n + 1) := by
    rw [← Skeleton.ReadoutDict.readout_Lam_succ]
    exact Skeleton.StageAux.ScheduleAux.steerRate_eq P (n + 1) (by omega) _
  have hσpos : 0 < S.sigma (n - 1) := hH.1.sigma_pos (n - 1) (by omega)
  have hhor : 0 ≤ (Protocol.Readout.inputs pd n).horizon := by
    rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
    change 0 ≤ (if n + 1 ≤ 1 then _ else W.CS / S.sigma (n + 1 - 1 - 1))
    rw [ite_eq_right (by omega), show n + 1 - 1 - 1 = n - 1 by omega]
    exact div_nonneg (by linarith only [hW.CS_gt]) hσpos.le
  have hord := Skeleton.StageAux.Bridge.tIn_le_tB pd n hhor
    (by rw [Skeleton.ReadoutDict.inputs_blendLen]; positivity)
    (by rw [Skeleton.ReadoutDict.inputs_steerLen, hLinp]; positivity)
  have hwin : Protocol.Readout.tIn pd n ≤ t ∧ t ≤ Protocol.Readout.tB pd n := by grind
  have htInt' : S.tIn (n + 1) ≤ t ∧ t ≤ t' := ⟨by rw [htIn]; exact hwin.1, ht.2⟩
  have htInOne : S.tIn (n + 1) ≤ S.tOne (n + 1) ∧ S.tOne (n + 1) ≤ t' :=
    ⟨by rw [htIn, htOne]; exact hord.1.trans hord.2.1, ht1⟩
  have hmemU := family_mem hreg (hnd.2.2.2 lam hlam) (t := t) ⟨hwin.1, hwin.2⟩
  obtain ⟨hχhalf, hz2, hsinφ, hcosφ, hφlo, hφhi⟩ :=
    chart W P N1 k lam hwin hmemU n (Nat.lt_succ_self n) (by omega)
  obtain ⟨hχhalfP, hz2P, hsinφP, hcosφP, hφloP, hφhiP⟩ :=
    chart W P N1 k lam hwin hmemU (n - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hn] at hχhalfP hz2P hsinφP hcosφP hφloP hφhiP
  rw [← hS] at hχhalf hz2 hsinφ hcosφ hφlo hφhi hχhalfP hz2P hsinφP hcosφP hφloP hφhiP
  clear_value S pd
  have hkχ : 0 ≤ L.kChi := hL.kChi_pos.le
  have hk₁ : 0 ≤ L.kChi1 := hL.kChi1_pos.le
  have hcl : 0 < P.cLam := hP.cLam_pos
  have hH2 : 1 ≤ P.H2 := hP.one_le_H2
  have hc : 0 < P.cLam * P.H2 := by positivity
  have kRhoSteer_dom : 8 * L.kChi + 4 * L.kChi1 ≤ L.kRhoSteer := hLD.kRhoSteer_dom
  have kZeta2_dom : 2 * L.kChi + L.kChi1 + 5 * (1 + P.cLam * P.H2) ^ 2 ≤ L.kZeta2 := hLD.kZeta2_dom
  have kVarthetaHi_dom : 16 * L.kChi + 8 * L.kChi1 + 1 ≤ L.kVarthetaHi := hLD.kVarthetaHi_dom
  have kPhiSteer_dom : (1 + 4 * L.kChi + 6 / (P.cLam * P.H2)) *
      (8 + 2 * (P.cLam * P.H2) + 4 * L.kChi * (P.cLam * P.H2)) + 16 * L.kChi + 8 * L.kChi1 + 1 ≤
      L.kPhiSteer := hLD.kPhiSteer_dom
  have hχpos : 0 < ‖S.zeta (n + 1) t‖ := hχhalf
  obtain ⟨hbs1, _, -, -⟩ := hBS t ht
  obtain ⟨hrc1, hrc2, -⟩ := hrec t ht
  have hbs1' : ‖S.zeta (n + 1) (S.tOne (n + 1))‖ / 2 ≤ ‖S.zeta (n + 1) t‖ := hbs1
  have hrc1' : (1 - 2 * L.kChi * εs) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ ≤
      ‖S.zeta (n + 1) t‖ := hrc1
  have hrc2' : ‖S.zeta (n + 1) t‖ ≤
      (3 / 2 + 2 * L.kChi * εs) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ := hrc2
  have hχ₁lo : 1 - L.kChi1 * εs ≤ ‖S.zeta (n + 1) (S.tOne (n + 1))‖ := hχ1.1
  have hχ₁hi : ‖S.zeta (n + 1) (S.tOne (n + 1))‖ ≤ 1 + L.kChi1 * εs := hχ1.2
  have hχ₁pos : 0 < ‖S.zeta (n + 1) (S.tOne (n + 1))‖ := by linarith only [hSE.halfChi1, hχ₁lo]
  obtain ⟨hq, hfl⟩ := chi_floor hεs0 hkχ hk₁ hSE.halfChi1 hχ₁lo hbs1' hrc1'
  obtain ⟨hρlo, hρhi⟩ := rho_bounds hεs0 hkχ hk₁ hSE.half_chi.le
      hSE.halfChi1 hχ₁lo hχ₁hi
    hbs1' hrc1' hrc2'
  have hρdef : S.rho (n + 1) t = Real.log ‖S.zeta (n + 1) t‖ := by unfold SkeletonReadout.rho; rfl
  have hKρ := mul_le_mul_of_nonneg_right kRhoSteer_dom hεs0
  have T6 : -(L.kRhoSteer * εs) ≤ S.rho (n + 1) t := by rw [hρdef]; linarith only [hρlo, hKρ]
  have T7 : S.rho (n + 1) t ≤ Real.log (3 / 2) + L.kRhoSteer * εs := by
    rw [hρdef]; linarith only [hρhi, hKρ]
  have hsin0 : 0 < Real.sin (S.sTilt P N1 k (n + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith only [Real.pi_gt_three, hsε, hεh])
  have hsins : Real.sin (S.sTilt P N1 k (n + 1)) ≤ S.sTilt P N1 k (n + 1) := Real.sin_le hs0.le
  have hsϖ : S.sTilt P N1 k (n + 1) ≤ εs * S.varpi P N1 k (n + 1) := by
    rw [hϖeq]
    calc S.sTilt P N1 k (n + 1) = 1 * S.sTilt P N1 k (n + 1) := (one_mul _).symm
      _ ≤ (εs * logGain P N1 k (n + 1)) * S.sTilt P N1 k (n + 1) :=
        mul_le_mul_of_nonneg_right hεL hs0.le
      _ = _ := by ring
  have hL2 : 2 ≤ logGain P N1 k (n + 1) := by
    by_contra h; push Not at h
    have : εs * logGain P N1 k (n + 1) < 1 / 2 * 2 := by
      calc εs * logGain P N1 k (n + 1) ≤ 1 / 2 * logGain P N1 k (n + 1) :=
            mul_le_mul_of_nonneg_right hεh hL0.le
        _ < 1 / 2 * 2 := by linarith only [h]
    linarith only [this, hεL]
  have hsϖ' : S.sTilt P N1 k (n + 1) ≤ S.varpi P N1 k (n + 1) := by
    rw [hϖeq]
    calc S.sTilt P N1 k (n + 1) = 1 * S.sTilt P N1 k (n + 1) := (one_mul _).symm
      _ ≤ logGain P N1 k (n + 1) * S.sTilt P N1 k (n + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hL2]) hs0.le
  have hϖ0 : 0 ≤ S.varpi P N1 k (n + 1) := by rw [hϖeq]; positivity
  obtain ⟨hκlo, hκhi, -⟩ := hbox t htInt'
  obtain ⟨-, hκ1hi, -⟩ := hbox (S.tOne (n + 1)) htInOne
  have hκpos : 0 < kappa S (n + 1) t := by
    have : (1 : ℝ) / 2 * Real.sin (S.sTilt P N1 k (n + 1)) ≤ kappa S (n + 1) t := by
      refine le_trans ?_ hκlo
      exact mul_le_mul_of_nonneg_right (by linarith only [hSE.halfKappa]) hsin0.le
    exact lt_of_lt_of_le (mul_pos (by norm_num) hsin0) this
  have hκeq : kappa S (n + 1) t = ‖S.zeta (n + 1) t‖ * Real.sin (S.vartheta (n + 1) t) := by
    unfold kappa SkeletonReadout.rho
    rw [Real.exp_log hχpos]
  have hsinϑ : Real.sin (S.vartheta (n + 1) t) = kappa S (n + 1) t / ‖S.zeta (n + 1) t‖ := by grind
  obtain ⟨-, -, hϑ0, hϑhi, -⟩ := hB.1 t htInt'
  have hϑε : S.vartheta (n + 1) t ≤ εs := by
    have : εs * P.sStar ≤ εs * 1 := mul_le_mul_of_nonneg_left hP.sStar_lt_one.le hεs0
    linarith only [hϑhi, h2C, this]
  obtain ⟨T2, hϑup⟩ := vartheta_bounds (A := 2 * L.kChi + L.kChi1) hεh
      (by positivity)
    hq hfl hκpos hκhi hs0.le hsinϑ hϑ0 hϑε
  have T3 : S.vartheta (n + 1) t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k (n + 1) := by
    refine hϑup.trans (mul_le_mul_of_nonneg_right ?_ hs0.le)
    have := mul_le_mul_of_nonneg_right kVarthetaHi_dom hεs0
    linarith only [this]
  have hZ := Z_abs_le S hP N1 k (n + 1) hlam0 t
  rw [← hZid t ht] at hZ
  have hζ1abs : |(S.zeta (n + 1) (S.tOne (n + 1))) 0| ≤
      3 / 2 * Real.sin (S.sTilt P N1 k (n + 1)) := by
    rw [hζ1, abs_mul, abs_of_pos hκ1]
    have h1 : |1 + e4 S (n + 1)| ≤ 3 / 2 := by
      have := abs_add_le (1 : ℝ) (e4 S (n + 1))
      rw [abs_one] at this
      linarith only [this, he4, hSE.halfE4]
    calc kappa S (n + 1) (S.tOne (n + 1)) * |1 + e4 S (n + 1)| ≤
          Real.sin (S.sTilt P N1 k (n + 1)) * (3 / 2) :=
          mul_le_mul hκ1hi h1 (abs_nonneg _) hsin0.le
      _ = _ := by ring
  have hlamMaxEq : S.lamMax P N1 k (n + 1) =
      P.cLam * logGain P N1 k (n + 1) * Real.sin (S.sTilt P N1 k (n + 1)) := by
    unfold SkeletonReadout.lamMax SkeletonReadout.sTilt
    rw [Skeleton.StageAux.ScheduleAux.steerRange_eq P (n + 1) (by omega),
      Skeleton.StageAux.ScheduleAux.stageTilt_eq P (n + 1) (by omega)]
  have hterm2 : lam * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ * P.H2 ≤
      P.cLam * P.H2 * S.varpi P N1 k (n + 1) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ := by
    have h1 : lam ≤ P.cLam * logGain P N1 k (n + 1) * S.sTilt P N1 k (n + 1) := by
      refine hlamle.trans ?_
      rw [hlamMaxEq]
      exact mul_le_mul_of_nonneg_left hsins (by positivity)
    rw [hϖeq]
    have :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hχ₁pos.le (by linarith only [hH2] : (0 : ℝ) ≤ P.H2))
    linarith only [this]
  have hZabs : |(S.zeta (n + 1) t) 0| ≤ 3 / 2 * S.sTilt P N1 k (n + 1) +
      P.cLam * P.H2 * S.varpi P N1 k (n + 1) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ := by linarith
  have hZε : |(S.zeta (n + 1) t) 0| ≤ 3 / 2 * (1 + P.cLam * P.H2) * εs := by
    refine hZabs.trans ?_
    have h1 : ‖S.zeta (n + 1) (S.tOne (n + 1))‖ ≤ 3 / 2 := by linarith only [hχ₁hi, hSE.halfChi1]
    have h2 : P.cLam * P.H2 * S.varpi P N1 k (n + 1) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ ≤
        P.cLam * P.H2 * εs * (3 / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hϖε hc.le) h1 hχ₁pos.le (by positivity)
    linarith only [h2, hsε]
  have hsq : ((S.zeta (n + 1) t) 1) ^ 2 + ((S.zeta (n + 1) t) 0) ^ 2 = ‖S.zeta (n + 1) t‖ ^ 2 := by
    rw [normSq_coord]; ring
  have hz2' := zeta2_lower (A := 2 * L.kChi + L.kChi1)
      (B := 3 / 2 * (1 + P.cLam * P.H2))
    hεs0 hεh hq hfl hz2.le hsq hZε
  have T5 : 1 - L.kZeta2 * εs ≤ (S.zeta (n + 1) t) 1 := by
    refine le_trans ?_ hz2'
    have : 2 * L.kChi + L.kChi1 + 2 * (3 / 2 * (1 + P.cLam * P.H2)) ^ 2 ≤ L.kZeta2 :=
      (zeta2_const _ _).trans kZeta2_dom
    have := mul_le_mul_of_nonneg_right this hεs0
    linarith only [this, hz2']
  have hχ₁χ := ratio_le hεs0 hkχ hχ₁pos hbs1' hrc1'
  have hsinabs : |Real.sin (S.phi (n + 1) t)| ≤
      S.varpi P N1 k (n + 1) * (P.cLam * P.H2 + (4 * L.kChi * (P.cLam * P.H2) + 6) * εs) := by
    rw [hsinφ, abs_div, abs_of_pos hχpos, div_eq_mul_inv]
    have hinv4 : ‖S.zeta (n + 1) t‖⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hχpos (by norm_num)]; linarith only [hq]
    have hA : 3 / 2 * S.sTilt P N1 k (n + 1) * ‖S.zeta (n + 1) t‖⁻¹ ≤
        6 * (εs * S.varpi P N1 k (n + 1)) := by
      have := mul_le_mul hsϖ hinv4 (inv_nonneg.2 hχpos.le) (by positivity)
      linarith only [this]
    have hBt : P.cLam * P.H2 * S.varpi P N1 k (n + 1) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖ *
        ‖S.zeta (n + 1) t‖⁻¹ ≤ P.cLam * P.H2 * S.varpi P N1 k (n + 1) * (1 + 4 * L.kChi * εs) := by
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hχ₁χ (by positivity)
    calc |(S.zeta (n + 1) t) 0| * ‖S.zeta (n + 1) t‖⁻¹
        ≤ (3 / 2 * S.sTilt P N1 k (n + 1) +
            P.cLam * P.H2 * S.varpi P N1 k (n + 1) * ‖S.zeta (n + 1) (S.tOne (n + 1))‖) *
            ‖S.zeta (n + 1) t‖⁻¹ := mul_le_mul_of_nonneg_right hZabs (inv_nonneg.2 hχpos.le)
      _ ≤ 6 * (εs * S.varpi P N1 k (n + 1)) + P.cLam * P.H2 * S.varpi P N1 k (n + 1) *
          (1 + 4 * L.kChi * εs) := by
          linarith
      _ = _ := by ring
  have hφb := phi_bound (c := P.cLam * P.H2)
      (K₀ := 4 * L.kChi * (P.cLam * P.H2) + 6)
    hεh hc (by positivity) hϖ0 hϖε hφlo hφhi hsinabs
  have hKφ : (1 + (4 * L.kChi * (P.cLam * P.H2) + 6) / (P.cLam * P.H2)) *
      (2 + 2 * (P.cLam * P.H2) + (4 * L.kChi * (P.cLam * P.H2) + 6)) +
        (16 * L.kChi + 8 * L.kChi1 + 1) ≤
      L.kPhiSteer := by
    rw [K0_div L.kChi (P.cLam * P.H2) hc.ne']
    linarith only [kPhiSteer_dom]
  have hKφ0 : 0 ≤ 16 * L.kChi + 8 * L.kChi1 + 1 := by positivity
  have T1 : |S.phi (n + 1) t| ≤ P.cLam * P.H2 * (1 + L.kPhiSteer * εs) *
      S.varpi P N1 k (n + 1) := by
    refine hφb.trans ?_
    have : (1 + (4 * L.kChi * (P.cLam * P.H2) + 6) / (P.cLam * P.H2)) *
        (2 + 2 * (P.cLam * P.H2) + (4 * L.kChi * (P.cLam * P.H2) + 6)) ≤ L.kPhiSteer := by
          linarith only [hKφ, hKφ0]
    have := mul_le_mul_of_nonneg_right this hεs0
    have := mul_le_mul_of_nonneg_right (add_le_add_left this 1) hϖ0
    have := mul_le_mul_of_nonneg_left this hc.le
    linarith only [this]
  have hϑdef : S.vartheta (n + 1) t = S.phi (n + 1) t - S.phi n t := by
    unfold SkeletonReadout.vartheta SkeletonReadout.tilt
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, ite_eq_right (by omega)]
  have T4 : |S.phi (n + 1 - 1) t| ≤ (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer * εs) *
      S.varpi P N1 k (n + 1) := by
    rw [Nat.add_sub_cancel, show S.phi n t =
        S.phi (n + 1) t - S.vartheta (n + 1) t by rw [hϑdef]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos T2]
    have hϑϖ : S.vartheta (n + 1) t ≤ (1 + L.kPhiSteer * εs) * S.varpi P N1 k (n + 1) := by
      refine hϑup.trans ?_
      have h1 : 8 * (2 * L.kChi + L.kChi1) + 1 ≤ L.kPhiSteer := by
        have : 0 ≤ (1 + (4 * L.kChi * (P.cLam * P.H2) + 6) / (P.cLam * P.H2)) *
            (2 + 2 * (P.cLam * P.H2) + (4 * L.kChi * (P.cLam * P.H2) + 6)) := by positivity
        linarith only [this, hKφ]
      have h2 := mul_le_mul_of_nonneg_right h1 hεs0
      exact mul_le_mul (by linarith only [h2]) hsϖ' hs0.le
        (add_nonneg zero_le_one (mul_nonneg hL.kPhiSteer_pos.le hεs0))
    linarith only [T1, hϑϖ]
  exact ⟨T1, T2, T3, T4, T5, T6, T7⟩

end StageAnalysis
end AffineCore
