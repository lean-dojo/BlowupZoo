/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StSpectral
public import NavierStokes.Unforced.FracCell.IntervalClosedBounds
import PDE.Analysis.SpecialFunctions.Legendre.Orthogonality
public import PDE.Analysis.Calculus.Clamp
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# A closed form bound for the smoothing of a polynomial on an interval

## Motivation

The spectral clause of the cell certificate bounds the smoothing form of the rows, the
infimum of `∫ |φ - ψ|² + λ⁻¹ ∫ |∇ψ|²` over `ψ`. For polynomial rows on a box this reduces to
polynomials on `[-1, 1]`, and for large `λ` one needs a bound that decays like `λ^(-1/2)`.
This module proves such a bound in closed form, for every degree and every parameter. It
serves the analogue with fractional dissipation (question `unforced`), in the spectral bound
of the cell system.

## The idea

For `μ > 0` and a polynomial `p`, the value `V(μ, p) = ∫_{-1}^{1} intervalSmoothed μ p · p`
is the minimum of `∫ (p - w)² + μ⁻¹ ∫ w'²` over Lipschitz `w` with `w(±1) = 0`
(`IntervalMinimalStatement`). So any admissible `w` gives an upper bound. For `μ < 4` take
`w = 0`: `V ≤ ∫ p²`, and the claimed constant is at least one. For `μ ≥ 4` take
`w = (1 - x^{2k+2}) p`, with `k + 1` the integer part of `√μ / 2`. Then
`p - w = x^{2k+2} p`, and
`(w')² = (1 - x^{2k+2})² p'² + (2k+2)(2k+1)(x^{2k} - x^{4k+2}) p² + (a derivative)`, where
the last term integrates to zero. Two inequalities for polynomials of degree at most `q`
finish the proof: `p(x)² ≤ (q+1)² ∫ p²` on `[-1, 1]` and `∫ p'² ≤ (q+1)⁴/2 · ∫ p²`
(`NavierStokes.Unforced.FracCell.IntervalClosedBounds`). The powers of `x` integrate
explicitly, and the choice of `k` gives the factor `4 / √3 · μ^(-1/2)`.

## Main results

* **all** `Breakdown.CellCert.Spectral.intervalClosed_of`: if `IntervalMinimalStatement`
  holds, then `IntervalClosedStatement` holds: for every `q`, every `μ > 0` and every real
  polynomial `p` of degree at most `q`,
  `∫_{-1}^{1} intervalSmoothed μ p · p ≤ intervalClosed q μ · ∫_{-1}^{1} p²`, with
  `intervalClosed q μ = 4/√3 · (q+1)² μ^(-1/2) + (q+1)⁴ / (2 μ)`. The theorem also takes
  `IntervalIdentityStatement` as a hypothesis and does not use it.

There are 10 further declarations: the map `clampUnit` with lemmas on it, integrals of
powers, and the algebra of the constants.

## Relations

The statements are in `NavierStokes.Unforced.FracCell.StSpectral`. The module uses
`Breakdown.CellCert.Spectral.IntervalClosedBounds.sq_eval_le` and
`Breakdown.CellCert.Spectral.Internal.UnitIntervalPolynomial.integral_derivative_sq_le_sym` of
`NavierStokes.Unforced.FracCell.IntervalClosedBounds`.
`NavierStokes.Unforced.FracCell.SpectralAssembly` uses the theorem; the value
`intervalClosed q μ` enters the spectral bound of a block (`intervalUpper`) and its tail.

The proofs use `PDE.Analysis.SpecialFunctions.integral_derivative_eval` of PDEAtlas
(`PDE.Analysis.SpecialFunctions.Legendre.Orthogonality`), which is imported for the proofs only, so
that no other module sees it.

The module uses the shared lemmas `PDE.Analysis.sq_eval_derivative_sub_X_pow_mul` and
`PDE.Analysis.eval_one_sub_eval_neg_one` of `PDE.Analysis.Calculus.Deriv`, and
`PDE.Analysis.div_add_div_le_div_sqrt_three` of `PDE.Analysis.Calculus.Deriv` and `PDE.Analysis.Scalar.Inequalities.Basic`.

The module uses the shared lemmas `PDE.Analysis.integral_deriv_eval_clampUnit_sq` of
`PDE.Analysis.Calculus.Clamp`.

## What stays open

Nothing inside the module. The minimality statement is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.IntervalMinimal`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

namespace Internal

namespace IntervalClosedCut

end IntervalClosedCut

end Internal

open Internal.IntervalClosedCut IntervalClosedBounds

theorem intervalClosed_of (_h1 : IntervalIdentityStatement) (h2 : IntervalMinimalStatement) :
    IntervalClosedStatement := by
  intro q μ p hμ hp
  set N := ∫ x in (-1 : ℝ)..1, p.eval x ^ 2 with hN
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  set Q : ℝ := (q : ℝ) + 1 with hQ
  have hQ1 : 1 ≤ Q := by simp [hQ]
  set s := Real.sqrt μ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hμ
  have hss : s ^ 2 = μ := Real.sq_sqrt hμ.le
  have hr : μ ^ (-(1 / 2 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hμ.le, ← Real.sqrt_eq_rpow]
  have hsq3 : Real.sqrt 3 ≤ 15 / 8 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsq3p : 0 < Real.sqrt 3 := by positivity
  unfold intervalClosed
  rw [hr]
  by_cases hsmall : μ < 4
  · have hV := h2 μ p hμ (fun _ => 0) ⟨0, LipschitzWith.const 0⟩ rfl rfl
    simp only [sub_zero, deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, mul_zero, add_zero] at hV
    have hs2 : s < 2 := by nlinarith
    have hinv : (1 : ℝ) / 2 ≤ s⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hs0 hs2.le
    have hc : 1 ≤ 4 / Real.sqrt 3 * Q ^ 2 * s⁻¹ + 1 / 2 * Q ^ 4 * μ⁻¹ := by
      have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
      have h43 : 2 ≤ 4 / Real.sqrt 3 := by
        rw [le_div_iff₀ hsq3p]
        linarith
      have ht : 0 ≤ 1 / 2 * Q ^ 4 * μ⁻¹ := by positivity
      have : 1 ≤ 4 / Real.sqrt 3 * Q ^ 2 * s⁻¹ := by
        calc (1 : ℝ) = 2 * 1 * (1 / 2) := by norm_num
          _ ≤ 4 / Real.sqrt 3 * Q ^ 2 * s⁻¹ := by gcongr
      linarith
    calc _ ≤ N := hV
      _ ≤ _ := le_mul_of_one_le_left hN0 hc
  · rw [not_lt] at hsmall
    have hs2 : 2 ≤ s := by
      rw [hs]
      calc (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt μ := Real.sqrt_le_sqrt hsmall
    set m := ⌊s / 2⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by simp; linarith)
    have hmle : (m : ℝ) ≤ s / 2 := Nat.floor_le (by positivity)
    have hmlt : s / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm1
    rw [hk] at hmle hmlt
    push_cast at hmle hmlt
    obtain ⟨P, hP⟩ : ∃ P : ℝ[X], P = (1 - X ^ (2 * k + 2)) * p := ⟨_, rfl⟩
    have hV := h2 μ p hμ (fun x => P.eval (clampUnit x)) (exists_lipschitzWith_eval_clampUnit P)
      (by
        rw [clampUnit_eq_self (by norm_num), hP]
        simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X]
        rw [Even.neg_one_pow ⟨k + 1, by ring⟩]
        ring)
      (by
        rw [clampUnit_eq_self (by norm_num), hP]
        simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, one_pow]
        ring)
    rw [integral_deriv_eval_clampUnit_sq P] at hV
    have hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x ^ 2 ≤ Q ^ 2 * N := fun x hx => sq_eval_le q p hp x hx
    have hD : (∫ x in (-1 : ℝ)..1, (derivative p).eval x ^ 2) ≤ Q ^ 4 / 2 * N :=
      Breakdown.CellCert.Spectral.Internal.UnitIntervalPolynomial.integral_derivative_sq_le_sym q p hp
    have hA : (∫ x in (-1 : ℝ)..1, (p.eval x - P.eval (clampUnit x)) ^ 2)
        ≤ Q ^ 2 * N * (2 / (2 * ((2 * k + 2 : ℕ) : ℝ) + 1)) := by
      calc (∫ x in (-1 : ℝ)..1, (p.eval x - P.eval (clampUnit x)) ^ 2)
          = ∫ x in (-1 : ℝ)..1, x ^ (2 * (2 * k + 2)) * p.eval x ^ 2 := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [Set.uIcc_of_le (by norm_num)] at hx
            simp only [clampUnit_eq_self hx, hP, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
            rw [pow_mul]
            ring
        _ ≤ ∫ x in (-1 : ℝ)..1, x ^ (2 * (2 * k + 2)) * (Q ^ 2 * N) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact ((continuous_pow _).mul ((Polynomial.continuous p).pow 2)).intervalIntegrable _ _
            · exact ((continuous_pow _).mul continuous_const).intervalIntegrable _ _
            intro x hx
            have h0 : 0 ≤ x ^ (2 * (2 * k + 2)) := by rw [pow_mul]; positivity
            exact mul_le_mul_of_nonneg_left (hS x hx) h0
        _ = _ := by
            rw [intervalIntegral.integral_mul_const, integral_pow_two_mul_neg_one_one]
            ring
    have hB : (∫ x in (-1 : ℝ)..1, (derivative P).eval x ^ 2)
        ≤ Q ^ 4 / 2 * N + Q ^ 2 * N * ((2 * k + 2) * (2 * k + 1)
            * (2 / (2 * (k : ℝ) + 1) - 2 / (2 * ((2 * k + 1 : ℕ) : ℝ) + 1))) := by
      have hF := PDE.Analysis.SpecialFunctions.integral_derivative_eval ((1 - X ^ (2 * k + 2)) * derivative (1 - X ^ (2 * k + 2)) * p ^ 2)
      rw [eval_one_sub_eval_neg_one] at hF
      have hc1 : Continuous fun x : ℝ => (1 - x ^ (2 * k + 2)) ^ 2 * (derivative p).eval x ^ 2
          + (2 * k + 2) * (2 * k + 1) * (x ^ (2 * k) - x ^ (2 * (2 * k + 1))) * p.eval x ^ 2 := by
        fun_prop
      calc (∫ x in (-1 : ℝ)..1, (derivative P).eval x ^ 2)
          = (∫ x in (-1 : ℝ)..1, ((1 - x ^ (2 * k + 2)) ^ 2 * (derivative p).eval x ^ 2
              + (2 * k + 2) * (2 * k + 1) * (x ^ (2 * k) - x ^ (2 * (2 * k + 1))) * p.eval x ^ 2))
            + ∫ x in (-1 : ℝ)..1, (derivative ((1 - X ^ (2 * k + 2)) * derivative (1 - X ^ (2 * k + 2))
                * p ^ 2)).eval x := by
            rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
              ((Polynomial.continuous _).intervalIntegrable _ _)]
            apply intervalIntegral.integral_congr
            intro x _
            rw [hP]
            exact sq_eval_derivative_sub_X_pow_mul k p x
        _ = ∫ x in (-1 : ℝ)..1, ((1 - x ^ (2 * k + 2)) ^ 2 * (derivative p).eval x ^ 2
              + (2 * k + 2) * (2 * k + 1) * (x ^ (2 * k) - x ^ (2 * (2 * k + 1))) * p.eval x ^ 2) := by
            rw [hF, add_zero]
        _ ≤ ∫ x in (-1 : ℝ)..1, ((derivative p).eval x ^ 2
              + (2 * k + 2) * (2 * k + 1) * (Q ^ 2 * N) * (x ^ (2 * k) - x ^ (2 * (2 * k + 1)))) := by
            apply intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
            · exact (((Polynomial.continuous _).pow 2).add
                (continuous_const.mul ((continuous_pow _).sub (continuous_pow _)))).intervalIntegrable _ _
            intro x hx
            obtain ⟨hc0, hc1'⟩ := pow_even_nonneg_and_le_one k hx
            have hpx := hS x hx
            have hw : 0 ≤ x ^ (2 * k) - x ^ (2 * (2 * k + 1)) := by
              have e : x ^ (2 * (2 * k + 1)) = x ^ (2 * k) * x ^ (2 * k + 2) := by ring
              have h2k : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
              rw [e]
              nlinarith
            have hk : (0 : ℝ) ≤ (2 * k + 2) * (2 * k + 1) := by positivity
            have e1 : (1 - x ^ (2 * k + 2)) ^ 2 * (derivative p).eval x ^ 2 ≤ (derivative p).eval x ^ 2 := by
              have : (1 - x ^ (2 * k + 2)) ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg ((derivative p).eval x)]
            have e2 : (2 * k + 2) * (2 * k + 1) * (x ^ (2 * k) - x ^ (2 * (2 * k + 1))) * p.eval x ^ 2
                ≤ (2 * k + 2) * (2 * k + 1) * (x ^ (2 * k) - x ^ (2 * (2 * k + 1))) * (Q ^ 2 * N) :=
              mul_le_mul_of_nonneg_left hpx (mul_nonneg hk hw)
            linarith
        _ ≤ _ := by
            rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
              integral_pow_two_mul_neg_one_one, integral_pow_two_mul_neg_one_one]
            · linarith [hD]
            · exact (continuous_pow _).intervalIntegrable _ _
            · exact (continuous_pow _).intervalIntegrable _ _
            · exact ((Polynomial.continuous _).pow 2).intervalIntegrable _ _
            · exact (continuous_const.mul ((continuous_pow _).sub (continuous_pow _))).intervalIntegrable _ _
    rw [← hQ]
    push_cast at hA hB
    have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hQN : 0 ≤ Q ^ 2 * N := by positivity
    have hmu : μ⁻¹ = (s ^ 2)⁻¹ := by rw [hss]
    have hmu0 : 0 ≤ μ⁻¹ := by positivity
    have hc := div_add_div_le_div_sqrt_three k s hs0 hmle hmlt
    calc _ ≤ _ := hV
      _ ≤ Q ^ 2 * N * (2 / (2 * (2 * (k : ℝ) + 2) + 1))
          + μ⁻¹ * (Q ^ 4 / 2 * N + Q ^ 2 * N * ((2 * k + 2) * (2 * k + 1)
            * (2 / (2 * (k : ℝ) + 1) - 2 / (2 * (2 * k + 1) + 1)))) := by
          gcongr
      _ = Q ^ 2 * N * (2 / (4 * (k : ℝ) + 5) + 8 * ((k : ℝ) + 1) ^ 2 / ((4 * k + 3) * s ^ 2))
          + 1 / 2 * Q ^ 4 * μ⁻¹ * N := by
          rw [hmu]
          exact mul_div_add_inv_sq_mul_eq Q N k s hs0 hK0
      _ ≤ Q ^ 2 * N * (4 / Real.sqrt 3 * s⁻¹) + 1 / 2 * Q ^ 4 * μ⁻¹ * N := by
          gcongr
      _ = _ := by ring

end Spectral

end CellCert

end Breakdown
