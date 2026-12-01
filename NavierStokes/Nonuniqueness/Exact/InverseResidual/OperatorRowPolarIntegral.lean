/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPolar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The split form of one mesh row around second functions, with integrals

## Motivation

`polar_sum_le` (`OperatorRowPolar.lean`) bounds `τ V + P G + 2 M C` of node values by the same
combination of second node values, to second order in the distance, for sums over the nodes of
a rule. The integers of the row program of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) are, for rows with no symmetry and no parity, integrals over `[0, π/2]` against `sin θ`,
not sums over nodes. Does the same bound hold for the integrals?

## The idea

Yes. The inequality at one `θ` is the same (`polar_point`), summed over the components. The
weight `sin θ` is not negative on `[0, π/2]` and has integral `1`, so the inequality at every
`θ` can be integrated, and the integrals of both sides are combinations of the three integrals
of each side, because all functions are continuous.

## Main results

* `polar_comp_le` (scope: all finite component sets, all real values, `τ ≥ 0`, `P ≥ 0`,
  `c > 0`): the inequality at one point, summed over the components.
* `integral_mul_sin_lin_le` (scope: all continuous functions): an inequality
  `τ A + P B + M C ≤ a A' + b B' + d C' + E` on `[0, π/2]` gives the same inequality for the
  integrals against `sin θ`.
* `polar_integral_le` (scope: all finite component sets, all continuous functions, `τ ≥ 0`,
  `P ≥ 0`, `c > 0`): `τ ∫ ∑ x² sin + P ∫ ∑ y² sin + 2 M ∫ ∑ x y sin` is at most the combination
  of the three integrals of second functions `x'`, `y'` with the coefficients
  `τ + c (τ² + M²)`, `P + c (P² + M²)`, `2 M + c (2 τ M + 2 P M)`, plus
  `(1 / c + τ + |M|) ∑_k ex_k² + (1 / c + P + |M|) ∑_k ey_k²`, when `|x_k - x'_k| ≤ ex_k` and
  `|y_k - y'_k| ≤ ey_k` on `[0, π/2]`.

## Relations

`polar_sum_le`, `polar_point` (`OperatorRowPolar.lean`); the pattern of the integral against
`sin θ` is that of `abs_integral_mul_sin_sub_le` (`RowPerturbation.lean`). All three lemmas are
general and are candidates for PDEAtlas.

## What stays open

The three forms of the exact rows as integrals of their series, and the integers of the program
as integrals of the series of the integer rows, are not in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset

/-- **The split form of the components at one point around second values.** For `τ ≥ 0`,
`P ≥ 0`, `c > 0` and values with `|x k - x' k| ≤ ex k`, `|y k - y' k| ≤ ey k`:
`τ ∑ x² + P ∑ y² + 2 M ∑ x y` is at most the combination of the three sums of the second values
with the coefficients `τ + c (τ² + M²)`, `P + c (P² + M²)`, `2 M + c (2 τ M + 2 P M)`, plus
`(1 / c + τ + |M|) ∑_k ex_k² + (1 / c + P + |M|) ∑_k ey_k²`. -/
theorem polar_comp_le {κ : Type*} [Fintype κ] {x y x' y' ex ey : κ → ℝ} {τ P M c : ℝ}
    (hτ : 0 ≤ τ) (hP : 0 ≤ P) (hc : 0 < c) (hx : ∀ k, |x k - x' k| ≤ ex k)
    (hy : ∀ k, |y k - y' k| ≤ ey k) :
    τ * ∑ k, x k * x k + P * ∑ k, y k * y k + 2 * M * ∑ k, x k * y k ≤
      (τ + c * (τ ^ 2 + M ^ 2)) * ∑ k, x' k * x' k +
        (P + c * (P ^ 2 + M ^ 2)) * ∑ k, y' k * y' k +
        (2 * M + c * (2 * τ * M + 2 * P * M)) * ∑ k, x' k * y' k +
        ((1 / c + τ + |M|) * ∑ k, ex k ^ 2 + (1 / c + P + |M|) * ∑ k, ey k ^ 2) := by
  have h := polar_sum_le (ν := Unit) (w := fun _ ↦ (1 : ℝ)) (x := fun _ k ↦ x k)
    (y := fun _ k ↦ y k) (x' := fun _ k ↦ x' k) (y' := fun _ k ↦ y' k) (ex := ex) (ey := ey)
    (M := M) (fun _ ↦ zero_le_one) (by simp) hτ hP hc (fun _ k ↦ hx k) (fun _ k ↦ hy k)
  simpa only [univ_unique, sum_singleton, one_mul] using h

/-- **An inequality on `[0, π/2]` integrated against `sin θ`.** For continuous functions with
`τ A + P B + M C ≤ a A' + b B' + d C' + E` at every `θ` of `[0, π/2]`, the same inequality holds
for the integrals of the six functions against `sin θ`: the weight is not negative and has
integral `1`. -/
theorem integral_mul_sin_lin_le {A B C A' B' C' : ℝ → ℝ} {τ P M a b d E : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hA' : Continuous A')
    (hB' : Continuous B') (hC' : Continuous C')
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      τ * A θ + P * B θ + M * C θ ≤ a * A' θ + b * B' θ + d * C' θ + E) :
    τ * (∫ θ in (0 : ℝ)..Real.pi / 2, A θ * Real.sin θ) +
        P * (∫ θ in (0 : ℝ)..Real.pi / 2, B θ * Real.sin θ) +
        M * (∫ θ in (0 : ℝ)..Real.pi / 2, C θ * Real.sin θ) ≤
      a * (∫ θ in (0 : ℝ)..Real.pi / 2, A' θ * Real.sin θ) +
        b * (∫ θ in (0 : ℝ)..Real.pi / 2, B' θ * Real.sin θ) +
        d * (∫ θ in (0 : ℝ)..Real.pi / 2, C' θ * Real.sin θ) + E := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have cs := Real.continuous_sin
  have cL : Continuous fun θ ↦ (τ * A θ + P * B θ + M * C θ) * Real.sin θ :=
    (((continuous_const.mul hA).add (continuous_const.mul hB)).add
      (continuous_const.mul hC)).mul cs
  have cR : Continuous fun θ ↦ (a * A' θ + b * B' θ + d * C' θ + E) * Real.sin θ :=
    ((((continuous_const.mul hA').add (continuous_const.mul hB')).add
      (continuous_const.mul hC')).add continuous_const).mul cs
  have hmono : ∫ θ in (0 : ℝ)..Real.pi / 2, (τ * A θ + P * B θ + M * C θ) * Real.sin θ ≤
      ∫ θ in (0 : ℝ)..Real.pi / 2, (a * A' θ + b * B' θ + d * C' θ + E) * Real.sin θ :=
    intervalIntegral.integral_mono_on hle (cL.intervalIntegrable _ _)
      (cR.intervalIntegrable _ _) fun θ hθ ↦
        mul_le_mul_of_nonneg_right (h θ hθ)
          (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  -- the left integral is the combination of the three integrals
  have eL : ∫ θ in (0 : ℝ)..Real.pi / 2, (τ * A θ + P * B θ + M * C θ) * Real.sin θ =
      τ * (∫ θ in (0 : ℝ)..Real.pi / 2, A θ * Real.sin θ) +
        P * (∫ θ in (0 : ℝ)..Real.pi / 2, B θ * Real.sin θ) +
        M * (∫ θ in (0 : ℝ)..Real.pi / 2, C θ * Real.sin θ) := by
    have e : ∀ θ, (τ * A θ + P * B θ + M * C θ) * Real.sin θ =
        τ * (A θ * Real.sin θ) + P * (B θ * Real.sin θ) + M * (C θ * Real.sin θ) :=
      fun θ ↦ by ring
    have iAB : IntervalIntegrable
        (fun θ ↦ τ * (A θ * Real.sin θ) + P * (B θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) :=
      ((continuous_const.mul (hA.mul cs)).add
        (continuous_const.mul (hB.mul cs))).intervalIntegrable _ _
    have iA : IntervalIntegrable (fun θ ↦ τ * (A θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul (hA.mul cs)).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun θ ↦ P * (B θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul (hB.mul cs)).intervalIntegrable _ _
    have iC : IntervalIntegrable (fun θ ↦ M * (C θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul (hC.mul cs)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun θ _ ↦ e θ, intervalIntegral.integral_add iAB iC,
      intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- the right integral too, and the constant has the integral of `sin θ`, which is `1`
  have eR : ∫ θ in (0 : ℝ)..Real.pi / 2, (a * A' θ + b * B' θ + d * C' θ + E) * Real.sin θ =
      a * (∫ θ in (0 : ℝ)..Real.pi / 2, A' θ * Real.sin θ) +
        b * (∫ θ in (0 : ℝ)..Real.pi / 2, B' θ * Real.sin θ) +
        d * (∫ θ in (0 : ℝ)..Real.pi / 2, C' θ * Real.sin θ) + E := by
    have e : ∀ θ, (a * A' θ + b * B' θ + d * C' θ + E) * Real.sin θ =
        a * (A' θ * Real.sin θ) + b * (B' θ * Real.sin θ) + d * (C' θ * Real.sin θ) +
          E * Real.sin θ := fun θ ↦ by ring
    have iABC : IntervalIntegrable
        (fun θ ↦ a * (A' θ * Real.sin θ) + b * (B' θ * Real.sin θ) + d * (C' θ * Real.sin θ))
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (((continuous_const.mul (hA'.mul cs)).add (continuous_const.mul (hB'.mul cs))).add
        (continuous_const.mul (hC'.mul cs))).intervalIntegrable _ _
    have iAB : IntervalIntegrable
        (fun θ ↦ a * (A' θ * Real.sin θ) + b * (B' θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) :=
      ((continuous_const.mul (hA'.mul cs)).add
        (continuous_const.mul (hB'.mul cs))).intervalIntegrable _ _
    have iA : IntervalIntegrable (fun θ ↦ a * (A' θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul (hA'.mul cs)).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun θ ↦ b * (B' θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul (hB'.mul cs)).intervalIntegrable _ _
    have iC : IntervalIntegrable (fun θ ↦ d * (C' θ * Real.sin θ)) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul (hC'.mul cs)).intervalIntegrable _ _
    have iE : IntervalIntegrable (fun θ ↦ E * Real.sin θ) MeasureTheory.volume 0
        (Real.pi / 2) := (continuous_const.mul cs).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun θ _ ↦ e θ, intervalIntegral.integral_add iABC iE,
      intervalIntegral.integral_add iAB iC, intervalIntegral.integral_add iA iB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
      Real.cos_zero, Real.cos_pi_div_two, sub_zero, mul_one]
  exact (eL.symm.le.trans hmono).trans eR.le

/-- **The split form of functions on `[0, π/2]` around second functions, with integrals.** Let
`x k`, `y k`, `x' k`, `y' k` be continuous, `τ ≥ 0`, `P ≥ 0`, `c > 0`, and
`|x k θ - x' k θ| ≤ ex k`, `|y k θ - y' k θ| ≤ ey k` on `[0, π/2]`. Then
`τ ∫ ∑_k x_k² sin θ + P ∫ ∑_k y_k² sin θ + 2 M ∫ ∑_k x_k y_k sin θ` is at most the combination
of the three integrals of the second functions with the coefficients `τ + c (τ² + M²)`,
`P + c (P² + M²)`, `2 M + c (2 τ M + 2 P M)`, plus
`(1 / c + τ + |M|) ∑_k ex_k² + (1 / c + P + |M|) ∑_k ey_k²`. -/
theorem polar_integral_le {κ : Type*} [Fintype κ] {x y x' y' : κ → ℝ → ℝ} {ex ey : κ → ℝ}
    {τ P M c : ℝ} (hτ : 0 ≤ τ) (hP : 0 ≤ P) (hc : 0 < c) (hxc : ∀ k, Continuous (x k))
    (hyc : ∀ k, Continuous (y k)) (hxc' : ∀ k, Continuous (x' k))
    (hyc' : ∀ k, Continuous (y' k))
    (hx : ∀ k, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |x k θ - x' k θ| ≤ ex k)
    (hy : ∀ k, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |y k θ - y' k θ| ≤ ey k) :
    τ * (∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, x k θ * x k θ) * Real.sin θ) +
        P * (∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, y k θ * y k θ) * Real.sin θ) +
        2 * M * (∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, x k θ * y k θ) * Real.sin θ) ≤
      (τ + c * (τ ^ 2 + M ^ 2)) *
          (∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, x' k θ * x' k θ) * Real.sin θ) +
        (P + c * (P ^ 2 + M ^ 2)) *
          (∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, y' k θ * y' k θ) * Real.sin θ) +
        (2 * M + c * (2 * τ * M + 2 * P * M)) *
          (∫ θ in (0 : ℝ)..Real.pi / 2, (∑ k, x' k θ * y' k θ) * Real.sin θ) +
        ((1 / c + τ + |M|) * ∑ k, ex k ^ 2 + (1 / c + P + |M|) * ∑ k, ey k ^ 2) :=
  integral_mul_sin_lin_le
    (continuous_finsetSum _ fun k _ ↦ (hxc k).mul (hxc k))
    (continuous_finsetSum _ fun k _ ↦ (hyc k).mul (hyc k))
    (continuous_finsetSum _ fun k _ ↦ (hxc k).mul (hyc k))
    (continuous_finsetSum _ fun k _ ↦ (hxc' k).mul (hxc' k))
    (continuous_finsetSum _ fun k _ ↦ (hyc' k).mul (hyc' k))
    (continuous_finsetSum _ fun k _ ↦ (hxc' k).mul (hyc' k))
    fun θ hθ ↦ polar_comp_le hτ hP hc (fun k ↦ hx k θ hθ) (fun k ↦ hy k θ hθ)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
