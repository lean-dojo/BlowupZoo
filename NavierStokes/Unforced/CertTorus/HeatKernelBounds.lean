/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatements
import PDE.Analysis.Scalar.Powers

/-!
# Bounds of the heat kernel and of its first and third derivatives

The heat kernel `G_τ` and its first and third derivatives are bounded in the combined variable
`|x| + √τ`. `Breakdown.FarField.heatKernelBounds_holds` proves `HeatKernelBounds`: there is `C` with
`G_τ(x) ≤ C/(‖x‖ + √τ)³`, `|x_k/(2τ) G_τ(x)| ≤ C/(‖x‖ + √τ)⁴` and
`|heatKernelThird i j k τ x| ≤ C/(‖x‖ + √τ)⁶` for `τ > 0` and all `x`.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it as a hypothesis of
`Breakdown.FarField.lerayKernelBound_of_heatKernelBounds` and of eight further theorems.

## Motivation

All estimates of the Leray kernel start from pointwise bounds of the heat kernel
`G_τ(x) = (4πτ)^{-3/2} e^{-|x|²/(4τ)}` in the combined variable `|x| + √τ`. This module proves
them: the proposition `HeatKernelBounds`. It serves the integral equation of an orbit and the
decay of the far field in the proof that a weak profile gives a profile, on the way from a
cell system to the statement on the torus (question `unforced`).

## The idea

Put `a = |x|` and `s = √τ`. Then `G_τ(x) = (4π)^{-3/2} s⁻³ e^{-a²/(4s²)}`. A polynomial times a
Gaussian is bounded: `(a + s)^m e^{-a²/(4s²)} ≤ 40⁵ s^m` for `m ≤ 10`. The first derivative
`x_k/(2τ) G_τ` carries a factor `a/s²` and the third derivative factors `a/s⁴` and `a³/s⁶`, so
the three quantities are at most a constant times `(a + s)⁻³`, `(a + s)⁻⁴` and `(a + s)⁻⁶`.

## Main results

* **general lemma** `Breakdown.FarField.heatKernelBounds_holds`: the proposition `HeatKernelBounds`.
  There is `C` such that for `τ > 0` and all `x`: `G_τ(x) ≤ C/(‖x‖ + √τ)³`,
  `|x_k/(2τ) G_τ(x)| ≤ C/(‖x‖ + √τ)⁴` for each `k`, and
  `|heatKernelThird i j k τ x| ≤ C/(‖x‖ + √τ)⁶` for all `i`, `j`, `k`.
* **general lemma** `Breakdown.FarField.HeatKernelEstimate.Internal.heatKernel_eq`: the heat kernel
  written with `√τ`.

There are 2 further lemmas on coordinates.

## Relations

`Breakdown.FarField.HeatKernelBounds` is defined in
`NavierStokes.Unforced.CertTorus.KernelStatements`, the kernels in
`NavierStokes.Unforced.CertTorus.Defs`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, where it is the hypothesis of
`Breakdown.FarField.lerayKernelBound_of_heatKernelBounds` and of eight further theorems.

The module uses the shared lemmas `PDE.Analysis.add_pow_mul_gaussian_le` and
`PDE.Analysis.add_pow_ten_mul_gaussian_le` of `PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing: the bounds are proved for every `τ > 0` and every `x`, with one constant.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

open Freq

namespace HeatKernelEstimate.Internal

/-- For `τ > 0`, `heatKernel τ x = ((4π)^(3/2))⁻¹ (√τ ^ 3)⁻¹ exp(-‖x‖² / (4 √τ ^ 2))`: the heat
kernel written with `√τ`. -/
theorem heatKernel_eq (τ : ℝ) (hτ : 0 < τ) (x : Space) :
    heatKernel τ x = ((4 * π) ^ (3 / 2 : ℝ))⁻¹ * (√τ ^ 3)⁻¹ *
      Real.exp (-(‖x‖ ^ 2) / (4 * √τ ^ 2)) := by
  have h32 : τ ^ (3 / 2 : ℝ) = √τ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  unfold heatKernel
  rw [Real.sq_sqrt hτ.le, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hτ.le, h32,
    mul_inv]

theorem ite_abs_le (p : Prop) [Decidable p] (x : Space) (k : Fin 3) :
    |(if p then x k else 0)| ≤ ‖x‖ := by
  split_ifs
  · exact coord_abs_le x k
  · simp

end HeatKernelEstimate.Internal

open HeatKernelEstimate.Internal in
/-- The proposition `HeatKernelBounds`. There is `C` such that for `τ > 0` and all `x`:
`heatKernel τ x ≤ C/(‖x‖ + √τ)³`, `|x_k/(2τ) heatKernel τ x| ≤ C/(‖x‖ + √τ)⁴` for each `k`, and
`|heatKernelThird i j k τ x| ≤ C/(‖x‖ + √τ)⁶` for all `i`, `j`, `k`. -/
theorem heatKernelBounds_holds : HeatKernelBounds := by
  refine ⟨((4 * π) ^ (3 / 2 : ℝ))⁻¹ * 40 ^ 5, fun τ hτ x => ?_⟩
  set c := ((4 * π) ^ (3 / 2 : ℝ))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set s := √τ with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hτs : τ = s ^ 2 := (Real.sq_sqrt hτ.le).symm
  set a := ‖x‖ with hadef
  have ha : 0 ≤ a := norm_nonneg x
  set E := Real.exp (-(a ^ 2) / (4 * s ^ 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hΓ : heatKernel τ x = c * (s ^ 3)⁻¹ * E := heatKernel_eq τ hτ x
  have hB : ∀ m : ℕ, m ≤ 10 → (a + s) ^ m * E ≤ 40 ^ 5 * s ^ m :=
    fun m hm => add_pow_mul_gaussian_le a s ha hs m hm
  have has : 0 < a + s := by linarith
  have hΓ0 : 0 ≤ heatKernel τ x := by rw [hΓ]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), hΓ]
    have h3 := hB 3 (by norm_num)
    calc c * (s ^ 3)⁻¹ * E * (a + s) ^ 3 = c * ((a + s) ^ 3 * E) * (s ^ 3)⁻¹ := by ring
      _ ≤ c * (40 ^ 5 * s ^ 3) * (s ^ 3)⁻¹ := by gcongr
      _ = c * 40 ^ 5 := by field_simp
  · intro k
    rw [le_div_iff₀ (by positivity)]
    have h5 := hB 5 (by norm_num)
    have hk := coord_abs_le x k
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * τ), abs_of_nonneg hΓ0, hΓ, hτs]
    calc |x k| / (2 * s ^ 2) * (c * (s ^ 3)⁻¹ * E) * (a + s) ^ 4
        ≤ (a + s) / (2 * s ^ 2) * (c * (s ^ 3)⁻¹ * E) * (a + s) ^ 4 := by
          gcongr; linarith
      _ = c / 2 * ((a + s) ^ 5 * E) * (s ^ 5)⁻¹ := by field_simp
      _ ≤ c / 2 * (40 ^ 5 * s ^ 5) * (s ^ 5)⁻¹ := by gcongr
      _ = c / 2 * 40 ^ 5 := by field_simp
      _ ≤ c * 40 ^ 5 := by nlinarith
  · intro i j k
    rw [le_div_iff₀ (by positivity)]
    have h7 := hB 7 (by norm_num)
    have h9 := hB 9 (by norm_num)
    have hS : |(if j = k then x i else 0) + (if i = k then x j else 0) + (if i = j then x k else 0)|
        ≤ 3 * (a + s) := by
      have := abs_add_three (if j = k then x i else 0) (if i = k then x j else 0)
        (if i = j then x k else 0)
      have e1 := ite_abs_le (j = k) x i
      have e2 := ite_abs_le (i = k) x j
      have e3 := ite_abs_le (i = j) x k
      linarith
    have hP : |x i * x j * x k| ≤ (a + s) ^ 3 := by
      rw [abs_mul, abs_mul]
      have e1 := coord_abs_le x i
      have e2 := coord_abs_le x j
      have e3 := coord_abs_le x k
      calc |x i| * |x j| * |x k| ≤ (a + s) * (a + s) * (a + s) := by
            gcongr <;> linarith
        _ = (a + s) ^ 3 := by ring
    unfold heatKernelThird
    rw [hΓ, hτs]
    set S := (if j = k then x i else 0) + (if i = k then x j else 0) + (if i = j then x k else 0)
    set P := x i * x j * x k
    have hG0 : 0 ≤ c * (s ^ 3)⁻¹ * E := by positivity
    calc |S / (4 * (s ^ 2) ^ 2) * (c * (s ^ 3)⁻¹ * E) - P / (8 * (s ^ 2) ^ 3) * (c * (s ^ 3)⁻¹ * E)|
          * (a + s) ^ 6
        ≤ (|S| / (4 * (s ^ 2) ^ 2) * (c * (s ^ 3)⁻¹ * E) + |P| / (8 * (s ^ 2) ^ 3) *
            (c * (s ^ 3)⁻¹ * E)) * (a + s) ^ 6 := by
          gcongr
          calc _ ≤ |S / (4 * (s ^ 2) ^ 2) * (c * (s ^ 3)⁻¹ * E)| +
                |P / (8 * (s ^ 2) ^ 3) * (c * (s ^ 3)⁻¹ * E)| := abs_sub _ _
            _ = _ := by
              congr 1
              · rw [abs_mul, abs_div, abs_of_nonneg hG0,
                  abs_of_pos (by positivity : (0:ℝ) < 4 * (s ^ 2) ^ 2)]
              · rw [abs_mul, abs_div, abs_of_nonneg hG0,
                  abs_of_pos (by positivity : (0:ℝ) < 8 * (s ^ 2) ^ 3)]
      _ ≤ (3 * (a + s) / (4 * (s ^ 2) ^ 2) * (c * (s ^ 3)⁻¹ * E) + (a + s) ^ 3 / (8 * (s ^ 2) ^ 3) *
            (c * (s ^ 3)⁻¹ * E)) * (a + s) ^ 6 := by gcongr
      _ = 3 / 4 * c * (((a + s) ^ 7 * E) * (s ^ 7)⁻¹) + 1 / 8 * c * (((a + s) ^ 9 * E) * (s ^ 9)⁻¹) := by
          field_simp
      _ ≤ 3 / 4 * c * ((40 ^ 5 * s ^ 7) * (s ^ 7)⁻¹) + 1 / 8 * c * ((40 ^ 5 * s ^ 9) * (s ^ 9)⁻¹) := by
          gcongr
      _ = 7 / 8 * (c * 40 ^ 5) := by field_simp; ring
      _ ≤ c * 40 ^ 5 := by nlinarith

end Breakdown.FarField
