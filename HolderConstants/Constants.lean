/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Compute
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The constants of the sharp Hölder estimates of Chen and Hou, Part I

## Motivation

Part I of Chen and Hou states the sharp Hölder estimates of the velocity gradient in Lemmas 3.1,
3.3, 3.4 and 3.5 (p. 29), with six printed bounds of the constants and the parameter `τ`. This file
is the one place where these numbers are written: every other declaration of `HolderConstants`
writes their names, and `HolderConstants.Test.Constants` fails on a number written instead.

## Main definitions

* `uxX`, `uxY`: the bounds `2.55` of `C₁(b)` (Lemma 3.1) and `4.26` of `π C₂(a)` (Lemma 3.3), the
  estimates of `u_x`.
* `vxX`, `uyX`: the bounds `2.53` of `C₁(τ)/π` and `1.55` of `C₂(τ)/π` of Lemma 3.4, the estimates
  of `v_x` and `u_y` in `x`.
* `vxY`, `uyY`: the bounds `2.60` of `C₃(τ)/π` and `2.61` of `C₄(τ)/π` of Lemma 3.5, the estimates
  of `v_x` and `u_y` in `y`.
* `q₁₁`, `q₁₂`, `q₁₃`: the parameters `q⃗₁ = (0.12, 0.01, 0.25)` of the weight `g₁` (Part I,
  (5.11) and (C.1b)), and `τ = g₁(1,0)/g₁(0,1) = (√q₁₁ + q₁₃)/(1 + q₁₃ √q₁₂)`, which the paper
  calls "about 0.582", with its enclosure `τ.enclosure`, and the rational `τHigh = 0.5818636`
  above `τ` (`τ_le_τHigh`) at which the checks of the kernel bound the terms that grow with `τ`.
* `piLow`: the rational `3.141592` below `π` (`piLow_lt_pi`) at which the checks of the kernel
  compare a bound of an integral with a printed bound of `4/π` or `1/π` times it.

The bounds are rational numbers, so that the checks of the kernel compute with them; a statement
reads them as reals.
-/

@[expose] public noncomputable section

namespace HolderConstants

/-! ## The printed bounds -/

/-- The bound `2.55` of `C₁(b)`, for every `b > 0`, of Chen and Hou, Part I, Lemma 3.1. -/
@[constant "Chen and Hou, Part I, Lemma 3.1 (p. 29): C₁(b) ≤ 2.55 for every b > 0"]
def uxX : ℚ := 255 / 100

/-- The bound `4.26` of `π C₂(a)`, for every `a`, of Chen and Hou, Part I, Lemma 3.3. -/
@[constant "Chen and Hou, Part I, Lemma 3.3 (p. 29): C₂(a) ≤ 4.26/π"]
def uxY : ℚ := 426 / 100

/-- The bound `2.53` of `C₁(τ)/π`, the estimate of `v_x` in `x`, of Chen and Hou, Part I,
Lemma 3.4. -/
@[constant "Chen and Hou, Part I, Lemma 3.4 (p. 29): C₁(0.582)/π ≤ 2.53"]
def vxX : ℚ := 253 / 100

/-- The bound `1.55` of `C₂(τ)/π`, the estimate of `u_y` in `x`, of Chen and Hou, Part I,
Lemma 3.4. -/
@[constant "Chen and Hou, Part I, Lemma 3.4 (p. 29): C₂(0.582)/π ≤ 1.55"]
def uyX : ℚ := 155 / 100

/-- The bound `2.60` of `C₃(τ)/π`, the estimate of `v_x` in `y`, of Chen and Hou, Part I,
Lemma 3.5. -/
@[constant "Chen and Hou, Part I, Lemma 3.5 (p. 29): C₃(0.582)/π ≤ 2.60"]
def vxY : ℚ := 260 / 100

/-- The bound `2.61` of `C₄(τ)/π`, the estimate of `u_y` in `y`, of Chen and Hou, Part I,
Lemma 3.5. -/
@[constant "Chen and Hou, Part I, Lemma 3.5 (p. 29): C₄(0.582)/π ≤ 2.61"]
def uyY : ℚ := 261 / 100

/-! ## The parameter `τ` -/

/-- The parameter `q₁₁` of the weight `g₁` of Chen and Hou, Part I, (5.11). -/
@[constant "Chen and Hou, Part I, (C.1b) (p. 145): q⃗₁ = (0.12, 0.01, 0.25)"]
def q₁₁ : ℝ := 12 / 100

/-- The parameter `q₁₂` of the weight `g₁` of Chen and Hou, Part I, (5.11). -/
@[constant "Chen and Hou, Part I, (C.1b) (p. 145): q⃗₁ = (0.12, 0.01, 0.25)"]
def q₁₂ : ℝ := 1 / 100

/-- The parameter `q₁₃` of the weight `g₁` of Chen and Hou, Part I, (5.11). -/
@[constant "Chen and Hou, Part I, (C.1b) (p. 145): q⃗₁ = (0.12, 0.01, 0.25)"]
def q₁₃ : ℝ := 1 / 4

/-- The parameter `τ = g₁(1,0)/g₁(0,1)` of Chen and Hou, Part I, Lemmas 3.4 and 3.5: with
`g₁₀(h) = (√(|h₁| + q₁₁|h₂|) + q₁₃ √(|h₂| + q₁₂|h₁|))⁻¹` of (5.11), it is
`(√q₁₁ + q₁₃)/(1 + q₁₃ √q₁₂)`. -/
@[constant "Chen and Hou, Part I, p. 29: τ = g₁(1,0)/g₁(0,1), about 0.582, with g₁ of (5.11)"]
def τ : ℝ := (√q₁₁ + q₁₃) / (1 + q₁₃ * √q₁₂)

compute_constant τ digits 7

/-- A rational above `τ`, the upper end `0.5818636` of `τ.enclosure`, at which the checks of the
kernel bound the terms that grow with `τ`. -/
@[constant "the upper end 0.5818636 of τ.enclosure, a rational above τ"]
def τHigh : ℚ := 5818636 / 10000000

/-! ## A rational below `π` -/

/-- A rational below `π`, at which the checks of the kernel compare a bound of an integral with
a printed bound of `4/π` or `1/π` times it. -/
@[constant "the six digits 3.141592 of π, below π (Real.pi_gt_d6)"]
def piLow : ℚ := 3141592 / 1000000

constant_facts
  piLow_lt_pi : (piLow : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num [piLow] at h ⊢
    exact h
  τ_nonneg : 0 ≤ τ := by
    unfold τ q₁₃
    positivity
  τ_le_τHigh : τ ≤ τHigh := τ.enclosure.2.le.trans (by norm_num [τ.upper, τHigh])

end HolderConstants
