/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.Defs

/-!
# Basic lemmas on the definitions of `Frac/Defs.lean`

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.Frac.Defs` (The fractional
equations: the dissipation `(-Δ)^α`, the two conclusions and the hypothesis) do the proofs of the
library use again and again? This module proves each of them once. The statement module holds its
definitions in the order of the statement file and has no lemma of this kind, so they are collected
here (question `unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.axialTurn`,
`Breakdown.secondOrderRemainder` and `Breakdown.unitVector`.

## Main results

* **general lemma** `Breakdown.continuous_axialTurn`: the map `axialTurn`, which sends `y` to
  `(-(y 1), y 0, 0)`, is continuous on `ℝ³` (used in 13 modules).
* **general lemma** `Breakdown.norm_axialTurn_le`: for every `y` in `ℝ³`, `‖axialTurn y‖ ≤ ‖y‖`
  (used in 12 modules).
* **general lemma** `Breakdown.norm_remainder_le_far`: for every `f : ℝ³ → ℝ³` and all `x`, `z` in
  `ℝ³` with `1 ≤ ‖z‖`, the norm of `secondOrderRemainder f x z` is at most
  `‖f (x + z)‖ + (‖f x‖ + ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) * ‖z‖ ^ 2` (used in 10
  modules).
* **general lemma** `Breakdown.axialTurn_smul`: the map `axialTurn` commutes with scalar
  multiplication: `axialTurn (c • u) = c • axialTurn u` for every real `c` and every `u` in `ℝ³`
  (used in 6 modules).
* **general lemma** `Breakdown.continuous_remainder_pair`: if `f : ℝ³ → ℝ³` is smooth, then
  `(x, z) ↦ secondOrderRemainder f x z` is continuous on `ℝ³ × ℝ³` (used in 6 modules).
* **general lemma** `Breakdown.continuous_remainder_section`: if `f : ℝ³ → ℝ³` is smooth, then for
  every fixed `z` in `ℝ³` the map `x ↦ secondOrderRemainder f x z` is continuous (used in 5
  modules).
* **general lemma** `Breakdown.inner_axialTurn`: the map `axialTurn` is skew for the inner product
  of `ℝ³`: for all `x` and `z`, `inner ℝ (axialTurn x) z = -inner ℝ x (axialTurn z)` (used in 5
  modules).
* **general lemma** `Breakdown.axialTurn_eq`: for every `ξ` in `ℝ³`,
  `axialTurn ξ = (-(ξ 1)) • unitVector 0 + ξ 0 • unitVector 1` (used in 4 modules).

There are 5 further lemmas of the same kind. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Frac.Defs`. 33 modules of the library use at least one of
its lemmas; those that use the most are `NavierStokes.Unforced.FracCert.HeldWeakProfileParts`,
`NavierStokes.Unforced.FracCell.GivenProfileDrift` and
`NavierStokes.Unforced.FracCell.ReductionLossRowModeGradientParts`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal SchwartzMap in
/-- The map `axialTurn` is skew for the inner product of `ℝ³`: for all `x` and `z`,
`inner ℝ (axialTurn x) z = -inner ℝ x (axialTurn z)`. -/
theorem inner_axialTurn (x z : Space) : inner ℝ (axialTurn x) z = -inner ℝ x (axialTurn z) := by
  simp [axialTurn, PiLp.inner_apply, Fin.sum_univ_three]

section

open MeasureTheory Filter Topology

/-- The map `axialTurn` sends the zero vector of `ℝ³` to zero: `axialTurn 0 = 0`. -/
theorem turn_zero' : axialTurn 0 = 0 := by
  ext i; fin_cases i <;> simp [axialTurn]

/-- The map `axialTurn` commutes with scalar multiplication: `axialTurn (c • u) = c • axialTurn u`
for every real `c` and every `u` in `ℝ³`. -/
theorem axialTurn_smul (c : ℝ) (u : Space) : axialTurn (c • u) = c • axialTurn u := by
  ext i; fin_cases i <;> simp [axialTurn]

/-- The map `axialTurn` is additive: `axialTurn (u + w) = axialTurn u + axialTurn w` for all `u`
and `w` in `ℝ³`. -/
theorem axialTurn_add (u w : Space) : axialTurn (u + w) = axialTurn u + axialTurn w := by
  ext i; fin_cases i <;> simp [axialTurn]; ring

end

section

open MeasureTheory Real
open scoped ContDiff ENNReal

/-- If `f : ℝ³ → ℝ³` is smooth, then `(x, z) ↦ secondOrderRemainder f x z` is continuous on
`ℝ³ × ℝ³`. Each of the four terms `f (x + z)`, `f x`, `fderiv ℝ f x z` and
`iteratedFDeriv ℝ 2 f x ![z, z]` is continuous in the pair. -/
theorem continuous_remainder_pair (f : Breakdown.Space → Breakdown.Space) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : Breakdown.Space × Breakdown.Space => secondOrderRemainder f p.1 p.2) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have h2 : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by norm_cast)
  have hm : Continuous (fun p : Breakdown.Space × Breakdown.Space => (![p.2, p.2] : Fin 2 → Breakdown.Space)) := by
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simpa using continuous_snd
  have h3 : Continuous (fun p : Breakdown.Space × Breakdown.Space => iteratedFDeriv ℝ 2 f p.1 ![p.2, p.2]) :=
    continuous_eval.comp ((h2.comp continuous_fst).prodMk hm)
  have h4 : Continuous (fun p : Breakdown.Space × Breakdown.Space => fderiv ℝ f p.1 p.2) :=
    (h1.comp continuous_fst).clm_apply continuous_snd
  have h6 : Continuous (fun p : Breakdown.Space × Breakdown.Space => f (p.1 + p.2)) :=
    hf.continuous.comp (continuous_fst.add continuous_snd)
  exact ((h6.sub (hf.continuous.comp continuous_fst)).sub h4).sub (h3.const_smul (1 / 2 : ℝ))

/-- If `f : ℝ³ → ℝ³` is smooth, then for every fixed `z` in `ℝ³` the map
`x ↦ secondOrderRemainder f x z` is continuous. Each term of the remainder is continuous. -/
theorem continuous_remainder_section (f : Breakdown.Space → Breakdown.Space) (hf : ContDiff ℝ ∞ f) (z : Breakdown.Space) :
    Continuous (fun x : Breakdown.Space => secondOrderRemainder f x z) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have h2 : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by norm_cast)
  have h3 : Continuous (fun x : Breakdown.Space => iteratedFDeriv ℝ 2 f x ![z, z]) :=
    continuous_eval.comp (h2.prodMk continuous_const)
  have h4 : Continuous (fun x : Breakdown.Space => fderiv ℝ f x z) := h1.clm_apply continuous_const
  have h6 : Continuous (fun x : Breakdown.Space => f (x + z)) := hf.continuous.comp (continuous_add_const z)
  exact ((h6.sub hf.continuous).sub h4).sub (h3.const_smul (1 / 2 : ℝ))

/-- If `‖z‖ ≤ r` and `x` is not in `Metric.cthickening r (tsupport f)`, the closed `r`-thickening
of the topological support of `f : ℝ³ → ℝ³`, then `secondOrderRemainder f x z = 0`. Neither `x`
nor `x + z` is in that support, so `f x`, `f (x + z)` and the first two derivatives of `f` at
`x` vanish. -/
theorem remainder_eq_zero_of_far (f : Space → Space) (x z : Space) {r : ℝ} (hz : ‖z‖ ≤ r)
    (hx : x ∉ Metric.cthickening r (tsupport f)) : secondOrderRemainder f x z = 0 := by
  have hx0 : x ∉ tsupport f := fun hm => hx (Metric.self_subset_cthickening _ hm)
  have e1 : f x = 0 := image_eq_zero_of_notMem_tsupport hx0
  have e2 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx0
  have e3 : iteratedFDeriv ℝ 2 f x = 0 := by
    by_contra hne
    exact hx0 (support_iteratedFDeriv_subset 2 (Function.mem_support.mpr hne))
  have e4 : f (x + z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    apply hx
    apply Metric.mem_cthickening_of_dist_le x (x + z) r _ hm
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact hz
  simp [secondOrderRemainder, e1, e2, e3, e4]

/-- For every `f : ℝ³ → ℝ³` and all `x`, `z` in `ℝ³` with `1 ≤ ‖z‖`, the norm of
`secondOrderRemainder f x z` is at most
`‖f (x + z)‖ + (‖f x‖ + ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) * ‖z‖ ^ 2`. By the triangle
inequality and the operator norm bounds, using `1 ≤ ‖z‖ ≤ ‖z‖ ^ 2`. -/
theorem norm_remainder_le_far (f : Space → Space) (x z : Space) (hz : 1 ≤ ‖z‖) :
    ‖secondOrderRemainder f x z‖ ≤
      ‖f (x + z)‖ + (‖f x‖ + ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) * ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  have hz2 : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  have hD : ‖fderiv ℝ f x z‖ ≤ ‖fderiv ℝ f x‖ * ‖z‖ := (fderiv ℝ f x).le_opNorm z
  have hD2 : ‖iteratedFDeriv ℝ 2 f x ![z, z]‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖z‖ ^ 2 := by
    have := (iteratedFDeriv ℝ 2 f x).le_opNorm ![z, z]
    simpa [Fin.prod_univ_two, sq] using this
  have hs : ‖(1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x ![z, z]‖ ≤ ‖iteratedFDeriv ℝ 2 f x ![z, z]‖ := by
    rw [norm_smul]
    have := norm_nonneg (iteratedFDeriv ℝ 2 f x ![z, z])
    norm_num
    nlinarith
  unfold secondOrderRemainder
  have n1 := norm_sub_le (f (x + z) - f x - fderiv ℝ f x z) ((1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x ![z, z])
  have n2 := norm_sub_le (f (x + z) - f x) (fderiv ℝ f x z)
  have n3 := norm_sub_le (f (x + z)) (f x)
  have p1 : ‖f x‖ ≤ ‖f x‖ * ‖z‖ ^ 2 := le_mul_of_one_le_right (norm_nonneg _) hz2
  have p2 : ‖fderiv ℝ f x‖ * ‖z‖ ≤ ‖fderiv ℝ f x‖ * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
  nlinarith

end

section

open MeasureTheory Real Filter Topology
open scoped ContDiff ENNReal

/-- The map `axialTurn`, which sends `y` to `(-(y 1), y 0, 0)`, is continuous on `ℝ³`. It equals
`y ↦ (-(y 1)) • unitVector 0 + y 0 • unitVector 1`, and the coordinates are continuous. -/
theorem continuous_axialTurn : Continuous Breakdown.axialTurn := by
  have h : Breakdown.axialTurn = fun y => (-(y 1)) • unitVector 0 + (y 0) • unitVector 1 := by
    funext y
    ext j
    fin_cases j <;> simp [Breakdown.axialTurn, unitVector]
  rw [h]
  fun_prop

/-- The map `axialTurn` preserves differences: `axialTurn (x - w) = axialTurn x - axialTurn w` for
all `x` and `w` in `ℝ³`. -/
theorem axialTurn_sub (x w : Space) : axialTurn (x - w) = axialTurn x - axialTurn w := by
  ext i; fin_cases i <;> simp [axialTurn]; ring

end

section

open MeasureTheory Real LineDeriv
open scoped ContDiff ENNReal SchwartzMap FourierTransform

/-- The map `axialTurn` is smooth on `ℝ³`. Its coordinates are `y ↦ -(y 1)`, `y ↦ y 0` and zero. -/
theorem contDiff_axialTurn : ContDiff ℝ ∞ axialTurn := by
  rw [contDiff_piLp 2]
  intro i
  have hid := (contDiff_piLp 2).1 (contDiff_id (𝕜 := ℝ) (n := ∞) (E := Breakdown.Space))
  have h0 : ContDiff ℝ ∞ (fun y : Breakdown.Space => y 0) := hid 0
  have h1 : ContDiff ℝ ∞ (fun y : Breakdown.Space => y 1) := hid 1
  fin_cases i <;> simp [axialTurn] <;> first | exact h1.neg | exact h0 | exact contDiff_const

/-- For every `ξ` in `ℝ³`, `axialTurn ξ = (-(ξ 1)) • unitVector 0 + ξ 0 • unitVector 1`. -/
theorem axialTurn_eq (ξ : Space) : axialTurn ξ = (-(ξ 1)) • unitVector 0 + ξ 0 • unitVector 1 := by
  ext i
  fin_cases i <;> simp [unitVector, axialTurn]

end

open MeasureTheory Set Real Metric in
open scoped ENNReal ContDiff SchwartzMap in
/-- For every `y` in `ℝ³`, `‖axialTurn y‖ ≤ ‖y‖`. The squared norm of `axialTurn y` is
`y 0 ^ 2 + y 1 ^ 2`, which is at most the sum of the three squares. -/
theorem norm_axialTurn_le (y : Space) : ‖axialTurn y‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp [axialTurn, Fin.sum_univ_three]
  nlinarith [sq_nonneg (y 2)]

end Breakdown
