/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.LineDeriv.Basic

public import AffineCore.Cascade.Framework.LevelsParity

/-!
# Separated products for Lemma 5.4

Level zero of a layer is a separated product `c(t) P(s) g(a)` (`sepProd0`). Lemma 5.4 needs its `s`
antiderivative, its parities, its periodicity, its zero `s` mean and the vanishing of its slow
derivatives on the flat core. The `s` antiderivative of the product is the product with the
antiderivative profile `antiProfile P` (`sAnti_sepProd0`).
-/

public section

noncomputable section

open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SeparatedProduct

open Framework.Cascade AffineCore.CascadeClasses Set
open scoped ContDiff

/-- The separated product `c(t) P(s) g(a)` on `P3`. -/
@[expose] def sepProd0 (c P : ℝ → ℝ) (g : R2 → ℝ) : P3 → ℝ := fun x ↦ c x.1 * P x.2.1 * g x.2.2

/-- The `s` antiderivative of a `2π` periodic profile, `(2π)⁻¹ ∫_0^(2π) (π - u) P(s - u) du`. -/
@[expose] def antiProfile (P : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..2 * Real.pi, (Real.pi - u) * P (s - u)

/-- The `s` antiderivative of `c P g` is `c (antiProfile P) g`. -/
theorem sAnti_sepProd0 (c P : ℝ → ℝ) (g : R2 → ℝ) (x : P3) :
    sAnti (sepProd0 c P g) x = sepProd0 c (antiProfile P) g x := by
  simp only [sAnti, sepProd0, antiProfile, sub_smul_svec, sAt_fst, sAt_snd_fst, sAt_snd_snd,
    smul_eq_mul]
  have hfun : (fun u : ℝ ↦ (Real.pi - u) * (c x.1 * P (x.2.1 - u) * g x.2.2))
      = fun u : ℝ ↦ (c x.1 * g x.2.2) * ((Real.pi - u) * P (x.2.1 - u)) := by grind
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- `c P g` is odd in `s` when `P` is odd. -/
theorem sepProd0_sOdd (c P : ℝ → ℝ) (g : R2 → ℝ) (hP : ∀ s, P (-s) = -P s) :
    ∀ x : P3, sepProd0 c P g (x.1, -x.2.1, x.2.2) = -sepProd0 c P g x := by
  intro x; simp only [sepProd0, hP, mul_neg, neg_mul]

/-- `c P g` has sign `-1` under `s ↦ -s` when `P` is odd. -/
theorem sepProd0_sParity (c P : ℝ → ℝ) (g : R2 → ℝ) (hP : ∀ s, P (-s) = -P s) :
    HasParity sNegL (-1) (sepProd0 c P g) := by
  intro x; rw [sNegL_apply, sepProd0_sOdd c P g hP x, neg_one_smul]

/-- `c P g` is even in `a` when `g` is even. -/
theorem sepProd0_aEven (c P : ℝ → ℝ) (g : R2 → ℝ) (hg : ∀ a, g (-a) = g a) :
    ∀ x : P3, sepProd0 c P g (x.1, x.2.1, -x.2.2) = sepProd0 c P g x := by
  intro x; simp only [sepProd0, hg]

/-- `c P g` is `2π` periodic in `s` when `P` is. -/
theorem sepProd0_periodic (c P : ℝ → ℝ) (g : R2 → ℝ) (hP : Function.Periodic P (2 * Real.pi)) :
    SPeriodic (sepProd0 c P g) := by
  intro x
  simp only [sepProd0, sPer, Prod.fst_add, Prod.snd_add, add_zero, hP x.2.1]

/-- `c P g` has zero `s` mean when `P` is odd and `2π` periodic. -/
theorem smean_sepProd0_eq_zero (c P : ℝ → ℝ) (g : R2 → ℝ) (hP : ∀ s, P (-s) = -P s)
    (hPp : Function.Periodic P (2 * Real.pi)) : smean (sepProd0 c P g) = 0 :=
  funext (sOdd_smean_eq_zero (sepProd0_sParity c P g hP) (sepProd0_periodic c P g hPp))

/-- A function constant along the line through `x` in direction `v` has zero derivative along `v` at
`x`. -/
private theorem dd_eq_zero_of_const_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   
    {φ : P3 → E} {v x : P3} (h : ∀ r : ℝ, φ (x + r • v) = φ x) : dd v φ x = 0 := by
  by_cases hd : DifferentiableAt ℝ φ x
  · have h1 : HasLineDerivAt ℝ φ (fderiv ℝ φ x v) x v := hd.hasFDerivAt.hasLineDerivAt v
    have h2 : HasLineDerivAt ℝ φ 0 x v := by
      have hc : (fun r : ℝ ↦ φ (x + r • v)) = fun _ ↦ φ x := funext h
      change HasDerivAt (fun r : ℝ ↦ φ (x + r • v)) 0 0
      rw [hc]; exact hasDerivAt_const 0 (φ x)
    exact h1.unique h2
  · simp [dd, fderiv_zero_of_not_differentiableAt hd]

/-- If `f = 1` on the ball of radius `1/2`, then `f(a / ℓ)` is constant on the ball of radius
`ℓ / 2`. -/
theorem envelope_const (f : R2 → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hf : ∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) :
    ∀ a : R2, ‖a‖ < ℓ / 2 → f (ℓ⁻¹ • a) = f (ℓ⁻¹ • 0) := by
  intro a ha
  have h1 : ‖ℓ⁻¹ • a‖ < 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hℓ.le, inv_mul_lt_iff₀ hℓ]
    linarith
  rw [hf _ h1, smul_zero, hf 0 (by simp)]

/-- If `g` is constant on the ball of radius `ℓ / 2`, the slow derivatives of `c P g` vanish on the
flat core. -/
theorem sepProd0_flatCore (D : Frame) (c P : ℝ → ℝ) (g : R2 → ℝ)
    (hg : ∀ a : R2, ‖a‖ < D.ell / 2 → g a = g 0) (k : Fin 2) :
    FlatCore D (dd (Ltr.a k).vec (sepProd0 c P g)) := by
  intro x hs hx
  have hEq : EqOn (sepProd0 c P g) (fun y ↦ c y.1 * P y.2.1 * g 0)
      (D.slab ∩ {y | ‖y.2.2‖ < D.ell / 2}) :=
    fun y hy ↦ by simp only [sepProd0, hg y.2.2 hy.2]
  rw [dd_congr (isOpen_core D) hEq (Ltr.a k).vec ⟨hs, hx⟩]
  exact dd_eq_zero_of_const_line (fun r ↦ by simp)

/-- `f(a / ℓ)` is even in `a` when `f` is even. -/
theorem envelope_even' (f : R2 → ℝ) (ℓ : ℝ) (hf : ∀ a : R2, f (-a) = f a) :
    ∀ a : R2, f (ℓ⁻¹ • (-a)) = f (ℓ⁻¹ • a) :=
  fun a ↦ by rw [smul_neg, hf]

end AffineCore.Construction.Cascade.SeparatedProduct
