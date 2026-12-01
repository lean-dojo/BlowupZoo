/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.PanelRule

/-!
# Composite rules from one bound of the derivative

## Motivation

A composite rule of order `m` asks for a bound of `f⁽ᵐ⁾` on every panel. What does it give when
all we have is one bound of `f⁽ᵐ⁾` on the whole interval?

## The idea

On a panel `[l,r]` inside `[a,b]` the derivatives of `f` within the panel are the derivatives
within `[a,b]`, because `f` is of class `Cᵐ` on `[a,b]` and both intervals have unique
derivatives. So a bound `C` of `‖f⁽ᵐ⁾‖` on `[a,b]` is a bound on every panel, and the composite
certificate of `PanelRule` applies with the constant bounder `C`.

## Main results

* `iteratedDerivWithin_Icc_of_subset` (all `n`, all nested intervals): the derivative within a
  subinterval is the derivative within the interval.
* `IteratedDerivativeBounderOn.ofBound` (construction): the bounder that reports one bound `C`
  on every panel.
* `PanelRule.norm_integral_sub_uniformCompositeValue_le` (all panel rules, all `N ≥ 1`): the
  composite rule on `N` equal panels has error at most `C (b-a)ᵐ⁺¹/(D Nᵐ)`.

## Relations

`PanelRule.composite` and `QuadratureCert.uniformCompositeOfOrder` take a bounder and a
constant that dominates it. `PanelRule.norm_integral_sub_uniformCompositeValue_le` is their case
of a constant bounder, stated as one inequality. `NewtonCotesSeven` uses it for the composite
seven-point rule.

## What stays open

Nothing here uses a sharper bound on a panel than the global one. Adaptive rules keep using
bounders.
-/

@[expose] public section

open MeasureTheory Set

namespace CAS.Continuum

/-- For `f` of class `Cⁿ` on `[a,b]` and a nondegenerate subinterval `[l,r]`, the `n`-th
derivative of `f` within `[l,r]` is its `n`-th derivative within `[a,b]`, at every point of
`[l,r]`. -/
theorem iteratedDerivWithin_Icc_of_subset {f : ℝ → ℝ} {n : ℕ} {a b l r x : ℝ} (hlr : l < r)
    (hsub : Icc l r ⊆ Icc a b) (hf : ContDiffOn ℝ n f (Icc a b)) (hx : x ∈ Icc l r) :
    iteratedDerivWithin n f (Icc l r) x = iteratedDerivWithin n f (Icc a b) x := by
  have hab : a < b := (hsub (left_mem_Icc.mpr hlr.le)).1.trans_lt
    (hlr.trans_le (hsub (right_mem_Icc.mpr hlr.le)).2)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hlr) (uniqueDiffOn_Icc hab) hf hx]

/-- The bounder that reports the same bound `C` of `‖f⁽ⁿ⁾‖` on every panel of `[a,b]`, for `f`
of class `Cⁿ` on `[a,b]` with `‖f⁽ⁿ⁾‖ ≤ C` there. -/
noncomputable def IteratedDerivativeBounderOn.ofBound {n : ℕ} {f : ℝ → ℝ} {a b C : ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hC : ∀ x ∈ Icc a b, ‖iteratedDerivWithin n f (Icc a b) x‖ ≤ C) :
    IteratedDerivativeBounderOn n f (Icc a b) where
  bound := fun _ _ ↦ C
  sound := fun hlr hsub x hx ↦ by
    change ‖iteratedDerivWithin n f (Icc _ _) x‖ ≤ C
    rw [iteratedDerivWithin_Icc_of_subset hlr hsub hf hx]
    exact hC x (hsub hx)

/-- **Composite error from one derivative bound.** For a panel rule of order `m` with
denominator `D`, `f` of class `Cᵐ` on `[a,b]` with `‖f⁽ᵐ⁾‖ ≤ C` there, and `N ≥ 1` equal panels,
the composite rule has error at most `C (b-a)ᵐ⁺¹/(D Nᵐ)`. -/
theorem PanelRule.norm_integral_sub_uniformCompositeValue_le {m : ℕ} (R : PanelRule m)
    {f : ℝ → ℝ} {a b C : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (hf : ContDiffOn ℝ m f (Icc a b))
    (hC : ∀ x ∈ Icc a b, ‖iteratedDerivWithin m f (Icc a b) x‖ ≤ C) :
    ‖(∫ x in a..b, f x) - uniformCompositeValue R.rule f N a b‖ ≤
      C * (b - a) ^ (m + 1) / (R.denominator * (N : ℝ) ^ m) :=
  (R.composite hab hN hf (.ofBound hf hC) fun _ _ ↦ le_rfl).sound

end CAS.Continuum
