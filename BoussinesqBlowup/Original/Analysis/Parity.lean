/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Analysis.Kit

/-!
# Even derivatives of odd functions vanish at the origin

For an odd planar function every partial derivative of even order is again odd, so it vanishes
at the origin. `R3_even_derivs_vanish_Ck` proves this for `C^k` functions and mixed partials of
order `2 j ≤ k`, and `R3_even_derivs_vanish` for smooth functions and every even order. The odd
layers of the construction therefore have Taylor polynomials at the origin with odd terms only.
-/

public section

set_option autoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- For an odd `C^k` planar function, every mixed partial `∂₀^l ∂₁^(2j-l) ρ` of even order
`2 j ≤ k` vanishes at the origin. -/
private theorem R3_even_derivs_vanish_Ck (k : ℕ) (ρ : ℝ^2 → ℝ) (hρ : ContDiff ℝ k ρ)
    (hodd : IsOdd ρ) (j l : ℕ)
    (hj : 2 * j ≤ k) (hl : l ≤ 2 * j) : mixedPartial l (2 * j - l) ρ 0 = 0 :=
  mixedPartial_zero_of_isOdd hρ hodd l (2 * j - l) (by omega)
    ((Nat.add_sub_cancel' hl).symm ▸ even_two_mul j)

/-- For an odd smooth planar function, every mixed partial of even order vanishes at the origin. -/
theorem R3_even_derivs_vanish (ρ : ℝ^2 → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hodd : IsOdd ρ) (j l : ℕ)
    (hl : l ≤ 2 * j) : mixedPartial l (2 * j - l) ρ 0 = 0 := by
  have hle : ((2 * j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  exact R3_even_derivs_vanish_Ck (2 * j) ρ (hρ.of_le hle) hodd j l le_rfl hl

end BoussinesqBlowup.Analysis
