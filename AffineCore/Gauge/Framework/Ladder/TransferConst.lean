/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.Ladders
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Combining three constant sequences

`constOfRecord C₁ C₂ C₃` is the pointwise maximum of three constant sequences, with the facts that
it dominates each, keeps the value `1` at zero, is a constant sequence when `C₁` is, and is monotone
when all three are.
-/

public section

namespace AffineCore

namespace TimeRegularity

/-- The pointwise maximum of three sequences. -/
@[expose] def constOfRecord (C₁ C₂ C₃ : ℕ → ℝ) (b : ℕ) : ℝ := max (C₁ b) (max (C₂ b) (C₃ b))

/-- `C₁` is below the maximum. -/
theorem left_le_constOfRecord (C₁ C₂ C₃ : ℕ → ℝ) (b : ℕ) : C₁ b ≤ constOfRecord C₁ C₂ C₃ b :=
  le_max_left _ _

/-- `C₂` is below the maximum. -/
theorem mid_le_constOfRecord (C₁ C₂ C₃ : ℕ → ℝ) (b : ℕ) : C₂ b ≤ constOfRecord C₁ C₂ C₃ b :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `C₃` is below the maximum. -/
theorem right_le_constOfRecord (C₁ C₂ C₃ : ℕ → ℝ) (b : ℕ) : C₃ b ≤ constOfRecord C₁ C₂ C₃ b :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The maximum is `1` at zero when all three are. -/
theorem constOfRecord_zero {C₁ C₂ C₃ : ℕ → ℝ} (h₁ : C₁ 0 = 1) (h₂ : C₂ 0 = 1) (h₃ : C₃ 0 = 1) :
    constOfRecord C₁ C₂ C₃ 0 = 1 := by cas

/-- The maximum is a constant sequence when `C₁` is. -/
theorem isConstSeq_constOfRecord {C₁ C₂ C₃ : ℕ → ℝ} (h₁ : Ladders.IsConstSeq C₁) :
    Ladders.IsConstSeq (constOfRecord C₁ C₂ C₃) :=
  fun b ↦ (h₁ b).trans (left_le_constOfRecord C₁ C₂ C₃ b)

/-- The maximum is nonnegative when `C₁` is a constant sequence. -/
theorem constOfRecord_nonneg {C₁ C₂ C₃ : ℕ → ℝ} (h₁ : Ladders.IsConstSeq C₁) (b : ℕ) :
    0 ≤ constOfRecord C₁ C₂ C₃ b :=
  zero_le_one.trans (isConstSeq_constOfRecord h₁ b)

/-- The maximum of monotone sequences is monotone. -/
theorem monotone_constOfRecord {C₁ C₂ C₃ : ℕ → ℝ} (h₁ : Monotone C₁) (h₂ : Monotone C₂)
    (h₃ : Monotone C₃) : Monotone (constOfRecord C₁ C₂ C₃) :=
  fun _ _ hab ↦ max_le_max (h₁ hab) (max_le_max (h₂ hab) (h₃ hab))

end TimeRegularity

end AffineCore
