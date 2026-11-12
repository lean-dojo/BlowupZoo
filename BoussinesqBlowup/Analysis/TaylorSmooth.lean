/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import BoussinesqBlowup.Analysis.CNorm.ConstMul

/-!
# Taylor polynomials are smooth

`LA12_iii_tTsmooth_aux3` records that the Taylor polynomial at the origin of any planar function is
a smooth function, being a combination of monomials.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- The Taylor polynomial of degree `k` at the origin of any planar function is smooth. -/
theorem LA12_iii_tTsmooth_aux3 (k : ℕ) (g : ℝ^2 → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (taylorTrunc k g) := by
  rw [taylorTrunc_eq_sum_monom]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ const_mul_monom_contDiff _ _ _

end BoussinesqBlowup.Analysis
