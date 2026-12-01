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
# Iterated partials on an open set

The iterated partial derivatives of a function that is `C^n` on an open set are smooth there, of
order `n` minus the length of the word (`iterPartial_contDiffOn`). The time regularity estimates of
the Euler ring use it.
-/

public section

set_option autoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- On an open set where `u` is `C^n`, an iterated partial derivative along a word `w` is `C^k`
whenever `|w| + k ≤ n`. -/
theorem iterPartial_contDiffOn {U : Set (ℝ^2)} (hU : IsOpen U) {n : ℕ} {u : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ n u U)
    (w : List (Fin 2)) (k : ℕ) (hk : w.length + k ≤ n) :
      ContDiffOn ℝ k (iteratedPartialDeriv w u) U := by
  induction w generalizing k with
  | nil =>
      simp only [List.length_nil, zero_add] at hk
      exact hu.of_le (by exact_mod_cast hk)
  | cons i w ih =>
      have h' : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (iteratedPartialDeriv w u) U :=
        ih (k + 1) (by simp only [List.length_cons] at hk; omega)
      change ContDiffOn ℝ k (fun x ↦
          fderiv ℝ (iteratedPartialDeriv w u) x (EuclideanSpace.single i (1 : ℝ))) U
      exact (h'.fderiv_of_isOpen hU (m := k) (by norm_cast)).clm_apply contDiffOn_const

end BoussinesqBlowup.Analysis
