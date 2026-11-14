/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Hypotheses

public import AffineCore.Cascade.Framework.Coefficients
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The amplitude matrix

The antidiagonal matrices `antidiag a b = [[0, a], [b, 0]]` and the time-dependent amplitude matrix
`ampMatrix a b`, the matrix of the linear system `Θ' = a Ω`, `Ω' = b Θ` of a layer's amplitudes. Its
derivatives are taken entrywise (`iteratedDeriv_ampMatrix`) and its norm is at most `|a| + |b|`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2 e)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- The matrix unit with a one in the top right corner. -/
@[expose] def E01 : Mat2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 0)
/-- The matrix unit with a one in the bottom left corner. -/
@[expose] def E10 : Mat2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 1)

/-- `E01 v = v_1 e_0`. -/
@[simp] private theorem E01_apply (v : R2) : E01 v = v 1 • e 0 := by rfl
/-- `E10 v = v_0 e_1`. -/
@[simp] private theorem E10_apply (v : R2) : E10 v = v 0 • e 1 := by rfl

/-- The antidiagonal matrix `[[0, a], [b, 0]]`. -/
@[expose] def antidiag (a b : ℝ) : Mat2 := a • E01 + b • E10

/-- `antidiag a b v = (a v_1) e_0 + (b v_0) e_1`. -/
theorem antidiag_apply (a b : ℝ) (v : R2) : antidiag a b v = (a * v 1) • e 0 +
    (b * v 0) • e 1 := by
  simp [antidiag, smul_smul]

/-- `‖antidiag a b‖ ≤ |a| + |b|`. -/
theorem norm_antidiag_le (a b : ℝ) : ‖antidiag a b‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v ↦ ?_)
  rw [antidiag_apply]
  have h0 := BoussinesqBlowup.abs_apply_le_norm v 0
  have h1 := BoussinesqBlowup.abs_apply_le_norm v 1
  calc ‖(a * v 1) • e 0 + (b * v 0) • e 1‖ ≤ ‖(a * v 1) • e 0‖ + ‖(b * v 0) • e 1‖ :=
        norm_add_le _ _
    _ = |a| * |v 1| + |b| * |v 0| := by
        simp [norm_smul, e]
    _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
        (mul_le_mul_of_nonneg_left h0 (abs_nonneg b))
    _ = (|a| + |b|) * ‖v‖ := by ring

/-- The amplitude matrix `t ↦ antidiag (a t) (b t)`. -/
@[expose] def ampMatrix (a b : ℝ → ℝ) : ℝ → Mat2 := fun t ↦ antidiag (a t) (b t)

/-- The amplitude matrix as `a E01 + b E10`. -/
theorem ampMatrix_eq (a b : ℝ → ℝ) : ampMatrix a b = fun t ↦ a t • E01 + b t • E10 := by rfl

/-- Iterated derivatives of the amplitude matrix are taken entrywise on an open set. -/
theorem iteratedDeriv_ampMatrix {S : Set ℝ} (hS : IsOpen S) {a b : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a S)
    (hb : ContDiffOn ℝ ∞ b S) (j : ℕ) :
    EqOn (iteratedDeriv j (ampMatrix a b)) (fun t ↦
      antidiag (iteratedDeriv j a t) (iteratedDeriv j b t)) S := by
  induction j generalizing a b with
  | zero => intro t _; simp [ampMatrix]
  | succ j ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hja : ContDiffOn ℝ ∞ (iteratedDeriv j a) S := contDiffOn_iteratedDeriv_of_isOpen hS ha j
    have hjb : ContDiffOn ℝ ∞ (iteratedDeriv j b) S := contDiffOn_iteratedDeriv_of_isOpen hS hb j
    have hda : DifferentiableAt ℝ (iteratedDeriv j a) t :=
      (hja.contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)
    have hdb : DifferentiableAt ℝ (iteratedDeriv j b) t :=
      (hjb.contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)
    have hev : iteratedDeriv j (ampMatrix a b) =ᶠ[𝓝 t]
        fun t ↦ antidiag (iteratedDeriv j a t) (iteratedDeriv j b t) :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds ht) (ih ha hb)
    rw [hev.deriv_eq]
    have h : HasDerivAt (fun t ↦ antidiag (iteratedDeriv j a t) (iteratedDeriv j b t))
        (antidiag (deriv (iteratedDeriv j a) t) (deriv (iteratedDeriv j b) t)) t := by
      unfold antidiag
      exact (hda.hasDerivAt.smul_const E01).add (hdb.hasDerivAt.smul_const E10)
    exact h.deriv

/-- The amplitude matrix is smooth when `a` and `b` are. -/
theorem contDiffOn_ampMatrix {S : Set ℝ} {a b : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a S)
    (hb : ContDiffOn ℝ ∞ b S) :
    ContDiffOn ℝ ∞ (ampMatrix a b) S :=
  (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)

end AffineCore.Framework.Cascade
