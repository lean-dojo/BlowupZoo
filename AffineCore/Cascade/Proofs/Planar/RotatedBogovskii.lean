/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Proofs.Planar.BogovskiiOperator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

public import AffineCore.Design.Statement.Planar
import BoussinesqBlowup.CurlInversion.Basic
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds

/-!
# Lemma 3.1 (d): the curl inverse `Rc`

The operator `Rc φ₀ E = (bogB φ₀ E)^⊥` inverts the curl on even functions of mean zero: for `E` of
class `C^k`, even, of mean zero and vanishing outside radius `R`, `Rc φ₀ E` is odd, has curl `E`,
vanishes outside radius `max R (1/2)` and has `C^k` norm at most `CkR φ₀ k R` times that of `E`
(`RotatedBogovskiiStatement.proof`). It follows from part (c) by rotating the Bogovskii field, and
the parity comes from the radial symmetry of `φ₀`. The construction uses `Rc` to build the velocity
force from the vorticity residual.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff

namespace AffineCore.Planar

namespace RotatedBogovskiiStatement

open BoussinesqBlowup

/-- A radial function is even. -/
private theorem radial_even (φ₀ : R2 → ℝ) (hφ : IsRadial φ₀) (y : R2) : φ₀ (-y) = φ₀ y :=
  hφ (-y) y (norm_neg y)

/-- For radial `φ₀`, the scalar kernel is unchanged when both `x` and `z` change sign. -/
private theorem kerScalar_neg_neg (φ₀ : R2 → ℝ) (hφ : IsRadial φ₀) (x z : R2) :
    kerScalar φ₀ (-x) (-z) = kerScalar φ₀ x z := by
  unfold kerScalar
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ ?_)
  have h : -x + (s - 1) • (-z) = -(x + (s - 1) • z) := by
    rw [smul_neg, neg_add]
  rw [h, radial_even φ₀ hφ]

/-- For radial `φ₀`, the vector kernel changes sign when both `x` and `z` change sign. -/
private theorem kerK_neg_neg (φ₀ : R2 → ℝ) (hφ : IsRadial φ₀) (x z : R2) :
    kerK φ₀ (-x) (-z) = -kerK φ₀ x z := by
  unfold kerK
  rw [kerScalar_neg_neg φ₀ hφ, smul_neg]

/-- For radial `φ₀` and even `E`, the Bogovskii field is odd. -/
private theorem bogB_neg (φ₀ : R2 → ℝ) (hφ : IsRadial φ₀) (E : R2 → ℝ) (hE : ∀ x : R2, E (-x) = E x)
    (x : R2) : bogB φ₀ E (-x) = -bogB φ₀ E x := by
  unfold bogB
  rw [← integral_neg_eq_self (fun z ↦ E (-x - z) • kerK φ₀ (-x) z) volume, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ ?_))
  have h : -x - -z = -(x - z) := by abel
  simp only [h, hE, kerK_neg_neg φ₀ hφ, smul_neg]

/-- The rotation by a right angle commutes with negation. -/
private theorem perp_neg (v : R2) : Mat2.perp (-v) = -Mat2.perp v := by
  ext i
  fin_cases i <;> simp [Mat2.perp, e]

/-- The rotation by a right angle sends `0` to `0`. -/
private theorem perp_zero : Mat2.perp (0 : R2) = 0 := by
  ext i
  fin_cases i <;> simp [Mat2.perp]

/-- The `C^k` norm of `-g` equals that of `g`. -/
private theorem cnorm_neg (k : ℕ) (g : R2 → ℝ) : cnorm k (fun y ↦ -g y) = cnorm k g := by
  simp only [cnorm, Analysis.cnormOn,
      Planar.SubstNormBoundsStatement.e33_iterPartial_neg, nnNorm_neg]

end RotatedBogovskiiStatement

open BoussinesqBlowup Planar.RotatedBogovskiiStatement in
/-- Lemma 3.1 (d), from part (c). For a unit bump `φ₀` and `E` of class `C^k`, even, of mean zero
and vanishing outside radius `R`, the field `Rc φ₀ E` is odd, has curl `E` when `k ≥ 1`, vanishes
outside radius `max R (1/2)`, and each coordinate has `C^k` norm at most `CkR φ₀ k R ‖E‖_{C^k}`. -/
theorem RotatedBogovskiiStatement.proof : RotatedBogovskiiStatement := by
  intro φ₀ hφ k R E hR hEk hER hEeven hEint
  obtain ⟨_, _, _, hsupp, hbound, hdiv⟩ := BogovskiiOperatorStatement.proof φ₀ hφ k R E hR hEk hER
  have hrad : IsRadial φ₀ := hφ.2.1
  refine ⟨fun x ↦ ?_, fun hk x ↦ ?_, fun x hx ↦ ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · change Mat2.perp (bogB φ₀ E (-x)) = -Mat2.perp (bogB φ₀ E x)
    rw [bogB_neg φ₀ hrad E hEeven x, perp_neg]
  · have h1 : curl2 (Rc φ₀ E) x = div2 (bogB φ₀ E) x := CurlInversion.curl_Jrot_eq_div (bogB φ₀ E) x
    rw [h1, hdiv hk x, hEint, zero_mul, sub_zero]
  · change Mat2.perp (bogB φ₀ E x) = 0
    rw [hsupp x hx, perp_zero]
  · have hfun : (fun x ↦ (Rc φ₀ E x) 0) = fun x ↦ -(fun y ↦ (bogB φ₀ E y) 1) x := by
      funext x
      exact (Mat2.perp_coord (bogB φ₀ E x)).1
    rw [hfun, cnorm_neg]
    exact hbound 1
  · have hfun : (fun x ↦ (Rc φ₀ E x) 1) = fun y ↦ (bogB φ₀ E y) 0 := by
      funext x
      exact (Mat2.perp_coord (bogB φ₀ E x)).2
    rw [hfun]
    exact hbound 0

end AffineCore.Planar
