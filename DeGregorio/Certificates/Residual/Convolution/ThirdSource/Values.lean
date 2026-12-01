/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Error
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product.Checked
public import CAS.Continuum.IntervalRefinement

/-!
# Certified third-jet source sums at all target midpoints

One additional product of existing arrays supplies the logarithmic convolution
of the piecewise constant third spline jet. The factor six comes from exact
differentiation. These enclosures concern the source integral; differentiating
the velocity curvature also produces boundary logarithms and a support rational
term, which must be retained separately.
-/

@[expose] public section

open CAS.Numerics

open Polynomial PDE.Analysis DeGregorio.Profiles
open CAS.Analysis
open CAS.Continuum RationalInterval
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.MomentTable (kernel)
open scoped BigOperators

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

/-- Read the third-jet source sum from the single checked product. -/
def value (reflected : Bool) (j : Fin 8000) : ℚ :=
  6 * (signedCoefficient (Product.data.lookup (momentProductIndex reflected j)) : ℚ) /
    (sourceDenominator * kernelDenominator)

/-- The constant third jet reduces its four polynomial products to one checked column. -/
private theorem sum_coeff_eq (i : ℕ) (hi : i < 32768) :
    (∑ r : Fin 4,
      (Polynomial.ofFn 8000 (fun j ↦ candidateCenteredCoefficients 3 j r) *
        Polynomial.ofFn 24000 (kernel r)).coeff i) =
      6 * (signedCoefficient (Product.data.lookup i) : ℚ) /
        (sourceDenominator * kernelDenominator) := by
  -- The four columns are combined for arbitrary data first. Rewriting the certified data in place
  -- makes the kernel compare products of the certified polynomials, which does not end when the
  -- bodies of Mathlib's definitions are visible.
  have key : ∀ (F : Fin 4 → Fin 8000 → ℚ) (G : Fin 8000 → ℚ) (K : Fin 4 → ℚ[X]),
      (∀ j, F 0 j = 6 * G j) → (∀ j, F 1 j = 0) → (∀ j, F 2 j = 0) → (∀ j, F 3 j = 0) →
      ∑ r : Fin 4, (Polynomial.ofFn 8000 (F r) * K r).coeff i =
        (C 6 * (Polynomial.ofFn 8000 G * K 0)).coeff i := by
    intro F G K h0 h1 h2 h3
    have hz : Polynomial.ofFn 8000 (fun _ ↦ (0 : ℚ)) = 0 := Polynomial.ofFn_zero 8000
    rw [Fin.sum_univ_four, show F 0 = fun j ↦ 6 * G j from funext h0,
      show F 1 = fun _ ↦ 0 from funext h1, show F 2 = fun _ ↦ 0 from funext h2,
      show F 3 = fun _ ↦ 0 from funext h3, ofFn_mul_scalar, mul_assoc, hz]
    simp only [zero_mul, coeff_zero, add_zero]
  refine (key (fun r j ↦ candidateCenteredCoefficients 3 j r)
    (fun j ↦ candidateCenteredCoefficients 0 j 3) (fun r ↦ Polynomial.ofFn 24000 (kernel r))
    (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)).trans ?_
  · rw [candidateCenteredCoefficients_three, Matrix.cons_val_zero]
  · rw [candidateCenteredCoefficients_three, Matrix.cons_val_one, Matrix.cons_val_zero]
  · rw [candidateCenteredCoefficients_three, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · rw [candidateCenteredCoefficients_three, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.tail_cons, Matrix.head_cons]
  beta_reduce
  rw [Product.rational_mul_eq, coeff_C_mul, rationalPolynomial_coeff,
    ite_eq_left (show i < 2 ^ 15 from hi)]
  cas

/-- Casting the product gives the real expression used by the moment-error theorem. -/
private theorem sum_real_coeff_eq (reflected : Bool) (j : Fin 8000) :
    (∑ r : Fin 4,
      (Polynomial.ofFn 8000 (fun i ↦ (candidateCenteredCoefficients 3 i r : ℝ)) *
        Polynomial.ofFn 24000 (fun i ↦ (kernel r i : ℝ))).coeff
          (momentProductIndex reflected j)) = (value reflected j : ℝ) := by
  have hi : momentProductIndex reflected j < 32768 := by
    unfold momentProductIndex
    split <;> omega
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (sum_coeff_eq _ hi)
  simp only [Rat.cast_sum] at h
  have hm (p q : ℚ[X]) :
      ((p * q).coeff (momentProductIndex reflected j) : ℝ) =
        (p.map (Rat.castHom ℝ) * q.map (Rat.castHom ℝ)).coeff
          (momentProductIndex reflected j) := by
    rw [← Polynomial.map_mul, coeff_map]
    rfl
  simp only [hm, ofFn_map_coefficients] at h
  exact h

/-- The checked value encloses the third-source log integral at every midpoint. -/
private theorem value_error (reflected : Bool) (j : Fin 8000) :
    |(∑ i : Fin 8000,
      polynomialLogPanel
        (Polynomial.derivative^[3] (profilePanel GlobalReplay.candidateSlopes i))
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
        (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) -
      (value reflected j : ℝ)| < 1 / 10 ^ 15 := by
  have h := midpointSum_error reflected j
  rwa [sum_real_coeff_eq] at h

/-- The rational enclosure includes the accumulated log-moment rounding error. -/
def sourceSumInterval (reflected : Bool) (j : Fin 8000) : RationalInterval :=
  (const (value reflected j)).inflate (1 / 10 ^ 15) (by norm_num)

/-- Every direct and reflected third-source enclosure contains its continuum integral. -/
theorem sourceSumInterval_sound (reflected : Bool) (j : Fin 8000) :
    (sourceSumInterval reflected j).MemReal
      (∑ i : Fin 8000,
        polynomialLogPanel (Polynomial.derivative^[3]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
          (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) := by
  apply inflate_sound _ (memReal_const _)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
    (value_error reflected j).le

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
