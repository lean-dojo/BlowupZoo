/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Error
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.JetPolynomials

/-!
# Log-moment error for the constant third spline jet

The third derivative of each cubic is six times its last centered coefficient.
The existing source checks therefore bound its mass without another replay.
The same checked log moments give an error below `10⁻¹⁵` at every direct and
reflected target midpoint.
-/

@[expose] public section

open PDE.Analysis CAS.Splines DeGregorio.Profiles
open CAS.Analysis
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.MomentTable (kernel kernel_error)
open scoped BigOperators

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

/-- The third spline jet is constant on each source panel. -/
theorem candidateCenteredCoefficients_three (i : Fin 8000) :
    candidateCenteredCoefficients 3 i =
      ![6 * candidateCenteredCoefficients 0 i 3, 0, 0, 0] := by
  change differentiateCubicCoefficients (candidateCenteredCoefficients 2 i) = _
  rw [candidateCenteredCoefficients_two]
  funext r
  fin_cases r <;> simp [differentiateCubicCoefficients]

/-- The checked cubic source column bounds every third-jet coefficient. -/
theorem coefficient_le (r : Fin 4) (i : Fin 8000) :
    |(candidateCenteredCoefficients 3 i r : ℝ)| ≤ 168 := by
  have h := sourceCoefficient_le 3 i
  norm_num [sourceBound] at h
  have hr : |(candidateCenteredCoefficients 0 i 3 : ℝ)| ≤ 28 := by exact_mod_cast h
  rw [candidateCenteredCoefficients_three]
  fin_cases r <;> norm_num [abs_mul]
  linarith

/-- The mass estimate includes all 8000 source panels. -/
private theorem coefficient_mass_le (r : Fin 4) :
    (∑ i : Fin 8000, |(candidateCenteredCoefficients 3 i r : ℝ)|) ≤ 1344000 := by
  calc
    _ ≤ ∑ _i : Fin 8000, (168 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ coefficient_le r i
    _ = 1344000 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num

/-- The third-jet source convolution includes all certified moment-rounding errors. -/
theorem midpointSum_error (reflected : Bool) (j : Fin 8000) :
    |(∑ i : Fin 8000,
        polynomialLogPanel (Polynomial.derivative^[3]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
          (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) -
      ∑ r : Fin 4,
        (Polynomial.ofFn 8000 (fun i ↦ (candidateCenteredCoefficients 3 i r : ℝ)) *
          Polynomial.ofFn 24000 (fun i ↦ (kernel r i : ℝ))).coeff
          (momentProductIndex reflected j)| < 1 / 10 ^ 15 := by
  refine (candidateMidpointSum_error 3 reflected j
    (fun r i ↦ (kernel r i : ℝ))
    (fun r ↦ (storedMomentRadius r : ℝ)) kernel_error).trans_lt ?_
  calc
    _ ≤ ∑ r : Fin 4, (1344000 : ℝ) * (storedMomentRadius r : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_right (coefficient_mass_le r)
      unfold storedMomentRadius
      positivity
    _ < 1 / 10 ^ 15 := by
      norm_num [Fin.sum_univ_succ, storedMomentRadius]

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
