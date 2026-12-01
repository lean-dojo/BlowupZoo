/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Compensation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import CAS.Analysis.SpecialFunctions.Trigonometric.MultipleAngle

/-!
# Continuum radial derivative bounds for the compensation entries

Every derivative order has a finite absolute frequency-moment bound. The
source's unit radial variable is physical radius divided by `32`, so its
spectral argument is `π/2` times that variable. These estimates bound the
smooth spectral entries; they make no differentiability claim across the
physical cutoff and do not assume the published bound-table proposals.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators ContDiff

/-- The source radial frequency of each independent symmetric matrix entry. -/
def compensationRadialFrequency (slot : Fin 6) (m : ℕ) : ℝ :=
  ![2 * (m : ℝ) + 1, 2 * (m : ℝ) + 1, 2 * (m : ℝ) + 2,
    2 * (m : ℝ) + 1, 2 * (m : ℝ) + 2, 2 * (m : ℝ) + 2] slot

/-- All compensation radial frequencies are positive. -/
theorem compensationRadialFrequency_pos (slot : Fin 6) (m : ℕ) :
    0 < compensationRadialFrequency slot m := by
  fin_cases slot <;> dsimp [compensationRadialFrequency] <;> positivity

/-- Every spectral radial basis derivative is bounded by the corresponding frequency power. -/
theorem abs_iteratedDeriv_compensationRadialMode_le
    (slot : Fin 6) (m k : ℕ) (t : ℝ) :
    |iteratedDeriv k (compensationRadialMode slot m) t| ≤
      compensationRadialFrequency slot m ^ k := by
  fin_cases slot <;> dsimp [compensationRadialMode, compensationRadialFrequency]
  all_goals first
    | exact CAS.Analysis.abs_iteratedDeriv_cos_mul_le k _ t (by positivity)
    | exact CAS.Analysis.abs_iteratedDeriv_sin_mul_le k _ t (by positivity)

/-- The absolute frequency moment for the `k`th spectral radial derivative. -/
def CompensationCoefficients.radialDerivativeBudget {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L,
    |Q.coefficient slot m l| * compensationRadialFrequency slot m ^ k

/-- Frequency-moment budgets are nonnegative. -/
theorem CompensationCoefficients.radialDerivativeBudget_nonneg {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) :
    0 ≤ Q.radialDerivativeBudget slot k := by
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro l _
  exact mul_nonneg (abs_nonneg _) (pow_nonneg (compensationRadialFrequency_pos slot m).le _)

private theorem CompensationCoefficients.contDiff_radial_summand {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (m : Fin M) (l : Fin L) (θ : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ Q.coefficient slot m l *
      compensationRadialMode slot m t * compensationAngularMode slot l θ) :=
  (contDiff_const.mul (contDiff_compensationRadialMode slot m)).mul contDiff_const

/-- Absolute frequency moments bound every continuum spectral radial derivative. -/
theorem CompensationCoefficients.abs_iteratedDeriv_normalizedEntry_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) (t θ : ℝ) :
    |iteratedDeriv k (fun s ↦ Q.normalizedEntry slot s θ) t| ≤
      Q.radialDerivativeBudget slot k := by
  have hs (m : Fin M) : ContDiff ℝ ∞ (fun s ↦ ∑ l : Fin L,
      Q.coefficient slot m l * compensationRadialMode slot m s *
        compensationAngularMode slot l θ) :=
    ContDiff.sum fun l _ ↦ Q.contDiff_radial_summand slot m l θ
  unfold normalizedEntry
  rw [iteratedDeriv_fun_sum (fun m _ ↦ (contDiff_infty.mp (hs m) k).contDiffAt)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [iteratedDeriv_fun_sum (fun l _ ↦
    (contDiff_infty.mp (Q.contDiff_radial_summand slot m l θ) k).contDiffAt)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field, abs_mul, abs_mul]
  calc
    _ ≤ (|Q.coefficient slot m l| * compensationRadialFrequency slot m ^ k) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (abs_iteratedDeriv_compensationRadialMode_le slot m k t) (abs_nonneg _))
        (abs_compensationAngularMode_le_one slot l θ) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (pow_nonneg (compensationRadialFrequency_pos slot m).le _))
    _ = _ := mul_one _

/-- The source bound table differentiates in unit radius `ρ = physical_radius / 32`. -/
def CompensationCoefficients.unitRadialEntry {M L : ℕ} (Q : CompensationCoefficients M L)
    (slot : Fin 6) (ρ θ : ℝ) : ℝ :=
  Q.normalizedEntry slot (Real.pi / 2 * ρ) θ

/-- Below the physical cutoff, the entry agrees with the source's unit-radius representation. -/
theorem CompensationCoefficients.sphericalEntry_eq_unitRadialEntry {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) {r : ℝ} (hr : r ≤ 32) (θ : ℝ) :
    Q.sphericalEntry slot r θ = Q.unitRadialEntry slot (r / 32) θ := by
  unfold sphericalEntry unitRadialEntry
  rw [ite_eq_left hr]
  congr 1
  ring

end NavierStokes.SpectralProfile
