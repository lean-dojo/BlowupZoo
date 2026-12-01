/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public import CAS.Numerics.SignedPolynomial

/-!
# From signed products to the rational moment calculation

The packed check proves an identity over the integers. Dividing by the common
source and moment denominators recovers the rational convolution used in the
analytic error bound. Zero padding is part of each input check.
-/

@[expose] public section

open CAS.Numerics

open Polynomial DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- A checked source table is precisely the candidate's centered coefficient polynomial. -/
theorem rationalPolynomial_source_eq (r : Fin 4) (a : CoefficientTree 13)
    (h : a.check (sourceEntryCheck r) 0 = true) :
    rationalPolynomial sourceDenominator a =
      Polynomial.ofFn 8000 (fun i ↦ candidateCenteredCoefficients 0 i r) := by
  ext i
  rw [rationalPolynomial_coeff]
  by_cases hi : i < 8000
  · have hib : i < 2 ^ 13 := by omega
    rw [ite_eq_left hib, sourceEntryCheck_sound r a h i hib, ite_eq_left hi,
      ofFn_coeff_eq_val_of_lt _ hi]
    exact (sourceNumerator_eq r ⟨i, hi⟩).symm
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
    split_ifs with hib
    · rw [sourceEntryCheck_sound r a h i hib, ite_eq_right hi]
      simp
    · rfl

/-- A checked kernel table is precisely the rational moment-center polynomial. -/
theorem rationalPolynomial_kernel_eq (r : Fin 4) (a : CoefficientTree 15)
    (h : a.check (kernelEntryCheck r) 0 = true) :
    rationalPolynomial kernelDenominator a =
      Polynomial.ofFn 24000 (MomentTable.kernel r) := by
  ext i
  rw [rationalPolynomial_coeff]
  by_cases hi : i < 24000
  · have hib : i < 2 ^ 15 := by omega
    rw [ite_eq_left hib, kernelEntryCheck_sound r a h i hib, ite_eq_left hi,
      ofFn_coeff_eq_val_of_lt _ hi]
    exact (kernelNumerator_eq r ⟨i, hi⟩).symm
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
    split_ifs with hib
    · rw [kernelEntryCheck_sound r a h i hib, ite_eq_right hi]
      simp
    · rfl

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
