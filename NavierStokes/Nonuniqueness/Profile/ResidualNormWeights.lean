/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorNorms
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows
public import CAS.Numerics.WeightedAbsSums

/-!
# Natural-number weights of the factor norms for `L = 150`

The angular norms of the factor bounds (`radialAngularNorm`, `polarAngularNorm`) are natural
numbers over `2 ^ 600` for `L = 150`, computed from the stored central binomial coefficients
(`radialAngularNumerator`, `polarAngularNumerator`; `radialAngularNorm_eq`,
`polarAngularNorm_eq`). With `sum_abs_mul_eq_weightedAbsSum` the bound of every factor table
becomes one natural-number sum over the packed data rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CompactifiedTrig Finset

/-- The numerator of `radialAngularNorm 150 l` over `2 ^ 600`. -/
def radialAngularNumerator (l : ℕ) : ℕ := natSum 151 fun j ↦ conversionNumeratorFast 150 l j

/-- The numerator of `polarAngularNorm 150 l` over `2 ^ 600`. -/
def polarAngularNumerator (l : ℕ) : ℕ :=
  natSum 151 fun j ↦ Nat.mul (Nat.mul 2 j) (conversionNumeratorFast 150 l j)

private theorem conversionNumeratorFast_eq' {l j : ℕ} (hl : l < 150) (hj : j < 151) :
    conversionNumeratorFast 150 l j = conversionNumerator 150 l j :=
  conversionNumeratorFast_eq (fun n hn ↦ centralBinomLiteral_check ⟨n, hn⟩) (by omega)

/-- For the 150-mode basis, the radial angular coefficient budget is its integer numerator divided
by `2^600`. -/
theorem radialAngularNorm_eq {l : ℕ} (hl : l < 150) :
    radialAngularNorm 150 l = (radialAngularNumerator l : ℝ) / 2 ^ (4 * 150) := by
  rw [radialAngularNorm, radialAngularNumerator, natSum_eq_sum, Nat.cast_sum, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((conversionNumeratorFast 150 l j : ℕ) : ℝ) /
      2 ^ (4 * 150)) 151]
  exact sum_congr rfl fun j _ ↦ by rw [conversionNumeratorFast_eq' hl j.isLt]

/-- For the 150-mode basis, the polar angular coefficient budget is its integer numerator divided by
`2^600`. -/
theorem polarAngularNorm_eq {l : ℕ} (hl : l < 150) :
    polarAngularNorm 150 l = (polarAngularNumerator l : ℝ) / 2 ^ (4 * 150) := by
  rw [polarAngularNorm, polarAngularNumerator, natSum_eq_sum, Nat.cast_sum, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((Nat.mul (Nat.mul 2 j)
      (conversionNumeratorFast 150 l j) : ℕ) : ℝ) / 2 ^ (4 * 150)) 151]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [conversionNumeratorFast_eq' hl j.isLt, Nat.mul_eq, Nat.mul_eq]
  generalize (2 : ℝ) ^ (4 * 150) = D
  push_cast
  ring

end NavierStokes.SpectralProfile
