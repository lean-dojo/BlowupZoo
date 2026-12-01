/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Legendre.CosineExpansion

/-!
# The zonal harmonics of the ball bases as cosine series

For every degree `l ≤ 99`, which covers the degrees of the even and odd ball bases, the cosine
coefficients of `PDE.Analysis.SpecialFunctions.Legendre.CosineSeries` sum to one (a finite check in
the kernel), so the zonal harmonic is its cosine series without normalization:
`S_{2N} (θ) = ∑ⱼ c_j cos (2jθ)` and `S_{2N+1} (θ) = ∑ⱼ c_j cos ((2j + 1) θ)` with positive
coefficients (`zonalHarmonic_even_eq_series`, `zonalHarmonic_odd_eq_series`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Analysis PDE.Analysis.SpecialFunctions

/-- The even cosine coefficients of degree `2N ≤ 98` sum to one. -/
theorem sum_evenCosineCoefficient_eq_one :
    ∀ N < 50, ∑ j ∈ Finset.range (N + 1), evenCosineCoefficient N j = 1 := by
  decide +kernel

/-- The odd cosine coefficients of degree `2N + 1 ≤ 99` sum to one. -/
theorem sum_oddCosineCoefficient_eq_one :
    ∀ N < 50, ∑ j ∈ Finset.range (N + 1), oddCosineCoefficient N j = 1 := by
  decide +kernel

/-- `S_{2N} (θ) = ∑ⱼ c_j cos (2jθ)` for `N < 50`. -/
theorem zonalHarmonic_even_eq_series {N : ℕ} (hN : N < 50) (θ : ℝ) :
    zonalHarmonic (2 * N) θ =
      ∑ j ∈ Finset.range (N + 1), (evenCosineCoefficient N j : ℝ) * Real.cos ((2 * j : ℕ) * θ) := by
  have h : ∑ j ∈ Finset.range (N + 1), (evenCosineCoefficient N j : ℝ) = 1 := by
    exact_mod_cast sum_evenCosineCoefficient_eq_one N hN
  rw [zonalHarmonic_even_eq, h, div_one]

/-- `S_{2N+1} (θ) = ∑ⱼ c_j cos ((2j + 1) θ)` for `N < 50`. -/
theorem zonalHarmonic_odd_eq_series {N : ℕ} (hN : N < 50) (θ : ℝ) :
    zonalHarmonic (2 * N + 1) θ =
      ∑ j ∈ Finset.range (N + 1), (oddCosineCoefficient N j : ℝ) *
        Real.cos ((2 * j + 1 : ℕ) * θ) := by
  have h : ∑ j ∈ Finset.range (N + 1), (oddCosineCoefficient N j : ℝ) = 1 := by
    exact_mod_cast sum_oddCosineCoefficient_eq_one N hN
  rw [zonalHarmonic_odd_eq, h, div_one]

end NavierStokes.Nonuniqueness.Ball
