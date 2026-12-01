/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram -- shake: keep

/-!
# Rows 1785 to 1799 of the residual rule of the refined candidate

Each row check in this range holds, one kernel declaration per row (`cega [fast]`),
checked one after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For refined radial-node indices `1785 ≤ j < 1788`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1785`. -/
theorem refinedResidualRows_range595 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1785 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1788 ≤ j < 1791`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1788`. -/
theorem refinedResidualRows_range596 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1788 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1791 ≤ j < 1794`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1791`. -/
theorem refinedResidualRows_range597 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1791 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1794 ≤ j < 1797`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1794`. -/
theorem refinedResidualRows_range598 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1794 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1797 ≤ j < 1800`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1797`. -/
theorem refinedResidualRows_range599 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1797 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
