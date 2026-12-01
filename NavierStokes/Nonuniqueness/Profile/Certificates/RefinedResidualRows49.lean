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
# Rows 735 to 749 of the residual rule of the refined candidate

Each row check in this range holds, one kernel declaration per row (`cega [fast]`),
checked one after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For refined radial-node indices `735 ≤ j < 738`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `735`. -/
theorem refinedResidualRows_range245 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 735 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `738 ≤ j < 741`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `738`. -/
theorem refinedResidualRows_range246 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 738 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `741 ≤ j < 744`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `741`. -/
theorem refinedResidualRows_range247 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 741 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `744 ≤ j < 747`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `744`. -/
theorem refinedResidualRows_range248 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 744 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `747 ≤ j < 750`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `747`. -/
theorem refinedResidualRows_range249 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 747 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
