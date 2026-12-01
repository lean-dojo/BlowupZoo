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
# Rows 75 to 89 of the residual rule of the refined candidate

Each row check in this range holds, one kernel declaration per row (`cega [fast]`),
checked one after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For refined radial-node indices `75 ≤ j < 78`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `75`. -/
theorem refinedResidualRows_range25 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 75 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `78 ≤ j < 81`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `78`. -/
theorem refinedResidualRows_range26 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 78 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `81 ≤ j < 84`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `81`. -/
theorem refinedResidualRows_range27 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 81 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `84 ≤ j < 87`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `84`. -/
theorem refinedResidualRows_range28 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 84 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `87 ≤ j < 90`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `87`. -/
theorem refinedResidualRows_range29 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 87 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
