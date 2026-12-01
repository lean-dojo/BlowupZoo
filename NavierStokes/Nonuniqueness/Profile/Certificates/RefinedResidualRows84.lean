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
# Rows 1260 to 1274 of the residual rule of the refined candidate

Each row check in this range holds, one kernel declaration per row (`cega [fast]`),
checked one after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For refined radial-node indices `1260 ≤ j < 1263`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1260`. -/
theorem refinedResidualRows_range420 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1260 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1263 ≤ j < 1266`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1263`. -/
theorem refinedResidualRows_range421 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1263 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1266 ≤ j < 1269`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1266`. -/
theorem refinedResidualRows_range422 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1266 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1269 ≤ j < 1272`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1269`. -/
theorem refinedResidualRows_range423 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1269 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1272 ≤ j < 1275`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1272`. -/
theorem refinedResidualRows_range424 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1272 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
