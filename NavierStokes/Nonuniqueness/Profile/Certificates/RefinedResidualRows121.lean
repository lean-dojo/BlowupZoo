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
# Rows 1815 to 1829 of the residual rule of the refined candidate

Each row check in this range holds, one kernel declaration per row (`cega [fast]`),
checked one after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For refined radial-node indices `1815 ≤ j < 1818`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1815`. -/
theorem refinedResidualRows_range605 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1815 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1818 ≤ j < 1821`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1818`. -/
theorem refinedResidualRows_range606 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1818 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1821 ≤ j < 1824`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1821`. -/
theorem refinedResidualRows_range607 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1821 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1824 ≤ j < 1827`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1824`. -/
theorem refinedResidualRows_range608 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1824 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- For refined radial-node indices `1827 ≤ j < 1830`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range's local index is added to `1827`. -/
theorem refinedResidualRows_range609 :
    RangeAll (fun j : Fin (2406 + 1) ↦ refinedResidualRowCheck j = true) 1827 3 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
