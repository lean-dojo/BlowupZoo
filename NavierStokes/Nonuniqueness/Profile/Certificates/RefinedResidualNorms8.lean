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
# Norm bounds of the factors 24 to 25 of the refined candidate

The weighted sums of the absolute data slots of these factor tables are at most the stored
bounds (`cega [fast]`, one kernel declaration per factor).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For factors `24 ≤ t < 26`, the weighted absolute sum of the refined `224`-bit
coefficient numerators, with weights `residualNormWeightβ t` and `residualNormWeightθ t`, is at
most `refinedNormBound t`. There are `150` angular columns and `1200` rows (`1201` for polar
factors `8 ≤ t < 15`). A factor-norm upper bound is obtained by dividing this numerator by
`2^(120 + residualNormShift t)`, with shift `600` for `t < 15` and `0` otherwise. -/
theorem refinedNormBounds_range8 : RangeAll (fun t : Fin 26 ↦
    residualNormNumerator 1200 refinedRadialRow refinedPolarRow refinedSwirlRow refinedPressureRow
      t ≤ refinedNormBound t) 24 2 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
