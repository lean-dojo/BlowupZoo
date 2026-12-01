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
# Weight sums of the factors of the refined candidate

The products of the weight sums of the 26 factors are at most the stored bounds (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For all `26` factors, the product of the radial and angular weight sums is at most
`refinedDeltaBound t`: `150` angular weights and `1200` radial weights (`1201` for polar factors).
These are integer products; their factor-table normalization is `2^(residualNormShift t)`,
with shift `600` for `t < 15` and `0` otherwise. -/
theorem refinedDeltaBounds_check : RangeAll (fun t : Fin 26 ↦
    residualNormDelta 1200 t ≤ refinedDeltaBound t) 0 26 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
