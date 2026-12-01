/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualData
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualData -- shake: keep

/-!
# Rows 600 to 1200 of the refined polar data rows

Each stored polar row passes the stencil check against the radial rows and has entries at most
`2 ^ 125` (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CompactifiedTrig

/-- For polar rows `600 ≤ m < 1201` and all `l < 150`, the signed `224`-bit
numerators satisfy `|2 μ_l p_m + 3 x_m + m x_(m-1) - (m+1) x_(m+1)| ≤ μ_l`, where
`μ_l = (2l+2)(2l+3)` and radial coefficients are zero outside `m < 1200`.
The polar numerators are bounded by `2^125` in absolute value, at coefficient scale `2^120`;
the local range index is relative to row `600`. -/
theorem refinedPolarRows_range1 : RangeAll (fun m : Fin (1200 + 1) ↦
    (polarStencilCheck 224 224 1200 150 refinedRadialRow refinedPolarRow m &&
      guardRowCheck (refinedPolarRow m)) = true) 600 601 := by
  unfold RangeAll
  cega [fast, batch := 20]

end NavierStokes.SpectralProfile
