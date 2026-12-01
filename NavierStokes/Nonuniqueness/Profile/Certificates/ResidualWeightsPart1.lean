/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualWeights
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.ResidualWeights -- shake: keep

/-!
# The stored sine-weight bounds of the residual rule, nodes 307 to 612

Each stored bound in this range equals its definition from the stored cosines, checked with
`cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- At angular indices `307 ≤ n < 613`, the stored `128`-bit weight numerator
is exactly `sinWeightUpper 612 100 thetaCosWord n`, computed from the stored cosines.
The corresponding rational weight bound has denominator `612 * 2^100`; the local range
index is relative to `307`. -/
theorem thetaWeight_range1 :
    RangeAll (fun n : Fin 613 ↦ thetaWeight n = sinWeightUpper 612 100 thetaCosWord n) 307 306 := by
  unfold RangeAll
  cega [fast, batch := 16]

end NavierStokes.SpectralProfile
