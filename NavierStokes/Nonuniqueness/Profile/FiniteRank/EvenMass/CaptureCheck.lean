/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.MapData
public import CAS.Numerics.MapNormChecks

/-!
# The capture check of the even fields

The `LDLᵀ` check `evenCapture_ldlt` certifies that `Z Zᵀ`, scaled by the capture eigenvalues,
dominates the center of the ball Gram matrix of the capture vectors plus `19 · 2^-14 I`
(kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics

set_option maxRecDepth 100000 in
/-- The stored LDLᵀ data certify the capture-map residual matrix with the `19 * 2^(-14)` margin for
the ball Gram center. -/
theorem evenCapture_ldlt : ldltCheck (captureMapMatrix (fun j k ↦ evenMapZ j k) evenMapLam
    evenGramCenter 40 108 60 14) evenCaptureFactor evenCaptureWeights
    (2 * 108 + 2 * 40) 0 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
