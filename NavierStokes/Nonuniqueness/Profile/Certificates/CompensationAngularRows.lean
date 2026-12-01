/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationInterpolation
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData

/-!
# Exact angular frequencies for compensation row certificates

The natural frequencies `compensationAngularFrequencyNat` retain the constant
diagonal modes and the distinct odd sine basis of `A13`. They are used before
casting the exact rational coefficient moments to the real continuum bounds.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- Exact natural angular frequencies agree with the real spectral frequencies. -/
theorem cast_compensationAngularFrequencyNat (slot : Fin 6) (l : ℕ) :
    (compensationAngularFrequencyNat slot l : ℝ) = compensationAngularFrequency slot l := by
  fin_cases slot <;> simp [compensationAngularFrequencyNat, compensationAngularFrequency]

end NavierStokes.SpectralProfile
