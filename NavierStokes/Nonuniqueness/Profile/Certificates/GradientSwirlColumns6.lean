/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientColumnSums
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.GradientColumnSums -- shake: keep

/-!
# Gradient column sums, swirl output columns 138 to 149

The kernel recomputes the weighted sums of the cells of these columns and compares them with the
stored ones (`gradientSwirlColumnCheck`, one column per check).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

private theorem gradientSwirlColumnCheck_6_fin (c : Fin 12) :
    gradientSwirlColumnCheck (c + 138) = true := by
  revert c
  cega [fast, batch := 1]

/-- For swirl output columns `138 ≤ c < 150`, the stored signed
`1200`-bit integers equal `∑ i < 1203, |cell(e,c,i)| i^a` for `a < 3` and
`3` entries: `(2,0), (0,2), (1,2)`.
The angular output frequency is `2c + 1` and the radial frequency is `2i`. -/
theorem gradientSwirlColumnCheck_6 {c : ℕ} (h₁ : 138 ≤ c) (h₂ : c < 150) :
    gradientSwirlColumnCheck c = true := by
  have h := gradientSwirlColumnCheck_6_fin ⟨c - 138, by omega⟩
  simp only at h
  rwa [Nat.sub_add_cancel h₁] at h

end NavierStokes.SpectralProfile
