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
# Gradient column sums, radial output columns 140 to 150

The kernel recomputes the weighted sums of the cells of these columns and compares them with the
stored ones (`gradientRadialColumnCheck`, one column per check).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

private theorem gradientRadialColumnCheck_15_fin (c : Fin 11) :
    gradientRadialColumnCheck (c + 140) = true := by
  revert c
  cega [fast, batch := 1]

/-- For radial output columns `140 ≤ c < 151`, the stored signed
`1200`-bit integers equal `∑ i < 1203, |cell(e,c,i)| i^a` for `a < 3` and
`5` entries: `(0,0), (1,0), (0,1), (1,1), (2,2)`.
The angular output frequency is `2c` and the radial frequency is `2i`. -/
theorem gradientRadialColumnCheck_15 {c : ℕ} (h₁ : 140 ≤ c) (h₂ : c < 151) :
    gradientRadialColumnCheck c = true := by
  have h := gradientRadialColumnCheck_15_fin ⟨c - 140, by omega⟩
  simp only at h
  rwa [Nat.sub_add_cancel h₁] at h

end NavierStokes.SpectralProfile
