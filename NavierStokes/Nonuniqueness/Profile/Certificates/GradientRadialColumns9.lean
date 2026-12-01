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
# Gradient column sums, radial output columns 78 to 87

The kernel recomputes the weighted sums of the cells of these columns and compares them with the
stored ones (`gradientRadialColumnCheck`, one column per check).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

private theorem gradientRadialColumnCheck_9_fin (c : Fin 10) :
    gradientRadialColumnCheck (c + 78) = true := by
  revert c
  cega [fast, batch := 1]

/-- For radial output columns `78 ≤ c < 88`, the stored signed
`1200`-bit integers equal `∑ i < 1203, |cell(e,c,i)| i^a` for `a < 3` and
`5` entries: `(0,0), (1,0), (0,1), (1,1), (2,2)`.
The angular output frequency is `2c` and the radial frequency is `2i`. -/
theorem gradientRadialColumnCheck_9 {c : ℕ} (h₁ : 78 ≤ c) (h₂ : c < 88) :
    gradientRadialColumnCheck c = true := by
  have h := gradientRadialColumnCheck_9_fin ⟨c - 78, by omega⟩
  simp only at h
  rwa [Nat.sub_add_cancel h₁] at h

end NavierStokes.SpectralProfile
