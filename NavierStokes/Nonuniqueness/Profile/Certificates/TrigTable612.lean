/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable612Part0
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable612Part1

/-!
# The stored table at the `θ` nodes of the residual rule

The two checked ranges cover every index, so every stored entry equals `trigTable 612 62` and
the stored integers are within `1` of `2 ^ 62 cos (k π / 1224)` and `2 ^ 62 sin (k π / 1224)`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `2449` stored cosine/sine pairs, decoded from `64`-bit words with offset `2^63`,
are exactly `trigTable 612 62 k`. Their scale is `2^62` and phase is `k π / 1224`;
this equality identifies the integer table used by its trigonometric soundness theorem. -/
theorem trigTableWords612_eq :
    ∀ k : Fin (4 * 612 + 1), pairedWordEntry trigTableWords612 k = trigTable 612 62 k := by
  have h := rangeAll_append trigTableWords612_range0 trigTableWords612_range1
  exact forall_of_rangeAll h

/-- At every stored index `k < 2449`, the decoded cosine and sine integers differ by at
most `1` from `2^62` times the real values at phase `k π / 1224`. Equivalently, after division
by `2^62`, both absolute approximation errors are at most `2^-62`. -/
theorem trigTableWords612_sound (k : Fin (4 * 612 + 1)) :
    |((pairedWordEntry trigTableWords612 k).1 : ℝ) -
        2 ^ 62 * Real.cos (k * Real.pi / (2 * 612))| ≤ 1 ∧
      |((pairedWordEntry trigTableWords612 k).2 : ℝ) -
        2 ^ 62 * Real.sin (k * Real.pi / (2 * 612))| ≤ 1 :=
  pairedWordEntry_trigTable_sound (by norm_num) trigTableWords612_eq k

end NavierStokes.SpectralProfile
