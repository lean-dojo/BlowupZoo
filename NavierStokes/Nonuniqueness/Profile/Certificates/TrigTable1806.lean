/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806Part0
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806Part1
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806Part2
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806Part3
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806Part4
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806Part5

/-!
# The stored table at the `β` nodes of the odd-field residual rules

The six checked ranges cover every index, so every stored entry equals `trigTable 1806 62` and
the stored integers are within `1` of `2 ^ 62 cos (k π / 3612)` and `2 ^ 62 sin (k π / 3612)`,
the `β` nodes `j π / 3612` of the odd-field residual rules.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `7225` stored cosine/sine pairs, decoded from `64`-bit words with offset `2^63`,
are exactly `trigTable 1806 62 k`. Their scale is `2^62` and phase is `k π / 3612`;
this equality identifies the integer table used by its trigonometric soundness theorem. -/
theorem trigTableWords1806_eq :
    ∀ k : Fin (4 * 1806 + 1), pairedWordEntry trigTableWords1806 k = trigTable 1806 62 k := by
  have h01 := rangeAll_append trigTableWords1806_range0 trigTableWords1806_range1
  have h02 := rangeAll_append h01 trigTableWords1806_range2
  have h03 := rangeAll_append h02 trigTableWords1806_range3
  have h04 := rangeAll_append h03 trigTableWords1806_range4
  have h := rangeAll_append h04 trigTableWords1806_range5
  exact forall_of_rangeAll h

/-- At every stored index `k < 7225`, the decoded cosine and sine integers differ by at
most `1` from `2^62` times the real values at phase `k π / 3612`. Equivalently, after division
by `2^62`, both absolute approximation errors are at most `2^-62`. -/
theorem trigTableWords1806_sound (k : Fin (4 * 1806 + 1)) :
    |((pairedWordEntry trigTableWords1806 k).1 : ℝ) -
        2 ^ 62 * Real.cos (k * Real.pi / (2 * 1806))| ≤ 1 ∧
      |((pairedWordEntry trigTableWords1806 k).2 : ℝ) -
        2 ^ 62 * Real.sin (k * Real.pi / (2 * 1806))| ≤ 1 :=
  pairedWordEntry_trigTable_sound (by norm_num) trigTableWords1806_eq k

end NavierStokes.SpectralProfile
