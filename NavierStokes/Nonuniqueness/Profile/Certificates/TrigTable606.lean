/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable606Part0
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable606Part1

/-!
# The stored table at the `β` nodes of the residual rule

The two checked ranges cover every index, so every stored entry equals `trigTable 606 62` and
the stored integers are within `1` of `2 ^ 62 cos (k π / 1212)` and `2 ^ 62 sin (k π / 1212)`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `2425` stored cosine/sine pairs, decoded from `64`-bit words with offset `2^63`,
are exactly `trigTable 606 62 k`. Their scale is `2^62` and phase is `k π / 1212`;
this equality identifies the integer table used by its trigonometric soundness theorem. -/
theorem trigTableWords606_eq :
    ∀ k : Fin (4 * 606 + 1), pairedWordEntry trigTableWords606 k = trigTable 606 62 k := by
  have h := rangeAll_append trigTableWords606_range0 trigTableWords606_range1
  exact forall_of_rangeAll h

/-- At every stored index `k < 2425`, the decoded cosine and sine integers differ by at
most `1` from `2^62` times the real values at phase `k π / 1212`. Equivalently, after division
by `2^62`, both absolute approximation errors are at most `2^-62`. -/
theorem trigTableWords606_sound (k : Fin (4 * 606 + 1)) :
    |((pairedWordEntry trigTableWords606 k).1 : ℝ) -
        2 ^ 62 * Real.cos (k * Real.pi / (2 * 606))| ≤ 1 ∧
      |((pairedWordEntry trigTableWords606 k).2 : ℝ) -
        2 ^ 62 * Real.sin (k * Real.pi / (2 * 606))| ≤ 1 :=
  pairedWordEntry_trigTable_sound (by norm_num) trigTableWords606_eq k

end NavierStokes.SpectralProfile
