/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableData304
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableData304 -- shake: keep

/-!
# The stored table at the `β` nodes of the odd-field energy rules

Every stored entry equals `trigTable 304 62` (one checked range, `cega [fast]`), so the stored
integers are within `1` of `2 ^ 62 cos (k π / 608)` and `2 ^ 62 sin (k π / 608)`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Stored indices `0 ≤ k < 1217` decode exactly to `trigTable 304 62 k`:
cosine then sine in `64`-bit words with offset `2^63`, at scale `2^62` and phase `k π / 608`.
The local range index is relative to `0`, within the full `1217`-entry table. -/
theorem trigTableWords304_range :
    RangeAll (fun k : Fin (4 * 304 + 1) ↦ pairedWordEntry trigTableWords304 k =
      trigTable 304 62 k) 0 1217 := by
  unfold RangeAll
  cega [fast, batch := 128]

/-- All `1217` stored cosine/sine pairs, decoded from `64`-bit words with offset `2^63`,
are exactly `trigTable 304 62 k`. Their scale is `2^62` and phase is `k π / 608`;
this equality identifies the integer table used by its trigonometric soundness theorem. -/
theorem trigTableWords304_eq :
    ∀ k : Fin (4 * 304 + 1), pairedWordEntry trigTableWords304 k = trigTable 304 62 k :=
  forall_of_rangeAll trigTableWords304_range

end NavierStokes.SpectralProfile
