/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableData1806
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableData1806 -- shake: keep

/-!
# The stored table at the `β` nodes of the odd-field residual rules, indices 6025 to 7224

Each stored entry in this range equals `trigTable 1806 62`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Stored indices `6025 ≤ k < 7225` decode exactly to `trigTable 1806 62 k`:
cosine then sine in `64`-bit words with offset `2^63`, at scale `2^62` and phase `k π / 3612`.
The local range index is relative to `6025`, within the full `7225`-entry table. -/
theorem trigTableWords1806_range5 :
    RangeAll (fun k : Fin (4 * 1806 + 1) ↦ pairedWordEntry trigTableWords1806 k =
      trigTable 1806 62 k) 6025 1200 := by
  unfold RangeAll
  cega [fast, batch := 128]

end NavierStokes.SpectralProfile
