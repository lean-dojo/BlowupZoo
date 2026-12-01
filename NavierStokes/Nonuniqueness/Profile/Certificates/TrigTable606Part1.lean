/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableData
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableData -- shake: keep

/-!
# The stored table at the `β` nodes of the residual rule, indices 1213 to 2424

Each stored entry in this range equals `trigTable 606 62`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Stored indices `1213 ≤ k < 2425` decode exactly to `trigTable 606 62 k`:
cosine then sine in `64`-bit words with offset `2^63`, at scale `2^62` and phase `k π / 1212`.
The local range index is relative to `1213`, within the full `2425`-entry table. -/
theorem trigTableWords606_range1 :
    RangeAll (fun k : Fin (4 * 606 + 1) ↦ pairedWordEntry trigTableWords606 k =
      trigTable 606 62 k) 1213 1212 := by
  unfold RangeAll
  cega [fast, batch := 128]

end NavierStokes.SpectralProfile
