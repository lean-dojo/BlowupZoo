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
# The stored table at the `β` nodes of the residual rule for `M = 1200`, indices 8250 to 9624

Each stored entry in this range equals `trigTable 2406 62`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Stored indices `8250 ≤ k < 9625` decode exactly to `trigTable 2406 62 k`:
cosine then sine in `64`-bit words with offset `2^63`, at scale `2^62` and phase `k π / 4812`.
The local range index is relative to `8250`, within the full `9625`-entry table. -/
theorem trigTableWords2406_range6 :
    RangeAll (fun k : Fin (4 * 2406 + 1) ↦ pairedWordEntry trigTableWords2406 k =
      trigTable 2406 62 k) 8250 1375 := by
  unfold RangeAll
  cega [fast, batch := 128]

end NavierStokes.SpectralProfile
