/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ThetaNodeRows
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.ThetaNodeRows -- shake: keep

/-!
# The stored cosine rows at the `θ` nodes

Every stored row of the cosine values of the frequencies `i < 302` at the `613` nodes equals
its definition from the stored table, checked with `cega [fast]`
(`thetaCosLiteral_check`), so each slot of a stored row is the stored table entry
(`signedSlot_thetaCosLiteral`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Each of the `302` stored cosine rows equals its packed definition on the `613` nodes
`θ_n = n π / 1224`. The row of frequency `i` selects table index `i*n mod 2448`, rebiasing
`64`-bit offset words into signed `352`-bit slots while retaining scale `2^62`. -/
theorem thetaCosLiteral_check (i : Fin 302) :
    slot (352 * 613) i thetaCosLiteral = thetaCosRow i := by
  revert i
  cega [fast, batch := 16]

/-- Slot `n` of the stored row of frequency `i` is the stored cosine entry of index
`i n` modulo `2448`. -/
theorem signedSlot_thetaCosLiteral (i : Fin 302) {n : ℕ} (hn : n < 613) :
    signedSlot 352 n (slot (352 * 613) i thetaCosLiteral) =
      (pairedWordEntry trigTableWords612 ⟨i * n % (4 * 612),
        Nat.lt_succ_of_lt (Nat.mod_lt _ (by norm_num))⟩).1 := by
  rw [thetaCosLiteral_check]
  exact signedSlot_thetaCosRow i hn

end NavierStokes.SpectralProfile
