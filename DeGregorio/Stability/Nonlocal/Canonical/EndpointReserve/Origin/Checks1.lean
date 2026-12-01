/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Origin.Data
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Origin.Data

/-!
# Blocks 40 to 79 of the endpoint derivative sum at `0`

These blocks of the endpoint derivative sum at `0` are checked with grid balls.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Origin

open CAS.Numerics

private theorem checked_0 :
    natAll 10 (fun k ↦ blockCheck (40 + k)) = true := by
  cega [fast]

private theorem checked_1 :
    natAll 10 (fun k ↦ blockCheck (50 + k)) = true := by
  cega [fast]

private theorem checked_2 :
    natAll 10 (fun k ↦ blockCheck (60 + k)) = true := by
  cega [fast]

private theorem checked_3 :
    natAll 10 (fun k ↦ blockCheck (70 + k)) = true := by
  cega [fast]

/-- Blocks `40` to `79` pass `blockCheck`. -/
theorem blockCheck_range_1 {b : ℕ} (h₁ : 40 ≤ b) (h₂ : b < 80) :
    blockCheck b = true := by
  by_cases h0 : b < 50
  · exact natAll_range_spec checked_0 (by omega) (by omega)
  by_cases h1 : b < 60
  · exact natAll_range_spec checked_1 (by omega) (by omega)
  by_cases h2 : b < 70
  · exact natAll_range_spec checked_2 (by omega) (by omega)
  exact natAll_range_spec checked_3 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Origin
