/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right.Data
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right.Data

/-!
# Blocks 0 to 39 of the endpoint derivative sum at `10`

These blocks of the endpoint derivative sum at `10` are checked with grid balls.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right

open CAS.Numerics

private theorem checked_0 :
    natAll 5 (fun k ↦ blockCheck (0 + k)) = true := by
  cega [fast]

private theorem checked_1 :
    natAll 5 (fun k ↦ blockCheck (5 + k)) = true := by
  cega [fast]

private theorem checked_2 :
    natAll 5 (fun k ↦ blockCheck (10 + k)) = true := by
  cega [fast]

private theorem checked_3 :
    natAll 5 (fun k ↦ blockCheck (15 + k)) = true := by
  cega [fast]

private theorem checked_4 :
    natAll 5 (fun k ↦ blockCheck (20 + k)) = true := by
  cega [fast]

private theorem checked_5 :
    natAll 5 (fun k ↦ blockCheck (25 + k)) = true := by
  cega [fast]

private theorem checked_6 :
    natAll 5 (fun k ↦ blockCheck (30 + k)) = true := by
  cega [fast]

private theorem checked_7 :
    natAll 5 (fun k ↦ blockCheck (35 + k)) = true := by
  cega [fast]

/-- Blocks `0` to `39` pass `blockCheck`. -/
theorem blockCheck_range_0 {b : ℕ} (h₁ : 0 ≤ b) (h₂ : b < 40) :
    blockCheck b = true := by
  by_cases h0 : b < 5
  · exact natAll_range_spec checked_0 (by omega) (by omega)
  by_cases h1 : b < 10
  · exact natAll_range_spec checked_1 (by omega) (by omega)
  by_cases h2 : b < 15
  · exact natAll_range_spec checked_2 (by omega) (by omega)
  by_cases h3 : b < 20
  · exact natAll_range_spec checked_3 (by omega) (by omega)
  by_cases h4 : b < 25
  · exact natAll_range_spec checked_4 (by omega) (by omega)
  by_cases h5 : b < 30
  · exact natAll_range_spec checked_5 (by omega) (by omega)
  by_cases h6 : b < 35
  · exact natAll_range_spec checked_6 (by omega) (by omega)
  exact natAll_range_spec checked_7 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right
