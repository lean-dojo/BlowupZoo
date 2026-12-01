/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Ten.Data
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.Residual.Ten.Data

/-!
# Blocks 60 to 79 of the log-panel sum at `x = 10`

These blocks of the reflected log-panel sum at `x = 10` are checked with grid balls.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual

open CAS.Numerics

private theorem checked_0 :
    natAll 5 (fun k ↦ candidateTenBlockCheck (60 + k)) = true := by
  cega [fast]

private theorem checked_1 :
    natAll 5 (fun k ↦ candidateTenBlockCheck (65 + k)) = true := by
  cega [fast]

private theorem checked_2 :
    natAll 5 (fun k ↦ candidateTenBlockCheck (70 + k)) = true := by
  cega [fast]

private theorem checked_3 :
    natAll 5 (fun k ↦ candidateTenBlockCheck (75 + k)) = true := by
  cega [fast]

/-- Blocks `60` to `79` pass `candidateTenBlockCheck`. -/
theorem candidateTenBlockCheck_range_3 {b : ℕ} (h₁ : 60 ≤ b) (h₂ : b < 80) :
    candidateTenBlockCheck b = true := by
  by_cases h0 : b < 65
  · exact natAll_range_spec checked_0 (by omega) (by omega)
  by_cases h1 : b < 70
  · exact natAll_range_spec checked_1 (by omega) (by omega)
  by_cases h2 : b < 75
  · exact natAll_range_spec checked_2 (by omega) (by omega)
  exact natAll_range_spec checked_3 (by omega) (by omega)

end DeGregorio.Certificates.Residual
