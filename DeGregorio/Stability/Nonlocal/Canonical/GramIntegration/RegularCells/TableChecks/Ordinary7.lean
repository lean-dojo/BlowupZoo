/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.ReplayBalls
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.ReplayBalls

/-!
# Ball checks of the ordinary signed Gram rows 5544 to 6335

The ordinary rows `5544` to `6335` (panels `5560` to `6351`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `5544` to `5675` pass the ball check. -/
private theorem ordinary_rows_checked_5544 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5544 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5676` to `5807` pass the ball check. -/
private theorem ordinary_rows_checked_5676 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5676 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5808` to `5939` pass the ball check. -/
private theorem ordinary_rows_checked_5808 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5808 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5940` to `6071` pass the ball check. -/
private theorem ordinary_rows_checked_5940 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5940 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6072` to `6203` pass the ball check. -/
private theorem ordinary_rows_checked_6072 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6072 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6204` to `6335` pass the ball check. -/
private theorem ordinary_rows_checked_6204 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6204 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5544` to `6335` pass the ball check. -/
theorem ordinaryBallCheck_of_range_7 {k : ℕ} (h₁ : 5544 ≤ k) (h₂ : k < 6336) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 5676 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5544 (by omega) (by omega)
  rcases Nat.lt_or_ge k 5808 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5676 (by omega) (by omega)
  rcases Nat.lt_or_ge k 5940 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5808 (by omega) (by omega)
  rcases Nat.lt_or_ge k 6072 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5940 (by omega) (by omega)
  rcases Nat.lt_or_ge k 6204 with h | h
  · exact natAll_range_spec ordinary_rows_checked_6072 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_6204 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
