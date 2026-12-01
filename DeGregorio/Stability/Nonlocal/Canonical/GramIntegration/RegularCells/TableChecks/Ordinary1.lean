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
# Ball checks of the ordinary signed Gram rows 792 to 1583

The ordinary rows `792` to `1583` (panels `808` to `1599`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `792` to `923` pass the ball check. -/
private theorem ordinary_rows_checked_792 :
    natAll 132 (fun k ↦ ordinaryBallCheck (792 + k)) = true := by
  cega [fast]

/-- The ordinary rows `924` to `1055` pass the ball check. -/
private theorem ordinary_rows_checked_924 :
    natAll 132 (fun k ↦ ordinaryBallCheck (924 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1056` to `1187` pass the ball check. -/
private theorem ordinary_rows_checked_1056 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1056 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1188` to `1319` pass the ball check. -/
private theorem ordinary_rows_checked_1188 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1188 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1320` to `1451` pass the ball check. -/
private theorem ordinary_rows_checked_1320 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1320 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1452` to `1583` pass the ball check. -/
private theorem ordinary_rows_checked_1452 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1452 + k)) = true := by
  cega [fast]

/-- The ordinary rows `792` to `1583` pass the ball check. -/
theorem ordinaryBallCheck_of_range_1 {k : ℕ} (h₁ : 792 ≤ k) (h₂ : k < 1584) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 924 with h | h
  · exact natAll_range_spec ordinary_rows_checked_792 (by omega) (by omega)
  rcases Nat.lt_or_ge k 1056 with h | h
  · exact natAll_range_spec ordinary_rows_checked_924 (by omega) (by omega)
  rcases Nat.lt_or_ge k 1188 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1056 (by omega) (by omega)
  rcases Nat.lt_or_ge k 1320 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1188 (by omega) (by omega)
  rcases Nat.lt_or_ge k 1452 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1320 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_1452 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
