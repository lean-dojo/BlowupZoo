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
# Ball checks of the ordinary signed Gram rows 3168 to 3959

The ordinary rows `3168` to `3959` (panels `3184` to `3975`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `3168` to `3299` pass the ball check. -/
private theorem ordinary_rows_checked_3168 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3168 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3300` to `3431` pass the ball check. -/
private theorem ordinary_rows_checked_3300 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3300 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3432` to `3563` pass the ball check. -/
private theorem ordinary_rows_checked_3432 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3432 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3564` to `3695` pass the ball check. -/
private theorem ordinary_rows_checked_3564 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3564 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3696` to `3827` pass the ball check. -/
private theorem ordinary_rows_checked_3696 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3696 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3828` to `3959` pass the ball check. -/
private theorem ordinary_rows_checked_3828 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3828 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3168` to `3959` pass the ball check. -/
theorem ordinaryBallCheck_of_range_4 {k : ℕ} (h₁ : 3168 ≤ k) (h₂ : k < 3960) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 3300 with h | h
  · exact natAll_range_spec ordinary_rows_checked_3168 (by omega) (by omega)
  rcases Nat.lt_or_ge k 3432 with h | h
  · exact natAll_range_spec ordinary_rows_checked_3300 (by omega) (by omega)
  rcases Nat.lt_or_ge k 3564 with h | h
  · exact natAll_range_spec ordinary_rows_checked_3432 (by omega) (by omega)
  rcases Nat.lt_or_ge k 3696 with h | h
  · exact natAll_range_spec ordinary_rows_checked_3564 (by omega) (by omega)
  rcases Nat.lt_or_ge k 3828 with h | h
  · exact natAll_range_spec ordinary_rows_checked_3696 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_3828 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
