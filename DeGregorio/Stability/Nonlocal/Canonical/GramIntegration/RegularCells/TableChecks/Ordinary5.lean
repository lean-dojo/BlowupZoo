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
# Ball checks of the ordinary signed Gram rows 3960 to 4751

The ordinary rows `3960` to `4751` (panels `3976` to `4767`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `3960` to `4091` pass the ball check. -/
private theorem ordinary_rows_checked_3960 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3960 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4092` to `4223` pass the ball check. -/
private theorem ordinary_rows_checked_4092 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4092 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4224` to `4355` pass the ball check. -/
private theorem ordinary_rows_checked_4224 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4224 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4356` to `4487` pass the ball check. -/
private theorem ordinary_rows_checked_4356 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4356 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4488` to `4619` pass the ball check. -/
private theorem ordinary_rows_checked_4488 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4488 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4620` to `4751` pass the ball check. -/
private theorem ordinary_rows_checked_4620 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4620 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3960` to `4751` pass the ball check. -/
theorem ordinaryBallCheck_of_range_5 {k : ℕ} (h₁ : 3960 ≤ k) (h₂ : k < 4752) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 4092 with h | h
  · exact natAll_range_spec ordinary_rows_checked_3960 (by omega) (by omega)
  rcases Nat.lt_or_ge k 4224 with h | h
  · exact natAll_range_spec ordinary_rows_checked_4092 (by omega) (by omega)
  rcases Nat.lt_or_ge k 4356 with h | h
  · exact natAll_range_spec ordinary_rows_checked_4224 (by omega) (by omega)
  rcases Nat.lt_or_ge k 4488 with h | h
  · exact natAll_range_spec ordinary_rows_checked_4356 (by omega) (by omega)
  rcases Nat.lt_or_ge k 4620 with h | h
  · exact natAll_range_spec ordinary_rows_checked_4488 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_4620 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
