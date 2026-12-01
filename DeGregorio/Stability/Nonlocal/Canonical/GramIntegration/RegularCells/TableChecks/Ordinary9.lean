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
# Ball checks of the ordinary signed Gram rows 7128 to 7919

The ordinary rows `7128` to `7919` (panels `7144` to `7935`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `7128` to `7259` pass the ball check. -/
private theorem ordinary_rows_checked_7128 :
    natAll 132 (fun k ↦ ordinaryBallCheck (7128 + k)) = true := by
  cega [fast]

/-- The ordinary rows `7260` to `7391` pass the ball check. -/
private theorem ordinary_rows_checked_7260 :
    natAll 132 (fun k ↦ ordinaryBallCheck (7260 + k)) = true := by
  cega [fast]

/-- The ordinary rows `7392` to `7523` pass the ball check. -/
private theorem ordinary_rows_checked_7392 :
    natAll 132 (fun k ↦ ordinaryBallCheck (7392 + k)) = true := by
  cega [fast]

/-- The ordinary rows `7524` to `7655` pass the ball check. -/
private theorem ordinary_rows_checked_7524 :
    natAll 132 (fun k ↦ ordinaryBallCheck (7524 + k)) = true := by
  cega [fast]

/-- The ordinary rows `7656` to `7787` pass the ball check. -/
private theorem ordinary_rows_checked_7656 :
    natAll 132 (fun k ↦ ordinaryBallCheck (7656 + k)) = true := by
  cega [fast]

/-- The ordinary rows `7788` to `7919` pass the ball check. -/
private theorem ordinary_rows_checked_7788 :
    natAll 132 (fun k ↦ ordinaryBallCheck (7788 + k)) = true := by
  cega [fast]

/-- The ordinary rows `7128` to `7919` pass the ball check. -/
theorem ordinaryBallCheck_of_range_9 {k : ℕ} (h₁ : 7128 ≤ k) (h₂ : k < 7920) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 7260 with h | h
  · exact natAll_range_spec ordinary_rows_checked_7128 (by omega) (by omega)
  rcases Nat.lt_or_ge k 7392 with h | h
  · exact natAll_range_spec ordinary_rows_checked_7260 (by omega) (by omega)
  rcases Nat.lt_or_ge k 7524 with h | h
  · exact natAll_range_spec ordinary_rows_checked_7392 (by omega) (by omega)
  rcases Nat.lt_or_ge k 7656 with h | h
  · exact natAll_range_spec ordinary_rows_checked_7524 (by omega) (by omega)
  rcases Nat.lt_or_ge k 7788 with h | h
  · exact natAll_range_spec ordinary_rows_checked_7656 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_7788 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
