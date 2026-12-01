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
# Ball checks of the ordinary signed Gram rows 0 to 791

The ordinary rows `0` to `791` (panels `16` to `807`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `0` to `131` pass the ball check. -/
private theorem ordinary_rows_checked_0 :
    natAll 132 (fun k ↦ ordinaryBallCheck (0 + k)) = true := by
  cega [fast]

/-- The ordinary rows `132` to `263` pass the ball check. -/
private theorem ordinary_rows_checked_132 :
    natAll 132 (fun k ↦ ordinaryBallCheck (132 + k)) = true := by
  cega [fast]

/-- The ordinary rows `264` to `395` pass the ball check. -/
private theorem ordinary_rows_checked_264 :
    natAll 132 (fun k ↦ ordinaryBallCheck (264 + k)) = true := by
  cega [fast]

/-- The ordinary rows `396` to `527` pass the ball check. -/
private theorem ordinary_rows_checked_396 :
    natAll 132 (fun k ↦ ordinaryBallCheck (396 + k)) = true := by
  cega [fast]

/-- The ordinary rows `528` to `659` pass the ball check. -/
private theorem ordinary_rows_checked_528 :
    natAll 132 (fun k ↦ ordinaryBallCheck (528 + k)) = true := by
  cega [fast]

/-- The ordinary rows `660` to `791` pass the ball check. -/
private theorem ordinary_rows_checked_660 :
    natAll 132 (fun k ↦ ordinaryBallCheck (660 + k)) = true := by
  cega [fast]

/-- The ordinary rows `0` to `791` pass the ball check. -/
theorem ordinaryBallCheck_of_range_0 {k : ℕ} (h₁ : 0 ≤ k) (h₂ : k < 792) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 132 with h | h
  · exact natAll_range_spec ordinary_rows_checked_0 (by omega) (by omega)
  rcases Nat.lt_or_ge k 264 with h | h
  · exact natAll_range_spec ordinary_rows_checked_132 (by omega) (by omega)
  rcases Nat.lt_or_ge k 396 with h | h
  · exact natAll_range_spec ordinary_rows_checked_264 (by omega) (by omega)
  rcases Nat.lt_or_ge k 528 with h | h
  · exact natAll_range_spec ordinary_rows_checked_396 (by omega) (by omega)
  rcases Nat.lt_or_ge k 660 with h | h
  · exact natAll_range_spec ordinary_rows_checked_528 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_660 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
