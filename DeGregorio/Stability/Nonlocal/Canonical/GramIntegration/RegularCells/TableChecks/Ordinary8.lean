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
# Ball checks of the ordinary signed Gram rows 6336 to 7127

The ordinary rows `6336` to `7127` (panels `6352` to `7143`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `6336` to `6467` pass the ball check. -/
private theorem ordinary_rows_checked_6336 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6336 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6468` to `6599` pass the ball check. -/
private theorem ordinary_rows_checked_6468 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6468 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6600` to `6731` pass the ball check. -/
private theorem ordinary_rows_checked_6600 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6600 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6732` to `6863` pass the ball check. -/
private theorem ordinary_rows_checked_6732 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6732 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6864` to `6995` pass the ball check. -/
private theorem ordinary_rows_checked_6864 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6864 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6996` to `7127` pass the ball check. -/
private theorem ordinary_rows_checked_6996 :
    natAll 132 (fun k ↦ ordinaryBallCheck (6996 + k)) = true := by
  cega [fast]

/-- The ordinary rows `6336` to `7127` pass the ball check. -/
theorem ordinaryBallCheck_of_range_8 {k : ℕ} (h₁ : 6336 ≤ k) (h₂ : k < 7128) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 6468 with h | h
  · exact natAll_range_spec ordinary_rows_checked_6336 (by omega) (by omega)
  rcases Nat.lt_or_ge k 6600 with h | h
  · exact natAll_range_spec ordinary_rows_checked_6468 (by omega) (by omega)
  rcases Nat.lt_or_ge k 6732 with h | h
  · exact natAll_range_spec ordinary_rows_checked_6600 (by omega) (by omega)
  rcases Nat.lt_or_ge k 6864 with h | h
  · exact natAll_range_spec ordinary_rows_checked_6732 (by omega) (by omega)
  rcases Nat.lt_or_ge k 6996 with h | h
  · exact natAll_range_spec ordinary_rows_checked_6864 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_6996 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
