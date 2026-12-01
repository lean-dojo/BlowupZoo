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
# Ball checks of the ordinary signed Gram rows 2376 to 3167

The ordinary rows `2376` to `3167` (panels `2392` to `3183`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `2376` to `2507` pass the ball check. -/
private theorem ordinary_rows_checked_2376 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2376 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2508` to `2639` pass the ball check. -/
private theorem ordinary_rows_checked_2508 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2508 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2640` to `2771` pass the ball check. -/
private theorem ordinary_rows_checked_2640 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2640 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2772` to `2903` pass the ball check. -/
private theorem ordinary_rows_checked_2772 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2772 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2904` to `3035` pass the ball check. -/
private theorem ordinary_rows_checked_2904 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2904 + k)) = true := by
  cega [fast]

/-- The ordinary rows `3036` to `3167` pass the ball check. -/
private theorem ordinary_rows_checked_3036 :
    natAll 132 (fun k ↦ ordinaryBallCheck (3036 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2376` to `3167` pass the ball check. -/
theorem ordinaryBallCheck_of_range_3 {k : ℕ} (h₁ : 2376 ≤ k) (h₂ : k < 3168) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 2508 with h | h
  · exact natAll_range_spec ordinary_rows_checked_2376 (by omega) (by omega)
  rcases Nat.lt_or_ge k 2640 with h | h
  · exact natAll_range_spec ordinary_rows_checked_2508 (by omega) (by omega)
  rcases Nat.lt_or_ge k 2772 with h | h
  · exact natAll_range_spec ordinary_rows_checked_2640 (by omega) (by omega)
  rcases Nat.lt_or_ge k 2904 with h | h
  · exact natAll_range_spec ordinary_rows_checked_2772 (by omega) (by omega)
  rcases Nat.lt_or_ge k 3036 with h | h
  · exact natAll_range_spec ordinary_rows_checked_2904 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_3036 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
