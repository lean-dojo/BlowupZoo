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
# Ball checks of the ordinary signed Gram rows 4752 to 5543

The ordinary rows `4752` to `5543` (panels `4768` to `5559`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `4752` to `4883` pass the ball check. -/
private theorem ordinary_rows_checked_4752 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4752 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4884` to `5015` pass the ball check. -/
private theorem ordinary_rows_checked_4884 :
    natAll 132 (fun k ↦ ordinaryBallCheck (4884 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5016` to `5147` pass the ball check. -/
private theorem ordinary_rows_checked_5016 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5016 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5148` to `5279` pass the ball check. -/
private theorem ordinary_rows_checked_5148 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5148 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5280` to `5411` pass the ball check. -/
private theorem ordinary_rows_checked_5280 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5280 + k)) = true := by
  cega [fast]

/-- The ordinary rows `5412` to `5543` pass the ball check. -/
private theorem ordinary_rows_checked_5412 :
    natAll 132 (fun k ↦ ordinaryBallCheck (5412 + k)) = true := by
  cega [fast]

/-- The ordinary rows `4752` to `5543` pass the ball check. -/
theorem ordinaryBallCheck_of_range_6 {k : ℕ} (h₁ : 4752 ≤ k) (h₂ : k < 5544) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 4884 with h | h
  · exact natAll_range_spec ordinary_rows_checked_4752 (by omega) (by omega)
  rcases Nat.lt_or_ge k 5016 with h | h
  · exact natAll_range_spec ordinary_rows_checked_4884 (by omega) (by omega)
  rcases Nat.lt_or_ge k 5148 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5016 (by omega) (by omega)
  rcases Nat.lt_or_ge k 5280 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5148 (by omega) (by omega)
  rcases Nat.lt_or_ge k 5412 with h | h
  · exact natAll_range_spec ordinary_rows_checked_5280 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_5412 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
