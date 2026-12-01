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
# Ball checks of the ordinary signed Gram rows 1584 to 2375

The ordinary rows `1584` to `2375` (panels `1600` to `2391`) pass `ordinaryBallCheck`, in ranges of
132 rows.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The ordinary rows `1584` to `1715` pass the ball check. -/
private theorem ordinary_rows_checked_1584 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1584 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1716` to `1847` pass the ball check. -/
private theorem ordinary_rows_checked_1716 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1716 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1848` to `1979` pass the ball check. -/
private theorem ordinary_rows_checked_1848 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1848 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1980` to `2111` pass the ball check. -/
private theorem ordinary_rows_checked_1980 :
    natAll 132 (fun k ↦ ordinaryBallCheck (1980 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2112` to `2243` pass the ball check. -/
private theorem ordinary_rows_checked_2112 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2112 + k)) = true := by
  cega [fast]

/-- The ordinary rows `2244` to `2375` pass the ball check. -/
private theorem ordinary_rows_checked_2244 :
    natAll 132 (fun k ↦ ordinaryBallCheck (2244 + k)) = true := by
  cega [fast]

/-- The ordinary rows `1584` to `2375` pass the ball check. -/
theorem ordinaryBallCheck_of_range_2 {k : ℕ} (h₁ : 1584 ≤ k) (h₂ : k < 2376) :
    ordinaryBallCheck k = true := by
  rcases Nat.lt_or_ge k 1716 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1584 (by omega) (by omega)
  rcases Nat.lt_or_ge k 1848 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1716 (by omega) (by omega)
  rcases Nat.lt_or_ge k 1980 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1848 (by omega) (by omega)
  rcases Nat.lt_or_ge k 2112 with h | h
  · exact natAll_range_spec ordinary_rows_checked_1980 (by omega) (by omega)
  rcases Nat.lt_or_ge k 2244 with h | h
  · exact natAll_range_spec ordinary_rows_checked_2112 (by omega) (by omega)
  exact natAll_range_spec ordinary_rows_checked_2244 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
