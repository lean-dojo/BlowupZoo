/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.TableChecks.OriginHigh
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.TableChecks.OriginLow
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.TableChecks.RightHigh
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.TableChecks.RightLow
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs

/-!
# Finite reserve checks for canonical continuum cells

The predicate checks the region, every reciprocal denominator, and the strict
sign of the reserve interval. Its inputs enclose whole closed cells. Replaying
it therefore does more than evaluate the reserve at selected points.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

/-- The complete finite check for a constant-cutoff cell. -/
def CellCheck (i : Fin 8000) (origin : Bool) : Prop :=
  InRegion i origin ∧ (inputs i).Valid origin ∧ 0 < ((inputs i).reserve origin).lo

instance (i : Fin 8000) (origin : Bool) : Decidable (CellCheck i origin) := by
  unfold CellCheck
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
end

/-!
# Certified reserve signs over complete cell ranges

Every region condition, reciprocal denominator, and positive reserve endpoint is decided on
balls (`cellCheck_of_cellBallCheck`), over the ranges of cells checked in `TableChecks`.
The analytic soundness theorem then applies these bounds over whole closed cells.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Checks

/-- Exact reserve checks throughout the constant origin-cutoff region. -/
theorem origin_checked : RangeAll (fun i ↦ CellCheck i true) 16 3184 := by
  intro j
  have hj := j.isLt
  refine ⟨by omega, cellCheck_of_cellBallCheck ?_⟩
  change originCellBallCheck (16 + j.val) = true
  rcases Nat.lt_or_ge (16 + j.val) 416 with h | h
  · exact natAll_range_spec origin_cell_balls_low_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (16 + j.val) 816 with h | h
  · exact natAll_range_spec origin_cell_balls_low_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (16 + j.val) 1216 with h | h
  · exact natAll_range_spec origin_cell_balls_low_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (16 + j.val) 1600 with h | h
  · exact natAll_range_spec origin_cell_balls_low_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (16 + j.val) 2000 with h | h
  · exact natAll_range_spec origin_cell_balls_high_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (16 + j.val) 2400 with h | h
  · exact natAll_range_spec origin_cell_balls_high_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (16 + j.val) 2800 with h | h
  · exact natAll_range_spec origin_cell_balls_high_2 (by omega) (by omega)
  exact natAll_range_spec origin_cell_balls_high_3 (by omega) (by omega)

/-- Exact reserve checks throughout the constant right-cutoff region. -/
theorem right_checked : RangeAll (fun i ↦ CellCheck i false) 4800 3136 := by
  intro j
  have hj := j.isLt
  refine ⟨by omega, cellCheck_of_cellBallCheck ?_⟩
  change rightCellBallCheck (4800 + j.val) = true
  rcases Nat.lt_or_ge (4800 + j.val) 5200 with h | h
  · exact natAll_range_spec right_cell_balls_low_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (4800 + j.val) 5600 with h | h
  · exact natAll_range_spec right_cell_balls_low_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (4800 + j.val) 6000 with h | h
  · exact natAll_range_spec right_cell_balls_low_2 (by omega) (by omega)
  rcases Nat.lt_or_ge (4800 + j.val) 6400 with h | h
  · exact natAll_range_spec right_cell_balls_low_3 (by omega) (by omega)
  rcases Nat.lt_or_ge (4800 + j.val) 6800 with h | h
  · exact natAll_range_spec right_cell_balls_high_0 (by omega) (by omega)
  rcases Nat.lt_or_ge (4800 + j.val) 7200 with h | h
  · exact natAll_range_spec right_cell_balls_high_1 (by omega) (by omega)
  rcases Nat.lt_or_ge (4800 + j.val) 7600 with h | h
  · exact natAll_range_spec right_cell_balls_high_2 (by omega) (by omega)
  exact natAll_range_spec right_cell_balls_high_3 (by omega) (by omega)

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Checks
end
