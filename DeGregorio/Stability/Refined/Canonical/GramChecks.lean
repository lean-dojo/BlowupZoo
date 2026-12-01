/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramData
public import DeGregorio.Stability.Refined.Canonical.GramChecks.Low
public import DeGregorio.Stability.Refined.Canonical.GramChecks.High
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Refined.Canonical.GramData

/-!
# Successful signed Gram enclosures on all regular cells

Every cell calculation succeeds and all seven signed intervals are contained
in the recorded dyadic box. The reciprocal-reserve check remains part of
the calculation; recorded endpoints alone establish no enclosure. The cells are decided on
balls (`gramRecordedCellCheck_of_ballCheck`) over ranges of cells.

`GramRecordedCellCheck k` asks `gramCellBox` to return a box for cell `k` and every computed
interval to lie inside its recorded one, so a failed evaluation is a failed check. The 1026
cells are split between `GramChecks.Low` and `GramChecks.High`. The computed endpoints need not
equal the recorded ones: a tighter logarithm enclosure can give a smaller box.
`gramCellBox_contained_of_check` recovers the box from a passing check, and `GramIntegration`
moves real membership to the recorded box before integrating.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics

/-- All recorded cells pass the complete signed enclosure calculation. -/
private theorem gram_cells_checked : ∀ k : Fin 1026, GramRecordedCellCheck k.val := by
  intro k
  apply gramRecordedCellCheck_of_ballCheck (P := 96) k.isLt
  rcases Nat.lt_or_ge k.val 128 with h | h
  · exact natAll_range_spec gram_cell_balls_0 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 256 with h | h
  · exact natAll_range_spec gram_cell_balls_1 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 384 with h | h
  · exact natAll_range_spec gram_cell_balls_2 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 512 with h | h
  · exact natAll_range_spec gram_cell_balls_3 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 513 with h | h
  · exact natAll_range_spec gram_cell_balls_4 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 641 with h | h
  · exact natAll_range_spec gram_cell_balls_5 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 769 with h | h
  · exact natAll_range_spec gram_cell_balls_6 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 897 with h | h
  · exact natAll_range_spec gram_cell_balls_7 (by omega) (by omega)
  rcases Nat.lt_or_ge k.val 1025 with h | h
  · exact natAll_range_spec gram_cell_balls_8 (by omega) (by omega)
  exact natAll_range_spec gram_cell_balls_9 (by omega) (by omega)

/-- Every regular cell has a successful computed enclosure inside its recorded box. -/
theorem gramCellBox_contained (k : Fin 1026) :
    ∃ box, gramCellBox k.val = some box ∧
      box.ContainedIn (recordedGramCellBox k.val) :=
  gramCellBox_contained_of_check k.val (gram_cells_checked k)

end DeGregorio.Stability.Refined.Canonical
