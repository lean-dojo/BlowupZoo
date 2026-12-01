/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary0
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary1
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary2
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary3
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary4
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary5
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary6
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary7
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary8
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Ordinary9
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Integral0
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Integral1
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Integral2
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.TableChecks.Right

/-!
# Checked signed Gram rows on all regular panels

The ordinary evaluator covers panels 16 through 7935; the normalized right
evaluator covers panels 7936 through 7998. Each proposed row stores a positive
weight interval and six signed moment intervals in `candidates.json`.
Importing the integers proves nothing: the complete indexed replay checks
all denominator conditions and interval inclusions before integration. The rows are checked
on balls (`ordinaryCheck_of_ball`, `rightCheck_of_ball`) and the integral matrices on pairs of
natural numbers (`integralBlockCheck_of_pairs`, `rightIntegralCheck_of_pairs`), in the ranges of
the `TableChecks` modules.

`Computation/generate_table_checks.py` writes the `TableChecks` modules.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- Every ordinary row passes the full enclosure and denominator checks. -/
private theorem ordinaryRow_checked : ∀ i : Fin 7920,
    OrdinaryCheck ⟨16 + i.val, by omega⟩ (ordinaryRow i) := by
  intro i
  apply ordinaryCheck_of_ball i.isLt
  rcases Nat.lt_or_ge i.val 792 with h | h
  · exact ordinaryBallCheck_of_range_0 (by omega) h
  rcases Nat.lt_or_ge i.val 1584 with h | h
  · exact ordinaryBallCheck_of_range_1 (by omega) h
  rcases Nat.lt_or_ge i.val 2376 with h | h
  · exact ordinaryBallCheck_of_range_2 (by omega) h
  rcases Nat.lt_or_ge i.val 3168 with h | h
  · exact ordinaryBallCheck_of_range_3 (by omega) h
  rcases Nat.lt_or_ge i.val 3960 with h | h
  · exact ordinaryBallCheck_of_range_4 (by omega) h
  rcases Nat.lt_or_ge i.val 4752 with h | h
  · exact ordinaryBallCheck_of_range_5 (by omega) h
  rcases Nat.lt_or_ge i.val 5544 with h | h
  · exact ordinaryBallCheck_of_range_6 (by omega) h
  rcases Nat.lt_or_ge i.val 6336 with h | h
  · exact ordinaryBallCheck_of_range_7 (by omega) h
  rcases Nat.lt_or_ge i.val 7128 with h | h
  · exact ordinaryBallCheck_of_range_8 (by omega) h
  exact ordinaryBallCheck_of_range_9 h i.isLt

/-- Grouping panels preserves the already checked rows. -/
theorem block_checked (b : Fin 99) : OrdinaryBlockCheck b (blockRows b) := by
  intro k
  have hindex : k.val < min (80 * (b.val + 1)) ordinaryRows.size - 80 * b.val := by
    rw [rows_shape.1]
    omega
  change OrdinaryCheck (blockCell b k) ((blockRows b)[k.val]?.getD #[])
  rw [blockRows, Array.getElem?_extract, ite_eq_left hindex]
  have hcell : blockCell b k = (⟨16 + (80 * b.val + k.val), by omega⟩ : Fin 8000) := by
    apply Fin.ext
    dsimp only [blockCell]
    omega
  rw [hcell]
  exact ordinaryRow_checked ⟨80 * b.val + k.val, by omega⟩

/-- Every normalized row passes the full right-panel replay check. -/
theorem rightRow_checked : ∀ i : Fin 63,
    RightCheck ⟨i.val, by omega⟩ (rightRow i) := by
  intro i
  exact rightCheck_of_ball i.isLt (natAll_range_spec right_rows_checked (by omega) (by omega))

/-- Every ordinary matrix agrees with all thirty-six exact signed interval sums. -/
private theorem integralBlock_checked : ∀ b : Fin 99,
    BlockIntegralCheck 80 (blockRows b) (integralBlockData b) := by
  intro b
  apply integralBlockCheck_of_pairs b
  rcases Nat.lt_or_ge b.val 33 with h | h
  · exact integralBlockPairCheck_of_range_0 (by omega) h
  rcases Nat.lt_or_ge b.val 66 with h | h
  · exact integralBlockPairCheck_of_range_1 (by omega) h
  exact integralBlockPairCheck_of_range_2 h b.isLt

/-- The right matrix agrees with all thirty-six normalized panel sums. -/
private theorem rightIntegral_checked : BlockIntegralCheck 63 rightRows rightIntegralData :=
  rightIntegralCheck_of_pairs right_integral_checked

/-- Replace an ordinary block sum by its checked compact matrix. -/
theorem ordinaryBlockIntegral_eq (b : Fin 99) (j k : Fin 3 × Bool) :
    blockIntegral 80 (blockRows b) j k = blockIntegralBox (integralBlockData b) j k :=
  (integralBlock_checked b).eq j k

/-- Replace the normalized right sum by its checked compact matrix. -/
theorem rightBlockIntegral_eq (j k : Fin 3 × Bool) :
    blockIntegral 63 rightRows j k = blockIntegralBox rightIntegralData j k :=
  rightIntegral_checked.eq j k

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
