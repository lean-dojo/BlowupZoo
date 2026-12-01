/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.CrossStage
public import AffineCore.Gauge.Statement.Ladders

/-!
# Ladder sums against clock sums

Small facts about the ladder sums `Σ_{j ≤ l} a_j X_j^k` of `AffineCore.Gauge.Statement.Ladders` and
the clock sums `Σ_{l > i} (σ_i / σ_{l-1}) X_l^k` of Theorem A: a ladder sum whose terms are
dominated by clock terms is dominated by the clock sum, clock terms are nonnegative, and ladder sums
are linear in the weights. Proposition 4.20 uses them to turn rows of Proposition 4.11 into clock
bounds.
-/

public section

noncomputable section
open Set

namespace AffineCore.TimeRegularity

open Ladders

namespace TransferAux

/-- If each ladder term `a_j X_j^k` with `j ≤ l` is at most `c` times the clock term, the ladder sum
is at most `c` times the clock sum. -/
theorem transfer_ladderSum_le_clockSum {sig X a : ℕ → ℝ} {i k l : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hsum : ClockSummable sig X i k) (hterm0 : ∀ j, 0 ≤ clockTerm sig X i k j)
    (ha : ∀ j, j ≤ l → a j * X j ^ k ≤ c * clockTerm sig X i k j) :
    ladderSum X a l k ≤ c * clockSum sig X i k := by
  unfold ladderSum clockSum
  calc ∑ j ∈ Finset.range (l + 1), a j * X j ^ k
      ≤ ∑ j ∈ Finset.range (l + 1), c * clockTerm sig X i k j :=
        Finset.sum_le_sum fun j hj ↦ ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = c * ∑ j ∈ Finset.range (l + 1), clockTerm sig X i k j := by rw [Finset.mul_sum]
    _ ≤ c * ∑' j, clockTerm sig X i k j :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range (l + 1)) fun j _ ↦ hterm0 j) hc

/-- Clock terms are nonnegative for positive scales and nonnegative clocks. -/
theorem transfer_clockTerm_nonneg {sig X : ℕ → ℝ} (hsig : ∀ j, 0 < sig j) (hX : ∀ j, 0 ≤ X j)
    (i k j : ℕ) : 0 ≤ clockTerm sig X i k j := by
  unfold clockTerm clockQuot
  split_ifs
  · exact mul_nonneg (div_nonneg (hsig _).le (hsig _).le) (pow_nonneg (hX j) k)
  · exact le_rfl

/-- Ladder sums are additive in the weights. -/
theorem transfer_ladderSum_add (X a b : ℕ → ℝ) (l k : ℕ) :
    ladderSum X (fun j ↦ a j + b j) l k = ladderSum X a l k + ladderSum X b l k := by
  unfold ladderSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Ladder sums are homogeneous in the weights. -/
theorem transfer_ladderSum_smul (X a : ℕ → ℝ) (c : ℝ) (l k : ℕ) :
    ladderSum X (fun j ↦ c * a j) l k = c * ladderSum X a l k := by
  unfold ladderSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end TransferAux

end AffineCore.TimeRegularity

end
