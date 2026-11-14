/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.Base

/-!
# Constants defined order by order

Given a step map `F n c` that produces the constant of order `n + 1` from the constants up to `n`,
`masterConst F` is the sequence that starts at `1` and at each order takes the maximum of the
previous value and the step. When `F` is index local (it reads `c` only up to `n`) the sequence
satisfies `masterConst (n + 1) = max (masterConst n) (F n masterConst)`, so every step bound holds
for it (`step_le_masterConst_succ`).
-/

public section

noncomputable section

namespace AffineCore

/-- `F n c` depends on `c` only through its values up to `n`. -/
@[expose] def IndexLocal (F : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ n (c c' : ℕ → ℝ), (∀ i ≤ n, c i = c' i) → F n c = F n c'

/-- The table of constants: row `n` holds the constants up to order `n`. -/
@[expose] def constTable (F : ℕ → (ℕ → ℝ) → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun i ↦ if i ≤ n then constTable F n i
      else Max.max (constTable F n n) (F n (constTable F n))

/-- The master constants, the diagonal of the table. -/
@[expose] def masterConst (F : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) : ℝ := constTable F k k

/-- Later rows of the table keep the earlier entries. -/
private theorem constTable_of_le {F : ℕ → (ℕ → ℝ) → ℝ} {n i : ℕ} (h : i ≤ n) :
    constTable F (n + 1) i = constTable F n i := by
  simp [constTable, h]

/-- The new diagonal entry is the maximum of the previous one and the step. -/
private theorem constTable_succ_self {F : ℕ → (ℕ → ℝ) → ℝ} (n : ℕ) :
    constTable F (n + 1) (n + 1) = Max.max (constTable F n n) (F n (constTable F n)) := by
  simp [constTable]

/-- Every entry of the table is the master constant of its index. -/
private theorem constTable_stable {F : ℕ → (ℕ → ℝ) → ℝ} : ∀ (n i : ℕ), i ≤ n →
    constTable F n i = masterConst F i := by
  intro n
  induction n with
  | zero => intro i hi; obtain rfl := Nat.le_zero.1 hi; rfl
  | succ n ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | rfl
    · rw [constTable_of_le (Nat.lt_succ_iff.1 h)]; exact ih i (Nat.lt_succ_iff.1 h)
    · rfl

/-- `masterConst (n + 1) = max (masterConst n) (F n masterConst)` for index-local `F`. -/
private theorem masterConst_succ {F : ℕ → (ℕ → ℝ) → ℝ} (hF : IndexLocal F) (n : ℕ) :
    masterConst F (n + 1) = Max.max (masterConst F n) (F n (masterConst F)) := by
  change constTable F (n + 1) (n + 1) = _
  rw [constTable_succ_self]
  congr 1
  exact hF n _ _ fun i hi ↦ constTable_stable n i hi

/-- The master constants increase at each step. -/
private theorem masterConst_le_succ {F : ℕ → (ℕ → ℝ) → ℝ} (n : ℕ) :
    masterConst F n ≤ masterConst F (n + 1) := by
  change constTable F n n ≤ constTable F (n + 1) (n + 1)
  rw [constTable_succ_self]
  exact le_max_left _ _

/-- The master constants are monotone. -/
theorem masterConst_mono {F : ℕ → (ℕ → ℝ) → ℝ} : Monotone (masterConst F) :=
  monotone_nat_of_le_succ masterConst_le_succ

/-- The master constants are at least `1`. -/
theorem one_le_masterConst {F : ℕ → (ℕ → ℝ) → ℝ} : ∀ k, 1 ≤ masterConst F k
  | 0 => le_rfl
  | k + 1 => (one_le_masterConst k).trans (masterConst_le_succ k)

/-- The step at the master constants is at most the next master constant. -/
theorem step_le_masterConst_succ {F : ℕ → (ℕ → ℝ) → ℝ} (hF : IndexLocal F) (n : ℕ) :
    F n (masterConst F) ≤ masterConst F (n + 1) := by
  rw [masterConst_succ hF]; exact le_max_right _ _

/-- The master constants as a constant sequence. -/
@[expose] def masterCSeq (F : ℕ → (ℕ → ℝ) → ℝ) : CSeq := ⟨masterConst F, one_le_masterConst⟩

end AffineCore

end
