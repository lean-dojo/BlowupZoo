/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsPart0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsPart1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsPart2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsPart3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsPart4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualProfileSumsPart5

/-!
# The weighted absolute columns of the profile data

The weighted absolute columns of the three profile data sources, computed during elaboration
(`resProfLit`), and their check against the stored rows, source by source, with `cega [fast]`. The
kernel checks each source in two ranges of slots (`ResidualProfileSumsPart*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

private theorem natAll_of_forall {n : ℕ} {p : ℕ → Bool} (h : ∀ j < n, p j = true) :
    natAll n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (p n && natAll n p) = true
    rw [Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩

/-- For each of the three profile sources, slots `300 * src + 2 * l + j` of `resProfLit` store the
weighted absolute sums of coefficient integers at scale `2^136` in 256 bits, for `l < 150` and
`j < 2`, with weights `1` and `2m + 1` for `j = 0` and `j = 1`, respectively. -/
theorem resProfLit_check : ∀ src : Fin 3, resProfCheck resProfLit src = true := by
  intro src
  have key : ∀ s < 3, ∀ t < 300,
      Nat.beq (slot 256 (300 * s + t) resProfLit) (resProfColSum s (t / 2) (t % 2)) = true := by
    intro s hs t ht
    interval_cases s
    · by_cases h : t < 150
      · exact resProfLit_check_part0 ⟨t, ht⟩ (Nat.zero_le t) h
      · exact resProfLit_check_part1 ⟨t, ht⟩ (Nat.le_of_not_lt h) ht
    · by_cases h : t < 150
      · exact resProfLit_check_part2 ⟨t, ht⟩ (Nat.zero_le t) h
      · exact resProfLit_check_part3 ⟨t, ht⟩ (Nat.le_of_not_lt h) ht
    · by_cases h : t < 150
      · exact resProfLit_check_part4 ⟨t, ht⟩ (Nat.zero_le t) h
      · exact resProfLit_check_part5 ⟨t, ht⟩ (Nat.le_of_not_lt h) ht
  unfold resProfCheck
  exact natAll_of_forall fun t ht ↦ key src src.isLt t ht

end NavierStokes.Nonuniqueness.Determinant
