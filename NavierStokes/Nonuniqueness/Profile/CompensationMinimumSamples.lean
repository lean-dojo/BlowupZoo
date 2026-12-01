/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumBounds

/-!
# What the node checks of the compensation lower bound establish

A passing `compensationMinimumDerivativeCheck` bounds the radial second difference with step `2`
and the angular second difference with step `1` of the packed values of an entry at every angular
sample `j ≤ 2048` by the field of the block of the sample, in units of `2 ^ 72`
(`compensationMinimumDerivativeCheck_spec`). A passing `compensationMinimumVertexCheck` makes the
matrix of the packed values plus `(τ - 2 ^ 22) 2 ^ 72 I` positive semidefinite
(`compensationMinimumVertexCheck_quadForm`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-! ### Windows and second differences -/

/-- Decoding an in-range 116-bit slot of the 2049-slot window translates its index by the window
offset. -/
theorem signedSlot_compensationMinimumWindow {j : ℕ} (o : ℕ) (hj : j < 2049) (x : ℕ) :
    signedSlot 116 j (compensationMinimumWindow o x) = signedSlot 116 (j + o) x := by
  unfold compensationMinimumWindow signedSlot
  rw [slot_window hj]

/-- Every minimum-check window fits 2049 slots of width 116. -/
theorem compensationMinimumWindow_lt (o x : ℕ) : compensationMinimumWindow o x < 2 ^ (116 * 2049) :=
  window_lt 116 o 2049 x

/-- Decoding an in-range slot of the 33-slot minimum-check chunk translates its index by the chunk
offset. -/
theorem signedSlot_compensationMinimumChunk {k : ℕ} (o : ℕ) (hk : k < 33) (x : ℕ) :
    signedSlot 116 k (compensationMinimumChunk o x) = signedSlot 116 (k + o) x := by
  unfold compensationMinimumChunk signedSlot
  rw [slot_window hk]

/-- The second difference is exact once its entries fit. -/
theorem signedSlot_compensationMinimumSecondDifference {a b c : ℕ} (ha : a < 2 ^ (116 * 2049))
    (hb : b < 2 ^ (116 * 2049)) (hc : c < 2 ^ (116 * 2049))
    (hfit : ∀ j < 2049, FitsSlot 116
      (signedSlot 116 j a - 2 * signedSlot 116 j b + signedSlot 116 j c)) {j : ℕ} (hj : j < 2049) :
    signedSlot 116 j (compensationMinimumSecondDifference a b c) =
      signedSlot 116 j a - 2 * signedSlot 116 j b + signedSlot 116 j c := by
  have hsum : ∀ k, ∑ r ∈ range 3, (((cond (Nat.beq r 1) 0 3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) *
      signedSlot 116 k (cond (Nat.beq r 0) a (cond (Nat.beq r 1) b c)) =
      signedSlot 116 k a - 2 * signedSlot 116 k b + signedSlot 116 k c := by
    intro k
    simp only [sum_range_succ, sum_range_zero]
    norm_num
    ring
  have h := signedSlot_packedRowCombination (w := 116) (q := 2049) (n := 3) (α := 2)
    (s := fun r ↦ cond (Nat.beq r 1) 0 3)
    (rows := fun r ↦ cond (Nat.beq r 0) a (cond (Nat.beq r 1) b c))
    (fun r hr ↦ by interval_cases r <;> assumption) (fun k hk ↦ by rw [hsum k]; exact hfit k hk) hj
  rw [← hsum j]
  exact h

/-! ### The offset rows -/

/-- The minimum-check offset value lies strictly below `2^93`. -/
theorem compensationMinimumOffsetValue_lt (b : ℕ) : compensationMinimumOffsetValue b < 2 ^ 93 := by
  unfold compensationMinimumOffsetValue
  change 1 <<< 93 - 1 - b <<< 72 < _
  rw [Nat.one_shiftLeft]
  have : 1 ≤ 2 ^ 93 := Nat.one_le_two_pow
  omega

/-- The deficit of the minimum-check offset from `2^93 - 1` is at most the input budget times
`2^72`. -/
theorem compensationMinimumOffsetValue_bound (b : ℕ) :
    (2 : ℤ) ^ 93 - 1 - compensationMinimumOffsetValue b ≤ b * 2 ^ 72 := by
  unfold compensationMinimumOffsetValue
  change (2 : ℤ) ^ 93 - 1 - ((1 <<< 93 - 1 - b <<< 72 : ℕ) : ℤ) ≤ _
  rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
  have : 1 ≤ 2 ^ 93 := Nat.one_le_two_pow
  rcases le_total (b * 2 ^ 72) (2 ^ 93 - 1) with h | h
  · rw [Nat.cast_sub h, Nat.cast_sub this]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h]; push_cast
    have h' : ((2 ^ 93 - 1 : ℕ) : ℤ) ≤ ((b * 2 ^ 72 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub this] at h'; push_cast at h'; linarith

/-- Slot `j` of the offset row of band `p` is the offset of the block `min (j / 32) 63`. -/
theorem slot_compensationMinimumOffsetRow (p f j : ℕ) (hj : j < 2049) :
    slot 116 j (compensationMinimumOffsetRow p f) =
      compensationMinimumOffsetValue (compensationMinimumField p (min (j / 32) 63) f) ∧
      compensationMinimumOffsetRow p f < 2 ^ (116 * 2049) := by
  have hF : ∀ q, compensationMinimumOffsetValue (compensationMinimumField p q f) < 2 ^ 116 :=
    fun q ↦ (compensationMinimumOffsetValue_lt _).trans
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have h := slot_constBlocks (w := 116) (b := 32) (n := 64) hF (hF 63)
    (j := j) (by omega)
  rw [show 116 * (32 * 64 + 1) = 116 * 2049 by norm_num] at h
  refine ⟨?_, ?_⟩
  · have e : slot 116 j (compensationMinimumOffsetRow p f) = slot 116 j
        (Nat.add (packSlots (Nat.mul 116 32) 64 fun q ↦
          constSlots 116 32 (compensationMinimumOffsetValue (compensationMinimumField p q f)))
          (Nat.shiftLeft (compensationMinimumOffsetValue (compensationMinimumField p 63 f))
            (Nat.mul 116 (Nat.mul 32 64)))) := rfl
    rw [e, h.1]
    split_ifs with hj'
    · rw [show min (j / 32) 63 = j / 32 by omega]
    · rw [show min (j / 32) 63 = 63 by omega]
  · exact h.2

/-! ### Second differences of the values -/

/-- Three integers of magnitude at most `2^112` have central second difference of magnitude at most
`2^114`. -/
theorem natAbs_secondDifference_le {x y z : ℤ} (hx : x.natAbs ≤ 2 ^ 112) (hy : y.natAbs ≤ 2 ^ 112)
    (hz : z.natAbs ≤ 2 ^ 112) : (x - 2 * y + z).natAbs ≤ 2 ^ 114 := by
  have h1 : |x| ≤ 2 ^ 112 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hx
  have h2 : |y| ≤ 2 ^ 112 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hy
  have h3 : |z| ≤ 2 ^ 112 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hz
  have : |x - 2 * y + z| ≤ 2 ^ 114 := by
    rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

/-- **Second differences.** A passing derivative check of band `p` at the node `ι` bounds the
radial and the angular second differences of the packed values of an entry at every angular
sample `j ≤ 2048` by the fields of the block `min (j / 32) 63`, in units of `2 ^ 72`. -/
theorem compensationMinimumDerivativeCheck_spec (p : ℕ) (slot : Fin 6) {ι : ℕ}
    (h : compensationMinimumDerivativeCheck p slot.val (compensationMinimumValues slot (ι - 2))
      (compensationMinimumValues slot ι) (compensationMinimumValues slot (ι + 2)) = true)
    {j : ℕ} (hj : j < 2049) :
    |signedSlot 116 (j + 1) (compensationMinimumValues slot (ι - 2)) -
        2 * signedSlot 116 (j + 1) (compensationMinimumValues slot ι) +
        signedSlot 116 (j + 1) (compensationMinimumValues slot (ι + 2))| ≤
      (compensationMinimumField p (min (j / 32) 63) (3 + slot.val) : ℤ) * 2 ^ 72 ∧
    |signedSlot 116 j (compensationMinimumValues slot ι) -
        2 * signedSlot 116 (j + 1) (compensationMinimumValues slot ι) +
        signedSlot 116 (j + 2) (compensationMinimumValues slot ι)| ≤
      (compensationMinimumField p (min (j / 32) 63) (9 + slot.val) : ℤ) * 2 ^ 72 := by
  simp only [compensationMinimumDerivativeCheck, compensationMinimumBoundCheck,
    Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  have hval (ι' : ℕ) (κ : ℕ) (hκ : κ < 2051) :
      (signedSlot 116 κ (compensationMinimumValues slot ι')).natAbs ≤ 2 ^ 112 :=
    natAbs_signedSlot_compensationMinimumValues_le slot ι' hκ
  have hbias : slotBias 116 = 2 ^ 115 := slotBias_succ 115
  -- one bound check against one offset row
  have key (f' : ℕ) (a b c : ℕ) (o₁ o₂ o₃ : ℕ)
      (hab : ∀ k < 2049, (signedSlot 116 (k + o₁) a).natAbs ≤ 2 ^ 112 ∧
        (signedSlot 116 (k + o₂) b).natAbs ≤ 2 ^ 112 ∧
        (signedSlot 116 (k + o₃) c).natAbs ≤ 2 ^ 112)
      (hc : offsetBoundCheck 116 94 2049 (compensationMinimumOffsetRow p f')
        (compensationMinimumSecondDifference (compensationMinimumWindow o₁ a)
          (compensationMinimumWindow o₂ b) (compensationMinimumWindow o₃ c)) = true) :
      |signedSlot 116 (j + o₁) a - 2 * signedSlot 116 (j + o₂) b + signedSlot 116 (j + o₃) c| ≤
        (compensationMinimumField p (min (j / 32) 63) f' : ℤ) * 2 ^ 72 := by
    have hsd : ∀ k < 2049, signedSlot 116 k (compensationMinimumSecondDifference
        (compensationMinimumWindow o₁ a) (compensationMinimumWindow o₂ b)
        (compensationMinimumWindow o₃ c)) =
        signedSlot 116 (k + o₁) a - 2 * signedSlot 116 (k + o₂) b +
          signedSlot 116 (k + o₃) c := by
      intro k hk
      rw [signedSlot_compensationMinimumSecondDifference (compensationMinimumWindow_lt _ _)
        (compensationMinimumWindow_lt _ _) (compensationMinimumWindow_lt _ _) _ hk,
        signedSlot_compensationMinimumWindow _ hk, signedSlot_compensationMinimumWindow _ hk,
        signedSlot_compensationMinimumWindow _ hk]
      intro k' hk'
      rw [signedSlot_compensationMinimumWindow _ hk', signedSlot_compensationMinimumWindow _ hk',
        signedSlot_compensationMinimumWindow _ hk']
      obtain ⟨h1, h2, h3⟩ := hab k' hk'
      exact fitsSlot_of_natAbs_le (natAbs_secondDifference_le h1 h2 h3) (by norm_num)
    have hoff := slot_compensationMinimumOffsetRow p f'
    have hb := abs_signedSlot_le_of_offsetBoundCheck (b := 2 ^ 114) (by norm_num) (by norm_num) hc
      (hoff 0 (by norm_num)).2
      (fun k hk ↦ by
        rw [hsd k hk]; obtain ⟨h1, h2, h3⟩ := hab k hk
        exact natAbs_secondDifference_le h1 h2 h3)
      (fun k hk ↦ by
        rw [(hoff k hk).1, hbias]
        have := compensationMinimumOffsetValue_lt
          (compensationMinimumField p (min (k / 32) 63) f')
        have : (2 : ℕ) ^ 93 + 2 ^ 114 < 2 ^ 115 := by norm_num
        omega) hj
    rw [hsd j hj, (hoff j hj).1] at hb
    exact hb.trans (by
      have := compensationMinimumOffsetValue_bound (compensationMinimumField p (min (j / 32) 63) f')
      push_cast at this ⊢
      linarith)
  constructor
  · exact key (3 + slot.val) _ _ _ 1 1 1 (fun k hk ↦ ⟨hval _ _ (by omega), hval _ _ (by omega),
      hval _ _ (by omega)⟩) h₁
  · have := key (9 + slot.val) _ _ _ 0 1 2 (fun k hk ↦ ⟨hval _ _ (by omega), hval _ _ (by omega),
      hval _ _ (by omega)⟩) h₂
    rwa [Nat.add_zero] at this

/-! ### Vertex tests -/

/-- A passing vertex test makes the matrix of the six slots plus `(T - 2 ^ 94) I` positive
semidefinite. -/
theorem compensationMinimumVertexCheck_quadForm {T x₀ x₁ x₂ x₃ x₄ x₅ k : ℕ}
    (h₀ : 2 ^ 94 ≤ slot 116 k x₀) (h₃ : 2 ^ 94 ≤ slot 116 k x₃) (h₅ : 2 ^ 94 ≤ slot 116 k x₅)
    (h : compensationMinimumVertexCheck T x₀ x₁ x₂ x₃ x₄ x₅ k = true) (v : Fin 3 → ℝ) :
    0 ≤ ∑ s, symmetricSixWeight v s * (signedSlot 116 k (![x₀, x₁, x₂, x₃, x₄, x₅] s) : ℝ) +
      ((T : ℝ) - 2 ^ 94) * ∑ a, v a ^ 2 := by
  have hpsd := quadForm_nonneg_of_sylvester3SlotCheck h v
  have hdiag : ∀ x : ℕ, 2 ^ 94 ≤ slot 116 k x →
      ((Nat.sub (Nat.add (slot 116 k x) T) (Nat.shiftLeft 1 94) : ℕ) : ℝ) -
        ((slotBias 116 : ℕ) : ℝ) = (signedSlot 116 k x : ℝ) + T - 2 ^ 94 := by
    intro x hx
    have e94 : Nat.shiftLeft 1 94 = 2 ^ 94 := by
      change (1 : ℕ) <<< 94 = _
      rw [Nat.shiftLeft_eq, one_mul]
    rw [Nat.sub_eq, Nat.add_eq, e94, Nat.cast_sub (by omega), signedSlot]
    push_cast
    ring
  have hoff : ∀ x : ℕ, ((slot 116 k x : ℕ) : ℝ) - ((slotBias 116 : ℕ) : ℝ) =
      (signedSlot 116 k x : ℝ) := by
    intro x
    rw [signedSlot]
    push_cast
    ring
  rw [hdiag x₀ h₀, hdiag x₃ h₃, hdiag x₅ h₅, hoff x₁, hoff x₂, hoff x₄] at hpsd
  simp only [symmetricSixWeight, Fin.isValue, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const] at hpsd ⊢
  linarith

end NavierStokes.SpectralProfile
