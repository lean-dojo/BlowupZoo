/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMoments
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassGramRows

/-!
# The columns of the integer Gram matrices by packed products

Column `l'` of `massHat c` is `∑ₖ uₖ K̃ₗₖ` with `uₖ = ∑ₖ' K̃ₗ'ₖ' massS c k k'`. The moments split
into the Toeplitz part `massMu |k - k'|` and the Hankel part `massMu (k + k' + δ)`, and with
`massMu 0 = 2^64`, `massMu d = -massMuNeg d` otherwise,
`uₖ = 2^64 K̃ₗ'ₖ - CTₖ + s (2^64 K̃ₗ'₀ [k = 0, δ = 0] - CHₖ)` with the natural convolutions
`CTₖ = ∑ₖ' K̃ₗ'ₖ' msym (k - k')` and `CHₖ = ∑ₖ' K̃ₗ'ₖ' m (k + k' + δ)`, one product each
(`massConvolutionT_eq`, `massConvolutionH_eq`, `massUOf_eq`). The column is one packed
combination of the transposed rows of `K̃` with the coefficients `u` (`massHatColumn`), and its
slot `149 - l` is `massHatPlus c l l'`, which is `massHat c l l'` plus a shift on the diagonal
(`massHatColumn_spec`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics PDE.Analysis Finset
open CAS.Analysis

/-- The row of `K l' k` over `k`, slots of width `144`. -/
def massConvRowOf (K : ℕ → ℕ → ℕ) (l' : ℕ) : ℕ := packSlots 144 151 fun k ↦ K l' k

/-- The symmetric row of the negated moments: slot `i` holds `massMuNeg |i - 150|`, zero at the
middle. -/
def massMsymRow : ℕ :=
  packSlots 144 301 fun i ↦ cond (Nat.beq i 150) 0 (massMuNeg (Nat.sub (max i 150) (min i 150)))

/-- The reversed row of the negated moments of the Hankel part: slot `j` holds
`m (302 - j)` with `m 0 = 0` and `m d = massMuNeg d`. -/
def massMHankRow : ℕ :=
  packSlots 144 303 fun j ↦ cond (Nat.beq (302 - j) 0) 0 (massMuNeg (302 - j))

/-- The Toeplitz convolution `CTₖ`. -/
def massConvolutionTOf (K : ℕ → ℕ → ℕ) (l' k : ℕ) : ℕ :=
  slot 144 (k + 150) (massMsymRow * massConvRowOf K l')

/-- The Hankel convolution `CHₖ`. -/
def massConvolutionHOf (K : ℕ → ℕ → ℕ) (c l' k : ℕ) : ℕ :=
  slot 144 (302 - (k + massShift c)) (massConvRowOf K l' * massMHankRow)

/-- The coefficient `uₖ = ∑ₖ' K l' k' massS c k k'` from the two convolutions. -/
def massUOf (K : ℕ → ℕ → ℕ) (c l' k : ℕ) : ℤ :=
  2 ^ 64 * (K l' k : ℤ) - massConvolutionTOf K l' k +
    massSign c * ((if k = 0 ∧ massShift c = 0 then 2 ^ 64 * (K l' 0 : ℤ) else 0) -
      massConvolutionHOf K c l' k)

/-- The transposed row `k` of `K̃`: slot `t` holds `K̃_{149 - t, k}`. -/
def massConvTRow (c k : ℕ) : ℕ := biasedPack massWidth 150 fun t ↦ (massConv c (149 - t) k : ℤ)

/-- The row sum `∑ₖ K l k`. -/
def massRowSumOf (K : ℕ → ℕ → ℕ) (l : ℕ) : ℕ := natSum 151 fun k ↦ K l k

/-- The total `∑ₗ ∑ₖ K l k` over the `150` rows. -/
def massRowSumTotalOf (K : ℕ → ℕ → ℕ) : ℕ := natSum 150 fun l ↦ massRowSumOf K l

/-- Column `l'` from the coefficients `K` and the transposed rows `T`, with the diagonal entry
raised by `(∑ₗ ∑ₖ K l k) (∑ₖ K l' k)`. -/
def massHatColumnOf (K : ℕ → ℕ → ℕ) (T : ℕ → ℕ) (c l' : ℕ) : ℕ :=
  packedRowCombination massWidth 150 151 (2 ^ 142)
      (fun k ↦ (massUOf K c l' k + 2 ^ 142).toNat) T % 2 ^ (massWidth * 150) +
    massRowSumTotalOf K * massRowSumOf K l' * 2 ^ (massWidth * (149 - l'))

/-- Column `l'` of `massHat c`, reversed: slot `149 - l` holds `massHat c l l'`. -/
def massHatColumn (c l' : ℕ) : ℕ := massHatColumnOf (massConv c) (massConvTRow c) c l'

/-- The check of a stored chunk of `cnt` columns of component `c` from `start`. -/
def massHatColumnsCheck (c start cnt chunk : ℕ) : Bool :=
  natAll cnt fun k ↦ Nat.beq (slot (massWidth * 150) k chunk) (massHatColumn c (start + k))

/-- The check with the coefficients and the transposed rows read from arrays. -/
@[noinline] def massHatColumnsCheckArr (c start cnt chunk : ℕ) (Ka Ta : Array ℕ) : Bool :=
  natAll cnt fun k ↦ Nat.beq (slot (massWidth * 150) k chunk)
    (massHatColumnOf (fun l k ↦ if l < 150 ∧ k < 151 then Ka.getD (151 * l + k) 0 else
        massConv c l k) (fun k ↦ if k < 151 then Ta.getD k 0 else massConvTRow c k) c
      (start + k))

/-- The array of the coefficients `K̃ₗₖ` of component `c`, index `151 l + k`. -/
def massConvArr (c : ℕ) : Array ℕ :=
  Array.ofFn (n := 150 * 151) fun i ↦ massConv c (i.val / 151) (i.val % 151)

/-- The array of the transposed rows of component `c`. -/
def massConvTArr (c : ℕ) : Array ℕ := Array.ofFn (n := 151) fun k ↦ massConvTRow c k.val

/-- The check of a stored chunk with the coefficients computed once. -/
def massHatColumnsCheckFast (c start cnt chunk : ℕ) : Bool :=
  massHatColumnsCheckArr c start cnt chunk (massConvArr c) (massConvTArr c)

/-- `cnt` columns from `start` of component `c` in slots of width `624 · 150`, with the
coefficients computed once (the build of the stored chunks). -/
def massHatChunkBuild (c start cnt : ℕ) : ℕ :=
  let Ka := massConvArr c
  let Ta := massConvTArr c
  packSlots (massWidth * 150) cnt fun k ↦
    massHatColumnOf (fun l k ↦ if l < 150 ∧ k < 151 then Ka.getD (151 * l + k) 0 else
        massConv c l k) (fun k ↦ if k < 151 then Ta.getD k 0 else massConvTRow c k) c
      (start + k)

/-- The 150 by 151 conversion array returns `massConv` at its row-major index. -/
theorem massConvArr_getD {c l k : ℕ} (hl : l < 150) (hk : k < 151) :
    (massConvArr c).getD (151 * l + k) 0 = massConv c l k := by
  rw [massConvArr, getD_ofFn_of_lt _ (by omega : 151 * l + k < 150 * 151) 0]
  simp only
  rw [show (151 * l + k) / 151 = l by omega, show (151 * l + k) % 151 = k by omega]

/-- The transposed conversion-row array returns `massConvTRow` at every index below 151. -/
theorem massConvTArr_getD {c k : ℕ} (hk : k < 151) :
    (massConvTArr c).getD k 0 = massConvTRow c k := by
  rw [massConvTArr, getD_ofFn_of_lt _ hk 0]

/-- The array-based majorant-column checker equals the original checker. -/
@[csimp] theorem massHatColumnsCheck_eq_fast :
    @massHatColumnsCheck = @massHatColumnsCheckFast := by
  funext c start cnt chunk
  have hK : (fun l k ↦ if l < 150 ∧ k < 151 then (massConvArr c).getD (151 * l + k) 0 else
      massConv c l k) = massConv c := by
    funext l k
    split_ifs with h
    · exact massConvArr_getD h.1 h.2
    · rfl
  have hT : (fun k ↦ if k < 151 then (massConvTArr c).getD k 0 else massConvTRow c k) =
      massConvTRow c := by
    funext k
    split_ifs with h
    · exact massConvTArr_getD h
    · rfl
  unfold massHatColumnsCheckFast massHatColumnsCheckArr
  rw [hK, hT]
  rfl

/-- The checks of the chunks `q₀ ≤ q < q₀ + n` of a list `C` of stored chunks of eight columns
of component `c`. -/
def massChunksCheckOf (C : List ℕ) (c q₀ n : ℕ) : Bool :=
  natAll n fun q ↦ massHatColumnsCheck c (8 * (q₀ + q)) (min 8 (150 - 8 * (q₀ + q)))
    (C.getD (q₀ + q) 0)

/-- Passing checks of the nineteen chunks identify the stored columns. -/
theorem slot_eq_massHatColumn_of_chunksCheck {C : List ℕ} {c : ℕ}
    (h₀ : massChunksCheckOf C c 0 10 = true) (h₁ : massChunksCheckOf C c 10 9 = true)
    {l' : ℕ} (hl' : l' < 150) :
    slot (massWidth * 150) (l' % 8) (C.getD (l' / 8) 0) = massHatColumn c l' := by
  have key : ∀ {q₀ n : ℕ}, massChunksCheckOf C c q₀ n = true → q₀ ≤ l' / 8 →
      l' / 8 < q₀ + n →
      slot (massWidth * 150) (l' % 8) (C.getD (l' / 8) 0) = massHatColumn c l' := by
    intro q₀ n h ha hb
    have h' := natAll_spec h (j := l' / 8 - q₀) (by omega)
    rw [show q₀ + (l' / 8 - q₀) = l' / 8 by omega] at h'
    have h'' := natAll_spec h' (j := l' % 8) (by omega)
    rw [Nat.eq_of_beq_eq_true h'', show 8 * (l' / 8) + l' % 8 = l' by omega]
  by_cases hq : l' / 8 < 10
  · exact key h₀ (by omega) (by omega)
  · exact key h₁ (by omega) (by omega)

/-- The bound `K̃ < 2^68` of every rounded coefficient, a finite check. -/
def massConvBoundCheck : Bool :=
  natAll 3 fun c ↦ natAll 150 fun l ↦ natAll 151 fun k ↦ Nat.blt (massConv c l k) (2 ^ 68)

/-! ### Soundness of the columns -/

/-- Each negated off-central mass moment encoding is at most `2^64`. -/
theorem massMuNeg_le (d : ℕ) : massMuNeg d ≤ 2 ^ 64 := by
  unfold massMuNeg
  rw [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rcases Nat.eq_zero_or_pos (4 * (d * d) - 1) with h | h
  · rw [h]; exact (Nat.div_zero _).le.trans (Nat.zero_le _)
  · apply Nat.div_le_of_le_mul
    have h3 : 3 ≤ 4 * (d * d) - 1 := by omega
    have : (2 : ℕ) ^ 65 = 2 * 2 ^ 64 := by norm_num
    nlinarith

/-- Every integer mass moment has magnitude at most `2^64`. -/
theorem abs_massMu_le (d : ℕ) : |massMu d| ≤ 2 ^ 64 := by
  unfold massMu
  split_ifs
  · simp
  · rw [abs_neg, Nat.abs_cast]; exact_mod_cast massMuNeg_le d

/-- Each component-specific angular mass pairing entry has magnitude at most `2^65`. -/
theorem abs_massS_le (c k k' : ℕ) : |massS c k k'| ≤ 2 ^ 65 := by
  unfold massS
  have hs : |massSign c| = 1 := by unfold massSign; split_ifs <;> simp
  calc |massMu (max k k' - min k k') + massSign c * massMu (k + k' + massShift c)| ≤
        |massMu (max k k' - min k k')| + |massSign c| * |massMu (k + k' + massShift c)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 ^ 64 + 1 * 2 ^ 64 := by
        rw [hs]
        exact add_le_add (abs_massMu_le _) (by rw [one_mul, one_mul]; exact abs_massMu_le _)
    _ = 2 ^ 65 := by norm_num

/-- A passing conversion-bound check places every entry of all three 150 by 151 conversion matrices
below `2^68`. -/
theorem massConv_lt_of_check (h : massConvBoundCheck = true) {c l k : ℕ} (hc : c < 3)
    (hl : l < 150) (hk : k < 151) : massConv c l k < 2 ^ 68 :=
  Nat.blt_eq.mp (natAll_spec (natAll_spec (natAll_spec h hc) hl) hk)

/-- The Toeplitz convolution. -/
theorem massConvolutionT_eq {K : ℕ → ℕ → ℕ} {l' k : ℕ} (hK : ∀ k < 151, K l' k < 2 ^ 68)
    (hk : k < 151) :
    massConvolutionTOf K l' k = ∑ k' ∈ range 151, cond (Nat.beq (k + 150 - k') 150) 0
      (massMuNeg (Nat.sub (max (k + 150 - k') 150) (min (k + 150 - k') 150))) * K l' k' := by
  unfold massConvolutionTOf massMsymRow massConvRowOf
  rw [show k + 150 = k + (151 - 1) from rfl]
  rw [slot_mul_window_eq_sum (a := 2 ^ 64) (b := 2 ^ 68) (fun s _ ↦ ?_)
    (fun u hu ↦ (hK u hu).le) (by norm_num) hk]
  cases Nat.beq s 150
  · exact massMuNeg_le _
  · exact Nat.zero_le _

/-- The Hankel convolution. -/
theorem massConvolutionH_eq {K : ℕ → ℕ → ℕ} {c l' k : ℕ} (hK : ∀ k < 151, K l' k < 2 ^ 68)
    (hk : k < 151) :
    massConvolutionHOf K c l' k = ∑ k' ∈ range 151, K l' k' *
      cond (Nat.beq (k' + (k + massShift c)) 0) 0 (massMuNeg (k' + (k + massShift c))) := by
  have hδ : massShift c ≤ 1 := by unfold massShift; split_ifs <;> omega
  set v : ℕ → ℕ := fun d ↦ cond (Nat.beq d 0) 0 (massMuNeg d)
  have hrow : massMHankRow = packSlots 144 303 fun j ↦ v (303 - 1 - j) := rfl
  unfold massConvolutionHOf massConvRowOf
  rw [hrow, slot_packSlots_mul (fun q _ ↦ packedConvolution_lt_of_le (a := 2 ^ 68)
    (b := 2 ^ 64) (fun u hu ↦ (hK u hu).le) (fun j _ ↦ ?_)
    (by norm_num) q) (by omega)]
  · rw [show 302 - (k + massShift c) = 303 - 1 - (k + massShift c) from rfl,
      packedConvolution_reverse_right_eq 151 303 _ _ (by omega)]
  · simp only [v]
    cases (303 - 1 - j).beq 0
    · exact massMuNeg_le _
    · exact Nat.zero_le _

/-- The coefficient `u` from the convolutions is `∑ₖ' K̃ₗ'ₖ' massS c k k'`. -/
theorem massUOf_eq {c l' k : ℕ} (hK : ∀ k < 151, massConv c l' k < 2 ^ 68) (hk : k < 151) :
    massUOf (massConv c) c l' k = ∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massS c k k' := by
  set CT := ∑ k' ∈ range 151, cond (Nat.beq (k + 150 - k') 150) 0
    (massMuNeg (Nat.sub (max (k + 150 - k') 150) (min (k + 150 - k') 150))) * massConv c l' k'
  set CH := ∑ k' ∈ range 151, massConv c l' k' *
    cond (Nat.beq (k' + (k + massShift c)) 0) 0 (massMuNeg (k' + (k + massShift c)))
  have hT : ∀ k' ∈ range 151, (massConv c l' k' : ℤ) * massMu (max k k' - min k k') =
      (if k' = k then 2 ^ 64 * (massConv c l' k : ℤ) else 0) -
        ((cond (Nat.beq (k + 150 - k') 150) 0 (massMuNeg (Nat.sub (max (k + 150 - k') 150)
          (min (k + 150 - k') 150))) * massConv c l' k' : ℕ) : ℤ) := by
    intro k' hk'
    have hk'' := mem_range.mp hk'
    by_cases he : k' = k
    · subst he
      simp [massMu]
      ring
    · have hne : max k k' - min k k' ≠ 0 := by omega
      have hb : Nat.beq (k + 150 - k') 150 = false := by
        rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      have hd : Nat.sub (max (k + 150 - k') 150) (min (k + 150 - k') 150) =
          max k k' - min k k' := by
        rw [Nat.sub_eq]; omega
      simp only [massMu, hne, ↓reduceIte, he, hb, Bool.cond_false, hd]
      push_cast
      ring
  have hA : ∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massMu (max k k' - min k k') =
      2 ^ 64 * (massConv c l' k : ℤ) - CT := by
    rw [sum_congr rfl hT, sum_sub_distrib, sum_ite_eq' (range 151) k]
    simp only [mem_range.mpr hk, ite_true]
    simp only [CT]
    push_cast
    rfl
  have hH : ∀ k' ∈ range 151, (massConv c l' k' : ℤ) * massMu (k + k' + massShift c) =
      (if k' = 0 ∧ k = 0 ∧ massShift c = 0 then 2 ^ 64 * (massConv c l' 0 : ℤ) else 0) -
        ((massConv c l' k' * cond (Nat.beq (k' + (k + massShift c)) 0) 0
          (massMuNeg (k' + (k + massShift c))) : ℕ) : ℤ) := by
    intro k' _
    by_cases h0 : k + k' + massShift c = 0
    · have h1 : k' = 0 ∧ k = 0 ∧ massShift c = 0 := by omega
      obtain ⟨rfl, rfl, h3⟩ := h1
      simp [massMu, h3]
      ring
    · have h1 : ¬ (k' = 0 ∧ k = 0 ∧ massShift c = 0) := by omega
      have hb : Nat.beq (k + k' + massShift c) 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      simp only [massMu, h0, ↓reduceIte, h1,
        show k' + (k + massShift c) = k + k' + massShift c by ring, hb, Bool.cond_false]
      push_cast
      ring
  have hB : ∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massMu (k + k' + massShift c) =
      (if k = 0 ∧ massShift c = 0 then 2 ^ 64 * (massConv c l' 0 : ℤ) else 0) - CH := by
    rw [sum_congr rfl hH, sum_sub_distrib]
    have hfirst : ∑ k' ∈ range 151, (if k' = 0 ∧ k = 0 ∧ massShift c = 0 then
        2 ^ 64 * (massConv c l' 0 : ℤ) else 0) =
        if k = 0 ∧ massShift c = 0 then 2 ^ 64 * (massConv c l' 0 : ℤ) else 0 := by
      by_cases h0 : k = 0 ∧ massShift c = 0
      · simp only [h0, and_self, and_true, ite_true]
        rw [sum_eq_single 0 (fun b _ hb ↦ by simp [hb])
          (fun h ↦ absurd (mem_range.mpr (by norm_num)) h)]
        simp
      · simp only [h0, ite_false]
        refine sum_eq_zero fun k' _ ↦ ?_
        split_ifs with h
        · exfalso; tauto
        · rfl
    rw [hfirst]
    simp only [CH]
    push_cast
    rfl
  have hsplit : ∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massS c k k' =
      ∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massMu (max k k' - min k k') +
        massSign c * ∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massMu (k + k' + massShift c) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k' _ ↦ by simp only [massS]; ring
  unfold massUOf
  rw [massConvolutionT_eq hK hk, massConvolutionH_eq hK hk, hsplit, hA, hB]

/-- Column `l'` before the diagonal correction. -/
def massHatCore (c l' : ℕ) : ℕ :=
  packedRowCombination massWidth 150 151 (2 ^ 142)
    (fun k ↦ (massUOf (massConv c) c l' k + 2 ^ 142).toNat) (massConvTRow c) %
      2 ^ (massWidth * 150)

/-- The integer Gram matrix with the diagonal raised by `(∑ₗ ∑ₖ K̃ₗₖ)(∑ₖ K̃ₗₖ)`. -/
def massHatPlus (c l l' : ℕ) : ℤ :=
  massHat c l l' + if l = l' then
    ((massRowSumTotalOf (massConv c) * massRowSumOf (massConv c) l : ℕ) : ℤ) else 0

set_option exponentiation.threshold 200000 in
/-- Slot `149 - l` of the core column `l'` is `massHat c l l'`. -/
theorem signedSlot_massHatCore (h : massConvBoundCheck = true) {c l l' : ℕ} (hc : c < 3)
    (hl : l < 150) (hl' : l' < 150) :
    signedSlot massWidth (149 - l) (massHatCore c l') = massHat c l l' := by
  have hK : ∀ k < 151, massConv c l' k < 2 ^ 68 := fun k hk ↦ massConv_lt_of_check h hc hl' hk
  have hKl : ∀ k < 151, massConv c l k < 2 ^ 68 := fun k hk ↦ massConv_lt_of_check h hc hl hk
  have hub : ∀ k < 151, |massUOf (massConv c) c l' k| ≤ 2 ^ 141 := by
    intro k hk
    rw [massUOf_eq hK hk]
    calc |∑ k' ∈ range 151, (massConv c l' k' : ℤ) * massS c k k'| ≤
          ∑ k' ∈ range 151, |(massConv c l' k' : ℤ) * massS c k k'| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k' ∈ range 151, (2 ^ 68 * 2 ^ 65 : ℤ) := by
          refine sum_le_sum fun k' hk' ↦ ?_
          rw [abs_mul, Nat.abs_cast]
          have h1 : (massConv c l' k' : ℤ) ≤ 2 ^ 68 := by
            exact_mod_cast (hK k' (mem_range.mp hk')).le
          exact mul_le_mul h1 (abs_massS_le c k k') (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 141 := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  have hcoef : ∀ k < 151, (((massUOf (massConv c) c l' k + 2 ^ 142).toNat : ℕ) : ℤ) -
      (2 ^ 142 : ℕ) = massUOf (massConv c) c l' k := by
    intro k hk
    have := (abs_le.mp (hub k hk)).1
    rw [Int.toNat_of_nonneg (by linarith)]
    push_cast
    ring
  have hT : ∀ k < 151, signedSlot massWidth (149 - l) (massConvTRow c k) = massConv c l k := by
    intro k hk
    have hfit : FitsSlot massWidth ((massConv c l k : ℕ) : ℤ) := by
      apply fitsSlot_of_natAbs_le (m := 2 ^ 68) (by rw [Int.natAbs_natCast]; exact (hKl k hk).le)
      unfold massWidth; norm_num
    have hidx : 149 - (149 - l) = l := by omega
    unfold massConvTRow
    rw [signedSlot_biasedPack (by omega) (by rw [hidx]; exact hfit), hidx]
  have hTlt : ∀ k < 151, massConvTRow c k < 2 ^ (massWidth * 150) := fun k _ ↦ biasedPack_lt _ _ _
  have hTb : ∀ k < 151, ∀ t < 150,
      (signedSlot massWidth t (massConvTRow c k)).natAbs ≤ 2 ^ 68 := by
    intro k hk t ht
    have h3 : signedSlot massWidth t (massConvTRow c k) = massConv c (149 - t) k := by
      unfold massConvTRow
      rw [signedSlot_biasedPack ht]
      apply fitsSlot_of_natAbs_le (m := 2 ^ 68) (by
        rw [Int.natAbs_natCast]; exact (massConv_lt_of_check h hc (by omega : 149 - t < 150) hk).le)
      unfold massWidth; norm_num
    rw [h3, Int.natAbs_natCast]
    exact (massConv_lt_of_check h hc (by omega : 149 - t < 150) hk).le
  have hfit : ∀ t < 150, FitsSlot massWidth (∑ k ∈ range 151,
      ((((massUOf (massConv c) c l' k + 2 ^ 142).toNat : ℕ) : ℤ) - (2 ^ 142 : ℕ)) *
        signedSlot massWidth t (massConvTRow c k)) := by
    intro t ht
    refine fitsSlot_sum_mul (a := 2 ^ 141) (b := 2 ^ 68) (fun k hk ↦ ?_) (fun k hk ↦ hTb k hk t ht)
      (by unfold massWidth; norm_num)
    rw [hcoef k hk]
    have := hub k hk
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  unfold massHatCore
  rw [signedSlot, slot_mod_two_pow (by omega), ← signedSlot,
    signedSlot_packedRowCombination hTlt hfit (by omega), massHat, ← sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hcoef k (mem_range.mp hk), hT k (mem_range.mp hk), massUOf_eq hK (mem_range.mp hk),
    sum_mul]
  exact sum_congr rfl fun k' _ ↦ by ring

/-- A checked 151-entry conversion row has sum at most `151 * 2^68`. -/
theorem massRowSumOf_lt (h : massConvBoundCheck = true) {c l : ℕ} (hc : c < 3) (hl : l < 150) :
    massRowSumOf (massConv c) l ≤ 151 * 2 ^ 68 := by
  unfold massRowSumOf
  rw [natSum_eq_sum]
  calc ∑ k ∈ range 151, massConv c l k ≤ ∑ _k ∈ range 151, 2 ^ 68 :=
        sum_le_sum fun k hk ↦ (massConv_lt_of_check h hc hl (mem_range.mp hk)).le
    _ = 151 * 2 ^ 68 := by simp

/-- A checked 150 by 151 conversion matrix has total sum at most `150 * 151 * 2^68`. -/
theorem massRowSumTotalOf_le (h : massConvBoundCheck = true) {c : ℕ} (hc : c < 3) :
    massRowSumTotalOf (massConv c) ≤ 150 * (151 * 2 ^ 68) := by
  unfold massRowSumTotalOf
  rw [natSum_eq_sum]
  calc ∑ l ∈ range 150, massRowSumOf (massConv c) l ≤ ∑ _l ∈ range 150, 151 * 2 ^ 68 :=
        sum_le_sum fun l hl ↦ massRowSumOf_lt h hc (mem_range.mp hl)
    _ = 150 * (151 * 2 ^ 68) := by simp

/-- The conversion-bound check bounds each integer majorant Gram entry by the 151-by-151 pairing
estimate. -/
theorem natAbs_massHat_le (h : massConvBoundCheck = true) {c l l' : ℕ} (hc : c < 3)
    (hl : l < 150) (hl' : l' < 150) :
    (massHat c l l').natAbs ≤ 151 * 151 * (2 ^ 68 * 2 ^ 68 * 2 ^ 65) := by
  have hb : |massHat c l l'| ≤ ((151 * 151 * (2 ^ 68 * 2 ^ 68 * 2 ^ 65) : ℕ) : ℤ) := by
    unfold massHat
    calc |∑ k ∈ range 151, ∑ k' ∈ range 151, (massConv c l k : ℤ) * massConv c l' k' *
          massS c k k'| ≤ ∑ k ∈ range 151, ∑ k' ∈ range 151, |(massConv c l k : ℤ) *
            massConv c l' k' * massS c k k'| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _k ∈ range 151, ∑ _k' ∈ range 151, ((2 ^ 68 * 2 ^ 68 * 2 ^ 65 : ℕ) : ℤ) := by
          refine sum_le_sum fun k hk ↦ sum_le_sum fun k' hk' ↦ ?_
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
          have h1 : (massConv c l k : ℤ) ≤ 2 ^ 68 := by
            exact_mod_cast (massConv_lt_of_check h hc hl (mem_range.mp hk)).le
          have h2 : (massConv c l' k' : ℤ) ≤ 2 ^ 68 := by
            exact_mod_cast (massConv_lt_of_check h hc hl' (mem_range.mp hk')).le
          push_cast
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) (abs_massS_le c k k')
            (abs_nonneg _) (by positivity)
      _ = ((151 * 151 * (2 ^ 68 * 2 ^ 68 * 2 ^ 65) : ℕ) : ℤ) := by
          simp only [sum_const, card_range, nsmul_eq_mul]; push_cast
  rw [Int.abs_eq_natAbs] at hb
  exact_mod_cast hb

set_option exponentiation.threshold 200000 in
/-- **The stored columns.** Slot `149 - l` of `massHatColumn c l'` is `massHatPlus c l l'`, and
the column fits its `150` slots. -/
theorem massHatColumn_spec (h : massConvBoundCheck = true) {c l' : ℕ} (hc : c < 3)
    (hl' : l' < 150) :
    massHatColumn c l' < 2 ^ (massWidth * 150) ∧ ∀ l < 150,
      signedSlot massWidth (149 - l) (massHatColumn c l') = massHatPlus c l l' := by
  set A := massRowSumTotalOf (massConv c) * massRowSumOf (massConv c) l'
  have hcol : massHatColumn c l' = massHatCore c l' + A * 2 ^ (massWidth * (149 - l')) := rfl
  have hC : massHatCore c l' < 2 ^ (massWidth * 150) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hA : A ≤ 150 * (151 * 2 ^ 68) * (151 * 2 ^ 68) :=
    Nat.mul_le_mul (massRowSumTotalOf_le h hc) (massRowSumOf_lt h hc hl')
  have hslotC : ∀ l < 150, (slot massWidth (149 - l) (massHatCore c l') : ℤ) =
      massHat c l l' + slotBias massWidth := fun l hl ↦ by
    rw [← signedSlot_massHatCore h hc hl hl', signedSlot]; ring
  have hfit : slot massWidth (149 - l') (massHatCore c l') + A < 2 ^ massWidth := by
    have h1 := hslotC l' hl'
    have h2 := natAbs_massHat_le h hc hl' hl'
    have h3 : (massHat c l' l' : ℤ) ≤ ((151 * 151 * (2 ^ 68 * 2 ^ 68 * 2 ^ 65) : ℕ) : ℤ) := by
      have := Int.le_natAbs (a := massHat c l' l'); exact this.trans (by exact_mod_cast h2)
    have h4 : (slot massWidth (149 - l') (massHatCore c l') : ℤ) + A <
        ((2 ^ massWidth : ℕ) : ℤ) := by
      rw [h1]
      have hA' : (A : ℤ) ≤ ((150 * (151 * 2 ^ 68) * (151 * 2 ^ 68) : ℕ) : ℤ) := by
        exact_mod_cast hA
      unfold massWidth at *
      rw [slotBias_succ]
      push_cast at h3 hA' ⊢
      linarith
    exact_mod_cast h4
  obtain ⟨hlt, hsl⟩ := slot_add_mul_pow_slot hC (by omega : 149 - l' < 150) hfit
  refine ⟨hcol ▸ hlt, fun l hl ↦ ?_⟩
  rw [hcol, signedSlot, hsl (149 - l) (by omega)]
  push_cast
  rw [hslotC l hl]
  unfold massHatPlus
  by_cases he : l = l'
  · subst he
    simp only [↓reduceIte, A]
    ring
  · have : 149 - l ≠ 149 - l' := by omega
    simp only [this, ↓reduceIte, he]
    ring

/-- **The corrected matrix bounds the exact Gram form.** For every vector `v`, the form of
`2^193 M` with `M = ∑_b w_b massTheta c l (θ_b) massTheta c l' (θ_b)` is at most the form of
`massHatPlus c`. -/
theorem sum_sum_massTheta_le_massHatPlus {c : ℕ} (hc : c < 3) (v : ℕ → ℝ) :
    ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * ((2 : ℝ) ^ 193 *
      ∑ b : Fin 613, quarterSinWeight 612 b *
        (massTheta c l (b * Real.pi / (2 * 612)) * massTheta c l' (b * Real.pi / (2 * 612)))) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHatPlus c l l' : ℝ) := by
  set rs : ℕ → ℝ := fun l ↦ ∑ k ∈ range 151, (massConv c l k : ℝ)
  have hrs : ∀ l, 0 ≤ rs l := fun l ↦ sum_nonneg fun _ _ ↦ by positivity
  have herr : ∀ l l', v l * v l' * ((2 : ℝ) ^ 193 * ∑ b : Fin 613, quarterSinWeight 612 b *
      (massTheta c l (b * Real.pi / (2 * 612)) * massTheta c l' (b * Real.pi / (2 * 612)))) ≤
      v l * v l' * (massHat c l l' : ℝ) + |v l| * |v l'| * (rs l * rs l') := by
    intro l l'
    have h := abs_sum_massTheta_sub_massHat_le hc l l'
    have h2 : v l * v l' * (((2 : ℝ) ^ 193 * ∑ b : Fin 613, quarterSinWeight 612 b *
        (massTheta c l (b * Real.pi / (2 * 612)) * massTheta c l' (b * Real.pi / (2 * 612)))) -
          massHat c l l') ≤ |v l| * |v l'| * (rs l * rs l') := by
      calc _ ≤ |v l * v l' * (((2 : ℝ) ^ 193 * ∑ b : Fin 613, quarterSinWeight 612 b *
            (massTheta c l (b * Real.pi / (2 * 612)) *
              massTheta c l' (b * Real.pi / (2 * 612)))) - massHat c l l')| := le_abs_self _
        _ = |v l| * |v l'| * |((2 : ℝ) ^ 193 * ∑ b : Fin 613, quarterSinWeight 612 b *
            (massTheta c l (b * Real.pi / (2 * 612)) *
              massTheta c l' (b * Real.pi / (2 * 612)))) - massHat c l l'| := by
            rw [abs_mul, abs_mul]
        _ ≤ |v l| * |v l'| * (rs l * rs l') := mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  calc _ ≤ ∑ l ∈ range 150, ∑ l' ∈ range 150,
        (v l * v l' * (massHat c l l' : ℝ) + |v l| * |v l'| * (rs l * rs l')) :=
        sum_le_sum fun l _ ↦ sum_le_sum fun l' _ ↦ herr l l'
    _ = ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHat c l l' : ℝ) +
        (∑ l ∈ range 150, |v l| * rs l) ^ 2 := by
        rw [sq, sum_mul_sum]
        simp only [sum_add_distrib]
        congr 1
        exact sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ by ring
    _ ≤ ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHat c l l' : ℝ) +
        (∑ l ∈ range 150, rs l) * ∑ l ∈ range 150, rs l * v l ^ 2 := by
        gcongr
        calc (∑ l ∈ range 150, |v l| * rs l) ^ 2 =
              (∑ l ∈ range 150, √(rs l) * (√(rs l) * |v l|)) ^ 2 := by
              congr 1
              refine sum_congr rfl fun l _ ↦ ?_
              rw [← mul_assoc, Real.mul_self_sqrt (hrs l)]; ring
          _ ≤ (∑ l ∈ range 150, √(rs l) ^ 2) * ∑ l ∈ range 150, (√(rs l) * |v l|) ^ 2 :=
              sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (∑ l ∈ range 150, rs l) * ∑ l ∈ range 150, rs l * v l ^ 2 := by
              congr 1
              · exact sum_congr rfl fun l _ ↦ Real.sq_sqrt (hrs l)
              · refine sum_congr rfl fun l _ ↦ ?_
                rw [mul_pow, Real.sq_sqrt (hrs l), sq_abs]
    _ = ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHatPlus c l l' : ℝ) := by
        have hRS : ((massRowSumTotalOf (massConv c) : ℕ) : ℝ) = ∑ l ∈ range 150, rs l := by
          simp only [massRowSumTotalOf, massRowSumOf, natSum_eq_sum, rs]
          push_cast
          rfl
        have hrsl : ∀ l, ((massRowSumOf (massConv c) l : ℕ) : ℝ) = rs l := fun l ↦ by
          simp only [massRowSumOf, natSum_eq_sum, rs]
          push_cast
          rfl
        have hdiag : ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' *
            (if l = l' then ((massRowSumTotalOf (massConv c) * massRowSumOf (massConv c) l : ℕ) :
              ℝ) else 0) = (∑ l ∈ range 150, rs l) * ∑ l ∈ range 150, rs l * v l ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun l hl ↦ ?_
          rw [sum_eq_single l (fun l' _ hl' ↦ by simp [Ne.symm hl']) (fun h' ↦ absurd hl h')]
          simp only [ite_true]
          push_cast
          rw [hRS, hrsl]
          ring
        unfold massHatPlus
        push_cast
        simp only [mul_add, sum_add_distrib]
        rw [← hdiag]
        congr 1
        refine sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ ?_
        split_ifs <;> push_cast <;> ring

end NavierStokes.Nonuniqueness.FiniteRank
