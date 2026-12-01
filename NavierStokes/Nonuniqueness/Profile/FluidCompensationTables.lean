/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationConversion
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationData
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationIdentities
public import NavierStokes.Nonuniqueness.Profile.RefinedData
public import CAS.Numerics.PackedRowSums
import NavierStokes.Nonuniqueness.Profile.FiniteRank.BiasRow

/-!
# The stored tables of the gradient certificate

The certificate modules check finitely many facts about the stored tables. The checks, with the
consequences that the evaluation of a node uses, are:

* data (`fluidDataRowCheck`, `Certificates.FluidRadialRows*`, `Certificates.FluidSwirlRows*`): every
  refined radial and swirl coefficient is its stored numerator over `2 ^ 136`, every numerator is
  at most `2 ^ 140`; the divergence rows are the three-term stencil of the radial numerators;
* conversion tables (`Certificates.FluidConversionTables*`): the stored rows are their definitions,
  so, once the stored central binomial coefficients are checked (`centralBinomLiteral_check`), every
  entry is within `1 / 2` of `2 ^ 80` times its rational value, and at most `2 ^ 89`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-! ### Data -/

/-- A stored data row holds the grid numerators of its `150` words, each at most `2 ^ 140`. -/
def fluidDataRowCheck (row words : ℕ) : Bool :=
  gridRowCheck 232 136 row words 150 && signedGuardCheck 232 141 150 row

/-- The radial numerator `x k l`, zero past the last radial index. -/
def fluidRadialNumerator (k l : ℕ) : ℤ :=
  if k < 1200 then signedSlot 232 l (fluidRadialRowAt k) else 0

/-- Passing all 1200 radial word checks identifies every published radial coefficient with its
signed 232-bit numerator divided by `2^136`. -/
theorem refinedRadial_eq_slot
    (hcert : ∀ m < 1200, fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) =
      true) (m : Fin 1200) (l : Fin 150) :
    (publishedCoefficient refinedRadialWords m l : ℝ) =
      (signedSlot 232 l (fluidRadialRowAt m) : ℝ) / 2 ^ 136 := by
  have h := hcert m m.isLt
  rw [Binary64WordTree.getNat_eq_get, fluidDataRowCheck, Bool.and_eq_true] at h
  rw [publishedCoefficient, Binary64WordTree.value, refinedRadialWords_get m l,
    binary64DyadicValue_slot_eq_toRat_of_gridRowCheck h.1 l.isLt,
    FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
  push_cast
  rfl

/-- Passing all 1200 swirl word checks identifies every published swirl coefficient with its signed
232-bit numerator divided by `2^136`. -/
theorem refinedSwirl_eq_slot
    (hcert : ∀ m < 1200, fluidDataRowCheck (fluidSwirlRowAt m) (refinedSwirlWordRows.getNat m) =
      true) (m : Fin 1200) (l : Fin 150) :
    (publishedCoefficient refinedSwirlWords m l : ℝ) =
      (signedSlot 232 l (fluidSwirlRowAt m) : ℝ) / 2 ^ 136 := by
  have h := hcert m m.isLt
  rw [Binary64WordTree.getNat_eq_get, fluidDataRowCheck, Bool.and_eq_true] at h
  rw [publishedCoefficient, Binary64WordTree.value, refinedSwirlWords_get m l,
    binary64DyadicValue_slot_eq_toRat_of_gridRowCheck h.1 l.isLt,
    FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
  push_cast
  rfl

/-- A passing fluid row check gives a fitted 150-slot row of width 232 and signed coefficients
bounded by `2^140`. -/
theorem fluidDataRow_bounds {row words : ℕ} (h : fluidDataRowCheck row words = true) :
    row < 2 ^ (232 * 150) ∧ ∀ l < 150, |signedSlot 232 l row| ≤ 2 ^ 140 := by
  rw [fluidDataRowCheck, Bool.and_eq_true] at h
  refine ⟨lt_of_signedGuardCheck h.2, fun l hl ↦ ?_⟩
  have h1 := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) h.2 hl
  rw [show slotBias 141 = 2 ^ 140 from slotBias_succ 140] at h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1

/-- A row of the divergence stencil: below `2 ^ (232 * 150)`, every signed slot is at most
`2 ^ 140` in absolute value. -/
private def FluidStencilRow (x : ℕ) : Prop :=
  x < 2 ^ (232 * 150) ∧ ∀ l < 150, |signedSlot 232 l x| ≤ 2 ^ 140

private theorem fluidStencilRow_cond {b : Bool} {x y : ℕ} (hx : b = true → FluidStencilRow x)
    (hy : b = false → FluidStencilRow y) : FluidStencilRow (cond b x y) := by
  cases b
  · exact hy rfl
  · exact hx rfl

/-- The three-term combination with coefficients within `2 ^ 12` of `2 ^ 12` of rows with
entries at most `2 ^ 140`: below `2 ^ (232 * 150)`, with the exact combination in every slot. -/
private theorem fluidStencil_spec {s rows : ℕ → ℕ}
    (hs : ∀ j < 3, ((s j : ℤ) - (2 ^ 12 : ℕ)).natAbs ≤ 2 ^ 12)
    (hrow : ∀ j, FluidStencilRow (rows j)) :
    packedRowCombination 232 150 3 (2 ^ 12) s rows < 2 ^ (232 * 150) ∧
      ∀ l < 150, signedSlot 232 l (packedRowCombination 232 150 3 (2 ^ 12) s rows) =
        ∑ j ∈ Finset.range 3, ((s j : ℤ) - (2 ^ 12 : ℕ)) * signedSlot 232 l (rows j) := by
  have hfit : ∀ k < 150, FitsSlot 232
      (∑ j ∈ Finset.range 3, ((s j : ℤ) - (2 ^ 12 : ℕ)) * signedSlot 232 k (rows j)) := by
    refine fun k hk ↦ fitsSlot_sum_mul (a := 2 ^ 12) (b := 2 ^ 140) hs (fun j _ ↦ ?_)
      (by norm_num)
    have := (hrow j).2 k hk
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  exact ⟨packedRowCombination_lt (fun j _ ↦ (hrow j).1) hfit,
    fun l hl ↦ signedSlot_packedRowCombination (fun j _ ↦ (hrow j).1) hfit hl⟩

private theorem fluidDivergenceRow_spec
    (hcert : ∀ m < 1200, fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) =
      true) {m : ℕ} (hm : m ≤ 1200) :
    fluidDivergenceRow m < 2 ^ (232 * 150) ∧ ∀ l < 150,
      signedSlot 232 l (fluidDivergenceRow m) = 3 * fluidRadialNumerator m l +
        m * fluidRadialNumerator (m - 1) l - (m + 1) * fluidRadialNumerator (m + 1) l := by
  have hB : FluidStencilRow (biasRow 232 150) := by
    refine ⟨Nonuniqueness.FiniteRank.biasRow_lt' (by norm_num), fun l hl ↦ ?_⟩
    rw [Nonuniqueness.FiniteRank.signedSlot_biasRow (by norm_num) hl]
    positivity
  have hR : ∀ k, k < 1200 → FluidStencilRow (fluidRadialRowAt k) :=
    fun k hk ↦ fluidDataRow_bounds (hcert k hk)
  have hrow : ∀ j, FluidStencilRow
      (cond (Nat.beq j 0) (cond (Nat.blt m 1200) (fluidRadialRowAt m) (biasRow 232 150))
        (cond (Nat.beq j 1)
          (cond (Nat.beq m 0) (biasRow 232 150) (fluidRadialRowAt (m - 1)))
          (cond (Nat.blt (m + 1) 1200) (fluidRadialRowAt (m + 1)) (biasRow 232 150)))) := by
    intro j
    refine fluidStencilRow_cond (fun _ ↦ fluidStencilRow_cond (fun h ↦ hR m (Nat.blt_eq.mp h))
      fun _ ↦ hB) fun _ ↦ fluidStencilRow_cond (fun _ ↦ fluidStencilRow_cond (fun _ ↦ hB)
        fun h ↦ hR _ ?_) fun _ ↦ fluidStencilRow_cond (fun h ↦ hR _ (Nat.blt_eq.mp h)) fun _ ↦ hB
    have : m ≠ 0 := fun e ↦ by simp [e] at h
    omega
  have key := fluidStencil_spec (s := fun j ↦ cond (Nat.beq j 0) (2 ^ 12 + 3)
    (cond (Nat.beq j 1) (2 ^ 12 + m) (2 ^ 12 - (m + 1))))
    (fun j _ ↦ by simp only [cond_eq_ite, Nat.beq_eq]; split_ifs <;> push_cast <;> omega) hrow
  unfold fluidDivergenceRow
  refine ⟨key.1, fun l hl ↦ ?_⟩
  rw [key.2 l hl]
  have hBz := Nonuniqueness.FiniteRank.signedSlot_biasRow (w := 232) (by norm_num) hl
  have hc : ((2 ^ 12 - (m + 1) : ℕ) : ℤ) = 2 ^ 12 - (m + 1) := by
    rw [Nat.cast_sub (show m + 1 ≤ 2 ^ 12 by norm_num; omega)]
    push_cast
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fluidRadialNumerator,
    cond_eq_ite, Nat.beq_eq, Nat.blt_eq, ↓reduceIte, Nat.reduceEqDiff, hc]
  split_ifs
  all_goals try simp only [hBz]
  -- `m = 0` is not substituted: comparing atoms at numerals would evaluate the stored rows
  all_goals first
    | (exfalso; omega)
    | (push_cast; ring1)
    | (have hm0 : (m : ℤ) = 0 := by exact_mod_cast ‹m = 0›
       push_cast
       simp only [hm0]
       ring1)

/-- The divergence row decodes to `3x_m + m x_(m-1) - (m+1) x_(m+1)` using the zero-extended radial
numerators. -/
theorem signedSlot_fluidDivergenceRow
    (hcert : ∀ m < 1200, fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) =
      true) {m l : ℕ} (hm : m ≤ 1200) (hl : l < 150) :
    signedSlot 232 l (fluidDivergenceRow m) = 3 * fluidRadialNumerator m l +
      m * fluidRadialNumerator (m - 1) l - (m + 1) * fluidRadialNumerator (m + 1) l :=
  (fluidDivergenceRow_spec hcert hm).2 l hl

/-- Every checked divergence row through index 1200 fits 150 slots of width 232 with coefficient
magnitude at most `2^152`. -/
theorem fluidDivergenceRow_bounds
    (hcert : ∀ m < 1200, fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) =
      true) {m : ℕ} (hm : m ≤ 1200) :
    fluidDivergenceRow m < 2 ^ (232 * 150) ∧
      ∀ l < 150, |signedSlot 232 l (fluidDivergenceRow m)| ≤ 2 ^ 152 := by
  refine ⟨(fluidDivergenceRow_spec hcert hm).1, fun l hl ↦ ?_⟩
  have hN : ∀ k, |fluidRadialNumerator k l| ≤ 2 ^ 140 := by
    intro k
    unfold fluidRadialNumerator
    split_ifs with hk
    · exact (fluidDataRow_bounds (hcert k hk)).2 l hl
    · simp
  rw [(fluidDivergenceRow_spec hcert hm).2 l hl]
  have hm' : (m : ℤ) ≤ 1200 := by exact_mod_cast hm
  have hm0 : (0 : ℤ) ≤ m := by positivity
  obtain ⟨h1, h1'⟩ := abs_le.mp (hN m)
  obtain ⟨h2, h2'⟩ := abs_le.mp (hN (m - 1))
  obtain ⟨h3, h3'⟩ := abs_le.mp (hN (m + 1))
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hm0 (sub_nonneg.mpr h2'),
    mul_nonneg hm0 (neg_le_iff_add_nonneg.mp h2),
    mul_nonneg (by linarith : (0 : ℤ) ≤ m + 1) (sub_nonneg.mpr h3'),
    mul_nonneg (by linarith : (0 : ℤ) ≤ m + 1) (neg_le_iff_add_nonneg.mp h3)]

/-! ### Conversion tables -/

/-- The stored conversion rows are their definitions and every entry is at most `2 ^ 89`. -/
def fluidConversionCheck (l : ℕ) : Bool :=
  Nat.beq (fluidConvYRowAt l) (fluidConvYRow l) &&
    Nat.beq (fluidConvDYRowAt l) (fluidConvDYRow l) &&
    Nat.beq (fluidConvPolRowAt l) (fluidConvPolRow l) &&
    Nat.beq (fluidConvDPolRowAt l) (fluidConvDPolRow l) &&
    Nat.beq (fluidConvCPolSRowAt l) (fluidConvCPolSRow l) &&
    Nat.beq (fluidConvSwDRowAt l) (fluidConvSwDRow l) &&
    signedGuardCheck 160 90 151 (fluidConvYRowAt l) &&
    signedGuardCheck 160 90 151 (fluidConvDYRowAt l) &&
    signedGuardCheck 160 90 151 (fluidConvPolRowAt l) &&
    signedGuardCheck 160 90 151 (fluidConvDPolRowAt l) &&
    signedGuardCheck 160 90 151 (fluidConvCPolSRowAt l) &&
    signedGuardCheck 160 90 150 (fluidConvSwDRowAt l)

/-- The stored row `l` of conversion table `t`. -/
def fluidConvRowAt (t l : ℕ) : ℕ :=
  cond (Nat.beq t 0) (fluidConvYRowAt l) (cond (Nat.beq t 1) (fluidConvDYRowAt l)
    (cond (Nat.beq t 2) (fluidConvPolRowAt l) (cond (Nat.beq t 3) (fluidConvDPolRowAt l)
      (cond (Nat.beq t 4) (fluidConvCPolSRowAt l) (fluidConvSwDRowAt l)))))

private theorem fluidCn_eq
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = PDE.Analysis.centralBinomRec n)
    {l j : ℕ} (hl : l < 150) (hj : j ≤ 150) : fluidCn l j = conversionNumerator 150 l j :=
  conversionNumeratorFast_eq hcb (by omega)

/-- Every conversion numerator is at most `2 ^ 601`: the coefficients of `P_{2 l + 2} (cos θ)`
in the modes `cos (2 j θ)` are at most `2`. -/
private theorem conversionNumerator_le {l : ℕ} (hl : l < 150) (j : ℕ) :
    conversionNumerator 150 l j ≤ 2 ^ 601 := by
  unfold conversionNumerator
  by_cases hj : j ≤ l + 1
  · rw [ite_eq_left hj]
    have hc : (if j = 0 then 1 else 2) ≤ 2 := by split_ifs <;> norm_num
    have h4 : 2 * (4 ^ (l + 1 + j) * 4 ^ (l + 1 - j) * 2 ^ (4 * 150 - 4 * (l + 1))) =
        2 ^ 601 := by
      rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      omega
    calc _ ≤ 2 * 4 ^ (l + 1 + j) * 4 ^ (l + 1 - j) * 2 ^ (4 * 150 - 4 * (l + 1)) := by
          gcongr
          · exact Nat.centralBinom_le_four_pow _
          · exact Nat.centralBinom_le_four_pow _
      _ = 2 * (4 ^ (l + 1 + j) * 4 ^ (l + 1 - j) * 2 ^ (4 * 150 - 4 * (l + 1))) := by ring
      _ = 2 ^ 601 := h4
  · rw [ite_eq_right hj]
    exact Nat.zero_le _

/-- The nearest integer `⌊(2 ^ 81 num + den) / (2 den)⌋` to `2 ^ 80 num / den` is within `1 / 2` of
it. -/
private theorem abs_roundEntry_sub_le (num den : ℕ) (hden : 0 < den) :
    |(((num * 2 ^ 81 + den) / (2 * den) : ℕ) : ℝ) - 2 ^ 80 * ((num : ℝ) / den)| ≤ 1 / 2 := by
  set q := (num * 2 ^ 81 + den) / (2 * den)
  have hlo : q * (2 * den) ≤ num * 2 ^ 81 + den := Nat.div_mul_le_self _ _
  have hhi : num * 2 ^ 81 + den < q * (2 * den) + 2 * den := Nat.lt_div_mul_add (by omega)
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hlo' : (q : ℝ) * (2 * den) ≤ num * 2 ^ 81 + den := by exact_mod_cast hlo
  have hhi' : (num : ℝ) * 2 ^ 81 + den < q * (2 * den) + 2 * den := by exact_mod_cast hhi
  rw [show 2 ^ 80 * ((num : ℝ) / den) = num * 2 ^ 80 / den by ring, abs_le]
  constructor
  · have : (num : ℝ) * 2 ^ 80 / den ≤ q + 1 / 2 := by
      rw [div_le_iff₀ hd]
      linarith
    linarith
  · have : (q : ℝ) - 1 / 2 ≤ num * 2 ^ 80 / den := by
      rw [le_div_iff₀ hd]
      linarith
    linarith

private theorem fluidConvEntry_false (num den : ℕ) :
    fluidConvEntry false num den = 2 ^ 159 + (num * 2 ^ 81 + den) / (2 * den) := by
  change 2 ^ 159 + (num <<< 81 + den) / (2 * den) = _
  rw [Nat.shiftLeft_eq]

private theorem fluidConvEntry_true (num den : ℕ) :
    fluidConvEntry true num den = 2 ^ 159 - (num * 2 ^ 81 + den) / (2 * den) := by
  change 2 ^ 159 - (num <<< 81 + den) / (2 * den) = _
  rw [Nat.shiftLeft_eq]

/-- A row of nearest integers to `2 ^ 80 num j / 2 ^ 600` with `num j ≤ 2 ^ 601`. -/
private theorem signedSlot_fluidConvPosRow {x : ℕ} {num : ℕ → ℕ}
    (hnum : ∀ j < 151, num j ≤ 2 ^ 601)
    (hx : x = packSlots 160 151 fun j ↦ fluidConvEntry false (num j) (2 ^ 600)) {j : ℕ}
    (hj : j < 151) :
    |(signedSlot 160 j x : ℝ) - 2 ^ 80 * ((num j : ℝ) / 2 ^ 600)| ≤ 1 / 2 := by
  have hf : ∀ k < 151, fluidConvEntry false (num k) (2 ^ 600) < 2 ^ 160 := by
    intro k hk
    have hr : (num k * 2 ^ 81 + 2 ^ 600) / (2 * 2 ^ 600) < 2 ^ 159 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have := hnum k hk
      omega
    rw [fluidConvEntry_false]
    omega
  rw [hx, signedSlot, slot_packed_eq hf, ite_eq_left hj, fluidConvEntry_false,
    show slotBias 160 = 2 ^ 159 from slotBias_succ 159]
  have := abs_roundEntry_sub_le (num j) (2 ^ 600) (by positivity)
  set r := (num j * 2 ^ 81 + 2 ^ 600) / (2 * 2 ^ 600)
  rw [show ((2 ^ 159 + r : ℕ) : ℤ) - ((2 ^ 159 : ℕ) : ℤ) = r by push_cast; ring,
    Int.cast_natCast]
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

/-- A row of nearest integers to `-2 ^ 80 num j / den j` whose entries are at most `2 ^ 89`. -/
private theorem signedSlot_fluidConvNegRow {x : ℕ} {num den : ℕ → ℕ}
    (hx : x = packSlots 160 151 fun j ↦ fluidConvEntry true (num j) (den j))
    (hg : signedGuardCheck 160 90 151 x = true) {j : ℕ} (hj : j < 151) (hden : 0 < den j) :
    |(signedSlot 160 j x : ℝ) - 2 ^ 80 * -((num j : ℝ) / den j)| ≤ 1 / 2 := by
  have hf : ∀ k < 151, fluidConvEntry true (num k) (den k) < 2 ^ 160 := by
    intro k _
    rw [fluidConvEntry_true]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
  have hg' := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) hg hj
  rw [hx, show slotBias 90 = 2 ^ 89 from slotBias_succ 89, signedSlot, slot_packed_eq hf,
    ite_eq_left hj, fluidConvEntry_true, show slotBias 160 = 2 ^ 159 from slotBias_succ 159] at hg'
  rw [hx, signedSlot, slot_packed_eq hf, ite_eq_left hj, fluidConvEntry_true,
    show slotBias 160 = 2 ^ 159 from slotBias_succ 159]
  set r := (num j * 2 ^ 81 + den j) / (2 * den j)
  have hr : r ≤ 2 ^ 159 := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega)] at hg'
    norm_num at hg'
  have := abs_roundEntry_sub_le (num j) (den j) hden
  rw [show ((2 ^ 159 - r : ℕ) : ℤ) - ((2 ^ 159 : ℕ) : ℤ) = -(r : ℤ) by
    rw [Nat.cast_sub hr]; ring, Int.cast_neg, Int.cast_natCast, ← abs_neg]
  rw [show -(-(r : ℝ) - 2 ^ 80 * -((num j : ℝ) / den j)) = r - 2 ^ 80 * ((num j : ℝ) / den j) by
    ring]
  exact this

/-- The tail numerators are `2 ^ 600` times the tails of the conversion values. -/
private theorem fluidCnTail_eq
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = PDE.Analysis.centralBinomRec n)
    {l k : ℕ} (hl : l < 150) (hk : k ≤ 151) :
    (fluidCnTail l k : ℝ) = 2 ^ 600 * fluidConvTail l k := by
  have hfilter : (Finset.range 151).filter (fun j ↦ k ≤ j) = Finset.Ico k 151 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [fluidConvTail, ← Finset.sum_filter, hfilter, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
    fluidCnTail, natSum_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : k + i ≤ 150 := by
    rw [Finset.mem_range] at hi
    omega
  simp only [Nat.mul_eq, Nat.add_eq]
  rw [fluidCn_eq hcb hl hi', fluidConv]
  push_cast
  field_simp

private theorem cond_zero_le_self {b : Bool} {y : ℕ} : cond b y 0 ≤ y := by
  cases b <;> simp

/-- The exact row `((2 l + 1) [k = l] - [k ≤ l] - [k < l]) / 2`. -/
private theorem signedSlot_fluidConvSwDRow {l j : ℕ} (hl : l < 150) (hj : j < 150) :
    (signedSlot 160 j (fluidConvSwDRow l) : ℝ) = 2 ^ 80 * fluidConvValue 5 l j := by
  have hf : ∀ k < 150, Nat.sub (Nat.add (2 ^ 159)
      (cond (Nat.beq k l) (Nat.mul (Nat.add (Nat.mul 2 l) 1) (2 ^ 79)) 0))
      (Nat.add (cond (Nat.ble k l) (2 ^ 79) 0) (cond (Nat.blt k l) (2 ^ 79) 0)) < 2 ^ 160 := by
    intro k _
    simp only [cond_eq_ite, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq,
      Nat.sub_eq]
    split_ifs <;> omega
  rw [fluidConvSwDRow, signedSlot, slot_packed_eq hf, ite_eq_left hj,
    show slotBias 160 = 2 ^ 159 from slotBias_succ 159]
  change ((((2 ^ 159 + cond (Nat.beq j l) ((2 * l + 1) * 2 ^ 79) 0 -
    (cond (Nat.ble j l) (2 ^ 79) 0 + cond (Nat.blt j l) (2 ^ 79) 0) : ℕ) : ℤ) -
      ((2 ^ 159 : ℕ) : ℤ) : ℤ) : ℝ) = _
  have hle : cond (Nat.ble j l) (2 ^ 79) 0 + cond (Nat.blt j l) (2 ^ 79) 0 ≤
      2 ^ 159 + cond (Nat.beq j l) ((2 * l + 1) * 2 ^ 79) 0 := by
    have := cond_zero_le_self (b := Nat.ble j l) (y := 2 ^ 79)
    have := cond_zero_le_self (b := Nat.blt j l) (y := 2 ^ 79)
    omega
  rw [Nat.cast_sub hle]
  simp only [fluidConvValue, cond_eq_ite, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, ↓reduceIte,
    Nat.reduceEqDiff]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring1)

/-- The facts checked by `fluidConversionCheck`. -/
private theorem fluidConversionCheck_spec {l : ℕ} (h : fluidConversionCheck l = true) :
    fluidConvYRowAt l = fluidConvYRow l ∧ fluidConvDYRowAt l = fluidConvDYRow l ∧
      fluidConvPolRowAt l = fluidConvPolRow l ∧ fluidConvDPolRowAt l = fluidConvDPolRow l ∧
      fluidConvCPolSRowAt l = fluidConvCPolSRow l ∧ fluidConvSwDRowAt l = fluidConvSwDRow l ∧
      signedGuardCheck 160 90 151 (fluidConvYRowAt l) = true ∧
      signedGuardCheck 160 90 151 (fluidConvDYRowAt l) = true ∧
      signedGuardCheck 160 90 151 (fluidConvPolRowAt l) = true ∧
      signedGuardCheck 160 90 151 (fluidConvDPolRowAt l) = true ∧
      signedGuardCheck 160 90 151 (fluidConvCPolSRowAt l) = true ∧
      signedGuardCheck 160 90 150 (fluidConvSwDRowAt l) = true := by
  simp only [fluidConversionCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eY, eDY⟩, ePol⟩, eDPol⟩, eCPolS⟩, eSwD⟩, gY⟩, gDY⟩, gPol⟩, gDPol⟩,
    gCPolS⟩, gSwD⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true eY, Nat.eq_of_beq_eq_true eDY, Nat.eq_of_beq_eq_true ePol,
    Nat.eq_of_beq_eq_true eDPol, Nat.eq_of_beq_eq_true eCPolS, Nat.eq_of_beq_eq_true eSwD, gY,
    gDY, gPol, gDPol, gCPolS, gSwD⟩

/-- Checked conversion rows approximate `2^80` times the exact conversion within one half. Exact
values have magnitude at most `2^10` and signed numerators at most `2^89`; rows fit width 160 with
150 slots for kind 5 and 151 otherwise. -/
theorem signedSlot_fluidConvRowAt
    (hcert : ∀ l < 150, fluidConversionCheck l = true)
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = PDE.Analysis.centralBinomRec n)
    {t l j : ℕ} (ht : t < 6) (hl : l < 150) (hj : j < if t = 5 then 150 else 151) :
    |(signedSlot 160 j (fluidConvRowAt t l) : ℝ) - 2 ^ 80 * fluidConvValue t l j| ≤ 1 / 2 ∧
      |fluidConvValue t l j| ≤ 2 ^ 10 ∧
      fluidConvRowAt t l < 2 ^ (160 * if t = 5 then 150 else 151) ∧
      (signedSlot 160 j (fluidConvRowAt t l)).natAbs ≤ 2 ^ 89 := by
  have hrow : |(signedSlot 160 j (fluidConvRowAt t l) : ℝ) - 2 ^ 80 * fluidConvValue t l j| ≤
      1 / 2 ∧ fluidConvRowAt t l < 2 ^ (160 * if t = 5 then 150 else 151) ∧
      (signedSlot 160 j (fluidConvRowAt t l)).natAbs ≤ 2 ^ 89 := by
    obtain ⟨eY, eDY, ePol, eDPol, eCPolS, eSwD, gY, gDY, gPol, gDPol, gCPolS, gSwD⟩ :=
      fluidConversionCheck_spec (hcert l hl)
    have guard : ∀ {q x : ℕ}, signedGuardCheck 160 90 q x = true → j < q →
        x < 2 ^ (160 * q) ∧ (signedSlot 160 j x).natAbs ≤ 2 ^ 89 := by
      intro q x hg hjq
      have := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) hg hjq
      rw [show slotBias 90 = 2 ^ 89 from slotBias_succ 89] at this
      exact ⟨lt_of_signedGuardCheck hg, this⟩
    have hmu : 0 < fluidMu l := by
      simp only [fluidMu, Nat.mul_eq, Nat.add_eq]
      positivity
    have hcn : fluidCn l j = conversionNumerator 150 l j := by
      refine fluidCn_eq hcb hl ?_
      split_ifs at hj <;> omega
    interval_cases t
    · have hj' : j < 151 := by simpa using hj
      have r : fluidConvRowAt 0 l = fluidConvYRowAt l := by
        simp only [fluidConvRowAt, cond_eq_ite, Nat.beq_eq, ↓reduceIte, Nat.reduceEqDiff]
      have v : fluidConvValue 0 l j = (fluidCn l j : ℝ) / 2 ^ 600 := by
        simp only [fluidConvValue, fluidConv, ↓reduceIte, hcn]
      rw [r, v, show (if (0 : ℕ) = 5 then 150 else 151) = 151 by norm_num]
      refine ⟨?_, guard gY hj'⟩
      rw [fluidConvYRow] at eY
      exact signedSlot_fluidConvPosRow (num := fun j ↦ fluidCn l j)
        (fun k hk ↦ (fluidCn_eq hcb hl (by omega)).trans_le (conversionNumerator_le hl k)) eY
        hj'
    · have hj' : j < 151 := by simpa using hj
      have r : fluidConvRowAt 1 l = fluidConvDYRowAt l := by
        simp only [fluidConvRowAt, cond_eq_ite, Nat.beq_eq, ↓reduceIte, Nat.reduceEqDiff]
      have v : fluidConvValue 1 l j =
          -(((Nat.mul j (fluidCn l j) : ℕ) : ℝ) / ((2 ^ 600 : ℕ) : ℝ)) := by
        rw [Nat.mul_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcn]
        simp only [fluidConvValue, fluidConv, ↓reduceIte, Nat.reduceEqDiff]
        generalize (2 : ℝ) ^ 600 = K
        ring
      rw [r, v, show (if (1 : ℕ) = 5 then 150 else 151) = 151 by norm_num]
      refine ⟨?_, guard gDY hj'⟩
      rw [fluidConvDYRow] at eDY
      exact signedSlot_fluidConvNegRow (num := fun j ↦ Nat.mul j (fluidCn l j))
        (den := fun _ ↦ 2 ^ 600) eDY gDY hj' (by positivity)
    · have hj' : j < 151 := by simpa using hj
      have r : fluidConvRowAt 2 l = fluidConvPolRowAt l := by
        simp only [fluidConvRowAt, cond_eq_ite, Nat.beq_eq, ↓reduceIte, Nat.reduceEqDiff]
      have v : fluidConvValue 2 l j = -(((Nat.mul j (fluidCn l j) : ℕ) : ℝ) /
          ((Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600) : ℕ) : ℝ)) := by
        simp only [fluidConvValue, fluidConv, fluidMu, ↓reduceIte, Nat.reduceEqDiff, Nat.mul_eq,
          Nat.add_eq, hcn, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      rw [r, v, show (if (2 : ℕ) = 5 then 150 else 151) = 151 by norm_num]
      refine ⟨?_, guard gPol hj'⟩
      rw [fluidConvPolRow] at ePol
      exact signedSlot_fluidConvNegRow (num := fun j ↦ Nat.mul j (fluidCn l j))
        (den := fun _ ↦ Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600)) ePol gPol hj'
        (Nat.mul_pos (Nat.mul_pos (by norm_num) hmu) (by positivity))
    · have hj' : j < 151 := by simpa using hj
      have r : fluidConvRowAt 3 l = fluidConvDPolRowAt l := by
        simp only [fluidConvRowAt, cond_eq_ite, Nat.beq_eq, ↓reduceIte, Nat.reduceEqDiff]
      have v : fluidConvValue 3 l j = -(((Nat.mul (Nat.mul 2 (Nat.mul j j)) (fluidCn l j) : ℕ) :
          ℝ) / ((Nat.mul (fluidMu l) (2 ^ 600) : ℕ) : ℝ)) := by
        simp only [fluidConvValue, fluidConv, fluidMu, ↓reduceIte, Nat.reduceEqDiff, Nat.mul_eq,
          Nat.add_eq, hcn, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      rw [r, v, show (if (3 : ℕ) = 5 then 150 else 151) = 151 by norm_num]
      refine ⟨?_, guard gDPol hj'⟩
      rw [fluidConvDPolRow] at eDPol
      exact signedSlot_fluidConvNegRow
        (num := fun j ↦ Nat.mul (Nat.mul 2 (Nat.mul j j)) (fluidCn l j))
        (den := fun _ ↦ Nat.mul (fluidMu l) (2 ^ 600)) eDPol gDPol hj'
        (Nat.mul_pos hmu (by positivity))
    · have hj' : j < 151 := by simpa using hj
      have r : fluidConvRowAt 4 l = fluidConvCPolSRowAt l := by
        simp only [fluidConvRowAt, cond_eq_ite, Nat.beq_eq, ↓reduceIte, Nat.reduceEqDiff]
      have v : fluidConvValue 4 l j = -(((Nat.add (cond (Nat.beq j 0) 0 (fluidCnTail l j))
          (fluidCnTail l (Nat.add j 1)) : ℕ) : ℝ) /
            ((Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600) : ℕ) : ℝ)) := by
        simp only [fluidConvValue, fluidMu, ↓reduceIte, Nat.reduceEqDiff, Nat.mul_eq,
          Nat.add_eq, cond_eq_ite, Nat.beq_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_ite, Nat.cast_zero]
        rw [fluidCnTail_eq hcb (k := j) hl (by omega),
          fluidCnTail_eq hcb (k := j + 1) hl (by omega)]
        have hK : (2 : ℝ) ^ 600 ≠ 0 := by positivity
        generalize (2 : ℝ) ^ 600 = K at hK ⊢
        split_ifs
        · field_simp
          ring
        · field_simp
      rw [r, v, show (if (4 : ℕ) = 5 then 150 else 151) = 151 by norm_num]
      refine ⟨?_, guard gCPolS hj'⟩
      rw [fluidConvCPolSRow] at eCPolS
      exact signedSlot_fluidConvNegRow
        (num := fun k ↦ Nat.add (cond (Nat.beq k 0) 0 (fluidCnTail l k))
          (fluidCnTail l (Nat.add k 1)))
        (den := fun _ ↦ Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600)) eCPolS gCPolS hj'
        (Nat.mul_pos (Nat.mul_pos (by norm_num) hmu) (by positivity))
    · have hj' : j < 150 := by simpa using hj
      have r : fluidConvRowAt 5 l = fluidConvSwDRowAt l := by
        simp only [fluidConvRowAt, cond_eq_ite, Nat.beq_eq, ↓reduceIte, Nat.reduceEqDiff]
      rw [r, show (if (5 : ℕ) = 5 then 150 else 151) = 150 by norm_num]
      refine ⟨?_, guard gSwD hj'⟩
      rw [eSwD, signedSlot_fluidConvSwDRow hl hj', sub_self, abs_zero]
      norm_num
  obtain ⟨h1, h2, h3⟩ := hrow
  refine ⟨h1, ?_, h2, h3⟩
  have hs : |(signedSlot 160 j (fluidConvRowAt t l) : ℝ)| ≤ 2 ^ 89 := by
    have : |signedSlot 160 j (fluidConvRowAt t l)| ≤ 2 ^ 89 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h3
    exact_mod_cast this
  rw [abs_le] at h1 hs ⊢
  constructor <;> linarith [h1.1, h1.2, hs.1, hs.2]

end NavierStokes.SpectralProfile
