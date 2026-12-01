/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.GradientPolarTails
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedRadialSuffixLow
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedRadialSuffixHigh
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedSwirlSuffixLow
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedSwirlSuffixHigh
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPolarSuffix
public import CAS.Numerics.PairForms

/-!
# The cell computation of the gradient certificate

For an output column the certificate first forms the angular combinations of the stored suffix
columns, as packed combinations of whole columns: `gradientXiColumn j` of the radial columns,
`gradientSigmaColumn j` and `gradientSigmaZColumn u` of the polar columns, and
`gradientOmegaColumn u` of the swirl columns. Their slots are the column sequences of
`GradientConversion` and their polar stencil suffix sums (`signedSlot_gradientXiColumn` and its
companions). The cells `i < 1203` of a column are then processed in windows of `70` slots around
`64` consecutive cells: every cell reads consecutive slots of each sequence as pairs of natural
numbers and evaluates the cell formulas with natural-number arithmetic (`radialCellAbs`,
`swirlCellAbs`); by linearity the three quotient entries share the quotient forms of `ξ` and
`Σ`. The weighted column sums `∑_i |cell| i ^ a` are
`radialColumnSum` and `swirlColumnSum` (`radialColumnSum_eq`, `swirlColumnSum_eq`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-! ### Checked data and coefficients -/

/-- All 19 radial blocks pass the word-to-suffix checks for rows below 1200 and angular indices
below 150; the final block is masked at row 1200. -/
theorem refinedRadialSuffixBlockCheck_all : ∀ b < 19, refinedRadialSuffixBlockCheck b = true := by
  intro b hb
  rcases lt_or_ge b 10 with h | h
  · simpa using refinedRadialSuffixBlockCheck_low ⟨b, h⟩
  · have := refinedRadialSuffixBlockCheck_high ⟨b - 10, by omega⟩
    simp only at this
    rwa [Nat.sub_add_cancel h] at this

/-- All 19 swirl blocks pass the word-to-suffix checks for rows below 1200 and angular indices
below 150; the final block is masked at row 1200. -/
theorem refinedSwirlSuffixBlockCheck_all : ∀ b < 19, refinedSwirlSuffixBlockCheck b = true := by
  intro b hb
  rcases lt_or_ge b 10 with h | h
  · simpa using refinedSwirlSuffixBlockCheck_low ⟨b, h⟩
  · have := refinedSwirlSuffixBlockCheck_high ⟨b - 10, by omega⟩
    simp only at this
    rwa [Nat.sub_add_cancel h] at this

/-- The checked 768-bit signed slot `r ≤ 1208` of column `l < 150` is the radial suffix sum at `r
- 3`. Subtraction is in `ℕ`, so slots 0 through 3 repeat index zero. -/
theorem signedSlot_refinedRadialSuffixColumn' {l r : ℕ} (hl : l < 150) (hr : r ≤ 1208) :
    signedSlot 768 r (refinedRadialSuffixColumn l) = refinedRadialSuffix l (r - 3) :=
  signedSlot_refinedRadialSuffixColumn refinedRadialSuffixBlockCheck_all
    (fun l hl ↦ refinedRadialSuffixPaddingCheck_all ⟨l, hl⟩) hl hr

/-- The checked 1216-bit signed slot `r ≤ 1208` of column `l < 150` is the polar stencil suffix
sum at `r - 3`. Subtraction is in `ℕ`, so slots 0 through 3 repeat index zero. -/
theorem signedSlot_refinedPolarSuffixColumn' {l r : ℕ} (hl : l < 150) (hr : r ≤ 1208) :
    signedSlot 1216 r (refinedPolarSuffixColumn l) =
      stencilSuffix (refinedRadialSuffix l) (r - 3) :=
  signedSlot_refinedPolarSuffixColumn refinedRadialSuffixBlockCheck_all
    (fun l hl ↦ refinedRadialSuffixPaddingCheck_all ⟨l, hl⟩)
    (fun b hb ↦ refinedPolarSuffixBlockCheck_all ⟨b, hb⟩)
    (fun l hl ↦ refinedPolarSuffixPaddingCheck_all ⟨l, hl⟩) hl hr

/-- The checked 168-bit signed slot `r ≤ 1208` of column `l < 150` is the swirl suffix sum at `r -
3`. Subtraction is in `ℕ`, so slots 0 through 3 repeat index zero. -/
theorem signedSlot_refinedSwirlSuffixColumn' {l r : ℕ} (hl : l < 150) (hr : r ≤ 1208) :
    signedSlot 168 r (refinedSwirlSuffixColumn l) = refinedSwirlSuffix l (r - 3) :=
  signedSlot_refinedSwirlSuffixColumn refinedSwirlSuffixBlockCheck_all
    (fun l hl ↦ refinedSwirlSuffixPaddingCheck_all ⟨l, hl⟩) hl hr

private theorem natAbs_suffix_le {g : ℕ → ℤ} (hg : ∀ m, (g m).natAbs ≤ 2 ^ 140) (n : ℕ) :
    (∑ m ∈ Ico n 1200, g m).natAbs ≤ 1200 * 2 ^ 140 := by
  have h : |∑ m ∈ Ico n 1200, g m| ≤ ((1200 * 2 ^ 140 : ℕ) : ℤ) := by
    calc |∑ m ∈ Ico n 1200, g m| ≤ ∑ m ∈ Ico n 1200, |g m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Ico n 1200, ((2 ^ 140 : ℕ) : ℤ) := sum_le_sum fun m _ ↦ by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hg m
      _ = ((Ico n 1200).card * 2 ^ 140 : ℕ) := by push_cast; rw [sum_const, nsmul_eq_mul]
      _ ≤ ((1200 * 2 ^ 140 : ℕ) : ℤ) := by
          have : (Ico n 1200).card ≤ 1200 := by rw [Nat.card_Ico]; omega
          exact_mod_cast Nat.mul_le_mul_right _ this
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- Every radial suffix in a column `l < 150` has absolute numerator at most `1200 * 2^140`, from
at most 1200 grid numerators, including the empty suffix. -/
theorem natAbs_refinedRadialSuffix_le {l : ℕ} (hl : l < 150) (n : ℕ) :
    (refinedRadialSuffix l n).natAbs ≤ 1200 * 2 ^ 140 :=
  natAbs_suffix_le
    (fun m ↦ natAbs_refinedRadialNumerator_le refinedRadialSuffixBlockCheck_all m hl) n

/-- Every swirl suffix in a column `l < 150` has absolute numerator at most `1200 * 2^140`, from
at most 1200 grid numerators, including the empty suffix. -/
theorem natAbs_refinedSwirlSuffix_le {l : ℕ} (hl : l < 150) (n : ℕ) :
    (refinedSwirlSuffix l n).natAbs ≤ 1200 * 2 ^ 140 :=
  natAbs_suffix_le
    (fun m ↦ natAbs_refinedSwirlNumerator_le refinedSwirlSuffixBlockCheck_all m hl) n

/-- For `l < 150` and `n ≤ 1205`, the polar stencil suffix has absolute numerator at most `2414 *
(1200 * 2^140)`; the factor is `4 + 2 * 1205`. -/
theorem natAbs_stencilSuffix_refinedRadialSuffix_le {l : ℕ} (hl : l < 150) {n : ℕ}
    (hn : n ≤ 1205) :
    (stencilSuffix (refinedRadialSuffix l) n).natAbs ≤ 2414 * (1200 * 2 ^ 140) := by
  have hb : ∀ m, |(refinedRadialSuffix l m : ℤ)| ≤ ((1200 * 2 ^ 140 : ℕ) : ℤ) := fun m ↦ by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_refinedRadialSuffix_le hl m
  have h : |stencilSuffix (refinedRadialSuffix l) n| ≤ ((2414 * (1200 * 2 ^ 140) : ℕ) : ℤ) := by
    rw [stencilSuffix]
    have h1 := hb n
    have h2 := hb (n - 1)
    have h3 := hb (n + 1)
    have hn' : (n : ℤ) ≤ 1205 := by exact_mod_cast hn
    calc |4 * refinedRadialSuffix l n + n * (refinedRadialSuffix l (n - 1) -
          refinedRadialSuffix l (n + 1))| ≤ 4 * |refinedRadialSuffix l n| +
          n * (|refinedRadialSuffix l (n - 1)| + |refinedRadialSuffix l (n + 1)|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; norm_num
          · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ 4 * ((1200 * 2 ^ 140 : ℕ) : ℤ) + 1205 * (2 * ((1200 * 2 ^ 140 : ℕ) : ℤ)) := by
          gcongr
          linarith
      _ = ((2414 * (1200 * 2 ^ 140) : ℕ) : ℤ) := by norm_num
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-! ### Angular combinations of the columns -/

/-- The radial combination with coefficients `coef l` of the columns `l ≥ lo`. -/
def radialCombination (lo : ℕ) (coef : ℕ → ℕ) : ℕ :=
  packedRowCombination 768 1209 (150 - lo) 0 (fun k ↦ coef (lo + k))
    (fun k ↦ refinedRadialSuffixColumn (lo + k))

/-- The polar combination with coefficients `coef l` of the columns `l ≥ lo`. -/
def polarCombination (lo : ℕ) (coef : ℕ → ℕ) : ℕ :=
  packedRowCombination 1216 1209 (150 - lo) 0 (fun k ↦ coef (lo + k))
    (fun k ↦ refinedPolarSuffixColumn (lo + k))

/-- The column of `gradientXi j`. -/
def gradientXiColumn (j : ℕ) : ℕ := radialCombination (j - 1) fun l ↦ radialCoef l j

/-- The column of `stencilSuffix (gradientEta j)`. -/
def gradientSigmaColumn (j : ℕ) : ℕ := polarCombination (j - 1) fun l ↦ polarCoef l j

/-- The column of `stencilSuffix (gradientZeta u)`. -/
def gradientSigmaZColumn (u : ℕ) : ℕ :=
  let row := polarTailRow u
  polarCombination (u - 1) fun l ↦ polarSuffixCoefOf row l u

/-- The column of `gradientOmega u`. -/
def gradientOmegaColumn (u : ℕ) : ℕ :=
  packedRowCombination 168 1209 (150 - u) 0 (fun k ↦ swirlWeight u (u + k))
    (fun k ↦ refinedSwirlSuffixColumn (u + k))

private theorem sum_shift_of_zero {f : ℕ → ℤ} {lo : ℕ} (hlo : lo ≤ 150)
    (hf : ∀ l < lo, f l = 0) :
    ∑ k ∈ range (150 - lo), f (lo + k) = ∑ l ∈ range 150, f l := by
  rw [← Finset.sum_range_add_sum_Ico _ hlo, sum_eq_zero fun l hl ↦ hf l (mem_range.mp hl),
    zero_add, Finset.sum_Ico_eq_sum_range]

set_option exponentiation.threshold 1300 in
/-- Decoding slot `r ≤ 1208` of the 768-bit packed radial combination gives the integer sum over
`l < 150` at suffix index `r - 3`. The coefficients vanish below `lo ≤ 150` and are less than
`2^600` on the retained columns, preventing carries between slots. -/
theorem signedSlot_radialCombination {lo : ℕ} {coef : ℕ → ℕ} (hlo : lo ≤ 150)
    (hc : ∀ l, lo ≤ l → l < 150 → coef l < 2 ^ 600) (hz : ∀ l < lo, coef l = 0) {r : ℕ}
    (hr : r ≤ 1208) :
    signedSlot 768 r (radialCombination lo coef) =
      ∑ l ∈ range 150, (coef l : ℤ) * refinedRadialSuffix l (r - 3) := by
  unfold radialCombination
  have hrows : ∀ k < 150 - lo, refinedRadialSuffixColumn (lo + k) < 2 ^ (768 * 1209) :=
    fun k _ ↦ slot_lt _ _ _
  have hfit : ∀ r' < 1209, FitsSlot 768 (∑ k ∈ range (150 - lo),
      ((coef (lo + k) : ℤ) - (0 : ℕ)) *
        signedSlot 768 r' (refinedRadialSuffixColumn (lo + k))) := by
    intro r' hr'
    apply fitsSlot_sum_mul (a := 2 ^ 600) (b := 1200 * 2 ^ 140)
    · intro k hk
      have := hc (lo + k) (by omega) (by omega)
      push_cast
      rw [sub_zero, Int.natAbs_natCast]
      exact this.le
    · intro k hk
      rw [signedSlot_refinedRadialSuffixColumn' (by omega) (by omega)]
      exact natAbs_refinedRadialSuffix_le (by omega) _
    · calc 2 * (150 - lo) * 2 ^ 600 * (1200 * 2 ^ 140) ≤
            2 * 150 * 2 ^ 600 * (1200 * 2 ^ 140) := by gcongr; omega
        _ < 2 ^ 768 := by norm_num
  rw [signedSlot_packedRowCombination hrows hfit (by omega)]
  rw [← sum_shift_of_zero hlo fun l hl ↦ by rw [hz l hl]; simp]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [signedSlot_refinedRadialSuffixColumn' (by have := mem_range.mp hk; omega) hr]
  push_cast
  ring

set_option exponentiation.threshold 1300 in
/-- Decoding slot `r ≤ 1208` of the 1216-bit polar combination commutes with the polar stencil
suffix at natural index `r - 3`. Coefficients vanish below `lo ≤ 150` and are less than
`2^1030` on the retained columns, preventing carries between slots. -/
theorem signedSlot_polarCombination {lo : ℕ} {coef : ℕ → ℕ} (hlo : lo ≤ 150)
    (hc : ∀ l, lo ≤ l → l < 150 → coef l < 2 ^ 1030) (hz : ∀ l < lo, coef l = 0) {r : ℕ}
    (hr : r ≤ 1208) :
    signedSlot 1216 r (polarCombination lo coef) =
      stencilSuffix (fun n ↦ ∑ l ∈ range 150, (coef l : ℤ) * refinedRadialSuffix l n) (r - 3) := by
  unfold polarCombination
  have hrows : ∀ k < 150 - lo, refinedPolarSuffixColumn (lo + k) < 2 ^ (1216 * 1209) :=
    fun k _ ↦ slot_lt _ _ _
  have hfit : ∀ r' < 1209, FitsSlot 1216 (∑ k ∈ range (150 - lo),
      ((coef (lo + k) : ℤ) - (0 : ℕ)) *
        signedSlot 1216 r' (refinedPolarSuffixColumn (lo + k))) := by
    intro r' hr'
    apply fitsSlot_sum_mul (a := 2 ^ 1030) (b := 2414 * (1200 * 2 ^ 140))
    · intro k hk
      have := hc (lo + k) (by omega) (by omega)
      push_cast
      rw [sub_zero, Int.natAbs_natCast]
      exact this.le
    · intro k hk
      rw [signedSlot_refinedPolarSuffixColumn' (by omega) (by omega)]
      exact natAbs_stencilSuffix_refinedRadialSuffix_le (by omega) (by omega)
    · calc 2 * (150 - lo) * 2 ^ 1030 * (2414 * (1200 * 2 ^ 140)) ≤
            2 * 150 * 2 ^ 1030 * (2414 * (1200 * 2 ^ 140)) := by gcongr; omega
        _ < 2 ^ 1216 := by norm_num
  rw [signedSlot_packedRowCombination hrows hfit (by omega)]
  have hlin : stencilSuffix (fun n ↦ ∑ l ∈ range 150, (coef l : ℤ) * refinedRadialSuffix l n)
      (r - 3) = ∑ l ∈ range 150, (coef l : ℤ) * stencilSuffix (refinedRadialSuffix l) (r - 3) := by
    simp only [stencilSuffix, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [hlin, ← sum_shift_of_zero hlo fun l hl ↦ by rw [hz l hl]; simp]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [signedSlot_refinedPolarSuffixColumn' (by have := mem_range.mp hk; omega) hr]
  push_cast
  ring

private theorem radialCoef_eq_zero {l j : ℕ} (hl : l < 150) (hlj : l + 1 < j) :
    radialCoef l j = 0 := by
  rw [radialCoef_eq hl, conversionNumerator, ite_eq_right (by omega)]

private theorem polarSuffixCoef_eq_zero {l u : ℕ} (hl : l < 150) (hu : u ≤ 150)
    (hlu : l + 1 < u) : polarSuffixCoef l u = 0 := by
  rw [polarSuffixCoef_eq hl hu]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  by_cases h : u ≤ j
  · rw [polarCoef, radialCoef_eq_zero hl (by omega)]
    simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

set_option exponentiation.threshold 1300 in
/-- The 768-bit signed slot `r ≤ 1208` of the combined column for `j ≤ 150` is `gradientXi j` at
natural index `r - 3`, with no scale conversion. -/
theorem signedSlot_gradientXiColumn {j r : ℕ} (hj : j ≤ 150) (hr : r ≤ 1208) :
    signedSlot 768 r (gradientXiColumn j) = gradientXi j (r - 3) :=
  signedSlot_radialCombination (by omega) (fun l _ hl ↦ radialCoef_lt hl hj)
    (fun l hl ↦ radialCoef_eq_zero (by omega) (by omega)) hr

set_option exponentiation.threshold 1300 in
/-- The 1216-bit signed slot `r ≤ 1208` of the combined column for `j ≤ 150` is `stencilSuffix
(gradientEta j)` at natural index `r - 3`, with no scale conversion. -/
theorem signedSlot_gradientSigmaColumn {j r : ℕ} (hj : j ≤ 150) (hr : r ≤ 1208) :
    signedSlot 1216 r (gradientSigmaColumn j) = stencilSuffix (gradientEta j) (r - 3) :=
  signedSlot_polarCombination (by omega)
    (fun l _ hl ↦ (polarCoef_lt hl hj).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    (fun l hl ↦ by rw [polarCoef, radialCoef_eq_zero (by omega) (by omega),
      Nat.mul_zero]) hr

/-- The 1216-bit signed slot `r ≤ 1208` of the combined column for `u ≤ 150` is `stencilSuffix
(gradientZeta u)` at natural index `r - 3`, with no scale conversion. -/
theorem signedSlot_gradientSigmaZColumn {u r : ℕ} (hu : u ≤ 150) (hr : r ≤ 1208) :
    signedSlot 1216 r (gradientSigmaZColumn u) = stencilSuffix (gradientZeta u) (r - 3) :=
  signedSlot_polarCombination (coef := fun l ↦ polarSuffixCoef l u) (by omega)
    (fun l _ hl ↦ polarSuffixCoef_lt hl hu)
    (fun l hl ↦ polarSuffixCoef_eq_zero (by omega) hu (by omega)) hr

set_option exponentiation.threshold 1300 in
/-- The 168-bit signed slot `r ≤ 1208` of the combined column for `u < 150` is `gradientOmega u`
at natural index `r - 3`, with no scale conversion. -/
theorem signedSlot_gradientOmegaColumn {u r : ℕ} (hu : u < 150) (hr : r ≤ 1208) :
    signedSlot 168 r (gradientOmegaColumn u) = gradientOmega u (r - 3) := by
  unfold gradientOmegaColumn
  have hrows : ∀ k < 150 - u, refinedSwirlSuffixColumn (u + k) < 2 ^ (168 * 1209) :=
    fun k _ ↦ slot_lt _ _ _
  have hfit : ∀ r' < 1209, FitsSlot 168 (∑ k ∈ range (150 - u),
      ((swirlWeight u (u + k) : ℤ) - (0 : ℕ)) *
        signedSlot 168 r' (refinedSwirlSuffixColumn (u + k))) := by
    intro r' hr'
    apply fitsSlot_sum_mul (a := 2) (b := 1200 * 2 ^ 140)
    · intro k _
      push_cast
      rw [sub_zero, Int.natAbs_natCast]
      unfold swirlWeight
      split_ifs <;> omega
    · intro k hk
      rw [signedSlot_refinedSwirlSuffixColumn' (by omega) (by omega)]
      exact natAbs_refinedSwirlSuffix_le (by omega) _
    · calc 2 * (150 - u) * 2 * (1200 * 2 ^ 140) ≤ 2 * 150 * 2 * (1200 * 2 ^ 140) := by
            gcongr; omega
        _ < 2 ^ 168 := by norm_num
  rw [signedSlot_packedRowCombination hrows hfit (by omega), gradientOmega]
  rw [← sum_shift_of_zero (f := fun l ↦ (swirlWeight u l : ℤ) * refinedSwirlSuffix l (r - 3))
    hu.le fun l hl ↦ by simp [swirlWeight, show ¬u ≤ l by omega, show ¬u < l by omega]]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [signedSlot_refinedSwirlSuffixColumn' (by have := mem_range.mp hk; omega) hr]
  push_cast
  ring

/-! ### Pair forms of the cell formulas -/

/-- `suffixDiffForm` at `i` from the pairs of `σ (i - 2), …, σ (i + 2)`. -/
def pairDiffForm (i : ℕ) (s₀ s₁ s₂ s₃ s₄ : ℕ × ℕ) : ℕ × ℕ :=
  pairSub (pairAdd (pairAdd (pairSmul 2 s₂) (pairSmul (Nat.mul 2 i) s₁)) (pairSmul i s₀))
    (pairAdd (pairAdd (pairSmul (Nat.add i 1) s₄) (pairSmul (Nat.mul 2 i) s₃)) s₀)

/-- `suffixQuotForm` at `i` from the pairs of `σ (i - 1), σ i, σ (i + 1)`. -/
def pairQuotForm (i : ℕ) (s₀ s₁ s₂ : ℕ × ℕ) : ℕ × ℕ :=
  cond (Nat.beq i 0) (pairAdd s₁ s₂) (pairAdd (pairAdd s₀ (pairSmul 2 s₁)) s₂)

/-- The natural pair representation of the five-point difference form decodes to its integer
stencil. In particular the bottom coefficient is `(i : ℤ) - 1`, even at `i = 0`. -/
theorem pairValue_pairDiffForm (i : ℕ) (s₀ s₁ s₂ s₃ s₄ : ℕ × ℕ) :
    pairValue (pairDiffForm i s₀ s₁ s₂ s₃ s₄) =
      -((i : ℤ) + 1) * pairValue s₄ - 2 * i * pairValue s₃ + 2 * pairValue s₂ +
        2 * i * pairValue s₁ + ((i : ℤ) - 1) * pairValue s₀ := by
  simp only [pairDiffForm, pairValue_pairSub, pairValue_pairAdd, pairValue_pairSmul, Nat.mul_eq,
    Nat.add_eq]
  push_cast
  ring

/-- The quotient pair decodes to weights `(1, 2, 1)` away from index zero; at zero it uses only
the central and upper values, each with weight one. -/
theorem pairValue_pairQuotForm (i : ℕ) (s₀ s₁ s₂ : ℕ × ℕ) :
    pairValue (pairQuotForm i s₀ s₁ s₂) = if i = 0 then pairValue s₁ + pairValue s₂
      else pairValue s₀ + 2 * pairValue s₁ + pairValue s₂ := by
  unfold pairQuotForm
  by_cases h : i = 0
  · subst h
    simp
  · rw [show Nat.beq i 0 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.eq_of_beq_eq_true e),
      Bool.cond_false, ite_eq_right h]
    simp only [pairValue_pairAdd, pairValue_pairSmul]
    push_cast
    ring

/-! ### Cells -/

/-- Slot `k + d` of a window of width `w` as a pair. -/
def windowRead (w x k d : ℕ) : ℕ × ℕ := slotPair w (Nat.add k d) x

/-- `suffixDiffForm` at `i` of a window of width `w`. -/
def windowDiff (w x i k : ℕ) : ℕ × ℕ :=
  pairDiffForm i (windowRead w x k 1) (windowRead w x k 2) (windowRead w x k 3)
    (windowRead w x k 4) (windowRead w x k 5)

/-- `suffixQuotForm` at `i` of a window of width `w`. -/
def windowQuot (w x i k : ℕ) : ℕ × ℕ :=
  pairQuotForm i (windowRead w x k 2) (windowRead w x k 3) (windowRead w x k 4)

/-- The absolute value of the radial cell of the entry number `e` (`(0,0), (1,0), (0,1), (1,1),
(2,2)`) from the windows of `ξ`, `Σ` and `Σᶻ`. -/
def radialCellAbs (Λ j wx ws wz i k e : ℕ) : ℕ :=
  cond (Nat.beq e 0) (pairAbs (windowDiff 768 wx i k)) <|
    cond (Nat.beq e 1) (pairAbs (pairSmul (Nat.mul 2 j) (windowDiff 1216 ws i k))) <|
      cond (Nat.beq e 2) (pairAbs (pairSmul (Nat.mul 2 j)
        (pairSub (pairSmul Λ (windowQuot 768 wx i k)) (windowQuot 1216 ws i k)))) <|
        cond (Nat.beq e 3) (pairAbs (pairSub (pairSmul Λ (windowQuot 768 wx i k))
          (pairSmul (Nat.mul 4 (Nat.mul j j)) (windowQuot 1216 ws i k))))
          (pairAbs (pairSub (pairSmul Λ (windowQuot 768 wx i k)) (windowQuot 1216 wz i k)))

/-- The absolute value of the swirl cell of the entry number `e` (`(2,0), (0,2), (1,2)`). -/
def swirlCellAbs (wc wo i k e : ℕ) : ℕ :=
  cond (Nat.beq e 0) (pairAbs (windowDiff 168 wc i k)) <|
    cond (Nat.beq e 1) (pairAbs (windowQuot 168 wc i k)) (pairAbs (windowQuot 168 wo i k))

/-- The integer cell of the radial entry number `e`. -/
def radialCellValue (e j i : ℕ) : ℤ :=
  if e = 0 then gradientCell00 j i else if e = 1 then gradientCell10 j i
  else if e = 2 then gradientCell01 j i else if e = 3 then gradientCell11 j i
  else gradientCell22 j i

/-- The integer cell of the swirl entry number `e`. -/
def swirlCellValue (e l i : ℕ) : ℤ :=
  if e = 0 then gradientCell20 l i else if e = 1 then gradientCell02 l i else gradientCell12 l i

/-- The slots `64 c, …, 64 c + 69` of a column of width `w`. -/
def columnWindow (w x c : ℕ) : ℕ := slotWindow w (Nat.mul 64 c) 70 x

/-- `∑_{i < 1203} |cell e i| i ^ a` of the radial and polar columns `x, y, z`. -/
def radialColumnSum (Λ j x y z e a : ℕ) : ℕ :=
  natSum 19 fun c ↦
    let wx := columnWindow 768 x c
    let ws := columnWindow 1216 y c
    let wz := columnWindow 1216 z c
    natSum 64 fun k ↦
      cond (Nat.blt (Nat.add (Nat.mul 64 c) k) 1203)
        (Nat.mul (radialCellAbs Λ j wx ws wz (Nat.add (Nat.mul 64 c) k) k e)
          (Nat.pow (Nat.add (Nat.mul 64 c) k) a)) 0

/-- `∑_{i < 1203} |cell e i| i ^ a` of the swirl columns `x, y`. -/
def swirlColumnSum (x y e a : ℕ) : ℕ :=
  natSum 19 fun c ↦
    let wc := columnWindow 168 x c
    let wo := columnWindow 168 y c
    natSum 64 fun k ↦
      cond (Nat.blt (Nat.add (Nat.mul 64 c) k) 1203)
        (Nat.mul (swirlCellAbs wc wo (Nat.add (Nat.mul 64 c) k) k e)
          (Nat.pow (Nat.add (Nat.mul 64 c) k) a)) 0

/-! ### Soundness of the cells -/

section CellValues

variable {σ : ℕ → ℤ} {w x i k : ℕ}

/-- A window agreeing with `σ (i + d - 3)` for `d ≤ 6` computes exactly the integer
`suffixDiffForm σ i`. All index subtraction is truncated in `ℕ`. -/
theorem pairValue_windowDiff (h : ∀ d ≤ 6, pairValue (windowRead w x k d) = σ (i + d - 3)) :
    pairValue (windowDiff w x i k) = suffixDiffForm σ i := by
  rw [windowDiff, pairValue_pairDiffForm, h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), suffixDiffForm, show i + 1 - 3 = i - 2 by omega,
    show i + 2 - 3 = i - 1 by omega, show i + 3 - 3 = i by omega, show i + 4 - 3 = i + 1 by omega,
    show i + 5 - 3 = i + 2 by omega]

/-- A window agreeing with `σ (i + d - 3)` for `d ≤ 6` computes exactly the integer
`suffixQuotForm σ i`, including its separate zero-index rule. -/
theorem pairValue_windowQuot (h : ∀ d ≤ 6, pairValue (windowRead w x k d) = σ (i + d - 3)) :
    pairValue (windowQuot w x i k) = suffixQuotForm σ i := by
  rw [windowQuot, pairValue_pairQuotForm, h 2 (by omega), h 3 (by omega), h 4 (by omega),
    suffixQuotForm, show i + 3 - 3 = i by omega, show i + 4 - 3 = i + 1 by omega]
  by_cases h0 : i = 0
  · subst h0
    simp
  · rw [ite_eq_right h0, ite_eq_right h0, show i + 2 - 3 = i - 1 by omega]

end CellValues

private theorem suffixQuotForm_sub (Λ c : ℤ) (σ τ : ℕ → ℤ) (i : ℕ) :
    suffixQuotForm (fun n ↦ Λ * σ n - c * τ n) i =
      Λ * suffixQuotForm σ i - c * suffixQuotForm τ i := by
  unfold suffixQuotForm
  split_ifs <;> ring

/-! ### Column sums -/

private theorem sum_range_mul_add (m n : ℕ) (f : ℕ → ℕ) :
    ∑ c ∈ range m, ∑ k ∈ range n, f (n * c + k) = ∑ i ∈ range (n * m), f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

private theorem sum_masked (f : ℕ → ℕ) :
    ∑ i ∈ range (64 * 19), (if i < 1203 then f i else 0) = ∑ i ∈ range 1203, f i := by
  rw [show 64 * 19 = 1203 + 13 from rfl, Finset.sum_range_add,
    sum_eq_zero (s := range 13) fun x _ ↦ ite_eq_right (by omega), add_zero]
  exact sum_congr rfl fun i hi ↦ ite_eq_left (mem_range.mp hi)

private theorem natSum_windows_eq {g : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (h : ∀ c < 19, ∀ k < 64, 64 * c + k < 1203 → g c k = f (64 * c + k)) :
    natSum 19 (fun c ↦ natSum 64 fun k ↦
      cond (Nat.blt (Nat.add (Nat.mul 64 c) k) 1203) (g c k) 0) = ∑ i ∈ range 1203, f i := by
  rw [natSum_eq_sum]
  simp only [natSum_eq_sum]
  rw [← sum_masked f, ← sum_range_mul_add 19 64]
  refine sum_congr rfl fun c hc ↦ sum_congr rfl fun k hk ↦ ?_
  have hc' := mem_range.mp hc
  have hk' := mem_range.mp hk
  simp only [Nat.add_eq, Nat.mul_eq]
  by_cases hi : 64 * c + k < 1203
  · rw [show Nat.blt (64 * c + k) 1203 = true from Nat.blt_eq.mpr hi, Bool.cond_true,
      ite_eq_left hi, h c hc' k hk' hi]
  · rw [show Nat.blt (64 * c + k) 1203 = false from
      Bool.eq_false_iff.mpr fun e ↦ hi (Nat.blt_eq.mp e), Bool.cond_false, ite_eq_right hi]

/-- Reading position `k + d < 70` of block `c` decodes the original signed slot `64*c + k + d`;
the 70-slot window overlaps adjacent 64-cell blocks. -/
theorem pairValue_windowRead_columnWindow {w x c k d : ℕ} (hd : k + d < 70) :
    pairValue (windowRead w (columnWindow w x c) k d) = signedSlot w (64 * c + k + d) x := by
  rw [windowRead, pairValue_slotPair, columnWindow, Nat.add_eq, signedSlot_slotWindow hd,
    Nat.mul_eq]
  congr 1
  omega

private theorem cond_beq_eq (e n : ℕ) {α : Type} (x y : α) :
    cond (Nat.beq e n) x y = if e = n then x else y := by
  by_cases h : e = n
  · subst h; rw [show Nat.beq e e = true from Nat.beq_eq.mpr rfl, Bool.cond_true, ite_eq_left rfl]
  · rw [show Nat.beq e n = false from Bool.eq_false_iff.mpr fun h' ↦ h (Nat.eq_of_beq_eq_true h'),
      Bool.cond_false, ite_eq_right h]

/-- For `j ≤ 150`, the packed computation with `polarScale` equals the integer cell absolute-value
sum over `i < 1203`, weighted by `i^a`. Entry indices 0 through 3 select `(0,0), (1,0), (0,1),
(1,1)`; every other index selects `(2,2)`. -/
theorem radialColumnSum_eq {j : ℕ} (hj : j ≤ 150) (e a : ℕ) :
    radialColumnSum polarScale j (gradientXiColumn j) (gradientSigmaColumn j)
        (gradientSigmaZColumn j) e a =
      ∑ i ∈ range 1203, (radialCellValue e j i).natAbs * i ^ a := by
  unfold radialColumnSum
  apply natSum_windows_eq
  intro c hc k hk hi
  set i := 64 * c + k
  have hx : ∀ d ≤ 6, pairValue (windowRead 768 (columnWindow 768 (gradientXiColumn j) c) k d) =
      gradientXi j (i + d - 3) := fun d hd ↦ by
    rw [pairValue_windowRead_columnWindow (by omega), signedSlot_gradientXiColumn hj (by omega)]
  have hs : ∀ d ≤ 6,
      pairValue (windowRead 1216 (columnWindow 1216 (gradientSigmaColumn j) c) k d) =
        stencilSuffix (gradientEta j) (i + d - 3) := fun d hd ↦ by
    rw [pairValue_windowRead_columnWindow (by omega),
      signedSlot_gradientSigmaColumn hj (by omega)]
  have hz : ∀ d ≤ 6,
      pairValue (windowRead 1216 (columnWindow 1216 (gradientSigmaZColumn j) c) k d) =
        stencilSuffix (gradientZeta j) (i + d - 3) := fun d hd ↦ by
    rw [pairValue_windowRead_columnWindow (by omega),
      signedSlot_gradientSigmaZColumn hj (by omega)]
  simp only [Nat.mul_eq, Nat.add_eq]
  rw [Nat.pow_eq]
  congr 1
  unfold radialCellAbs radialCellValue
  simp only [cond_beq_eq, pairAbs_eq_natAbs]
  split_ifs
  · rw [pairValue_windowDiff hx, gradientCell00]
  · rw [pairValue_pairSmul, pairValue_windowDiff hs, gradientCell10, Nat.mul_eq]
    push_cast
    ring_nf
  · rw [pairValue_pairSmul, pairValue_pairSub, pairValue_pairSmul, pairValue_windowQuot hx,
      pairValue_windowQuot hs, gradientCell01,
      show (fun n ↦ (polarScale : ℤ) * gradientXi j n - stencilSuffix (gradientEta j) n) =
        fun n ↦ (polarScale : ℤ) * gradientXi j n - 1 * stencilSuffix (gradientEta j) n from
        funext fun n ↦ by ring, suffixQuotForm_sub, Nat.mul_eq]
    push_cast
    ring_nf
  · rw [pairValue_pairSub, pairValue_pairSmul, pairValue_pairSmul, pairValue_windowQuot hx,
      pairValue_windowQuot hs, gradientCell11, suffixQuotForm_sub]
    simp only [Nat.mul_eq]
    push_cast
    ring_nf
  · rw [pairValue_pairSub, pairValue_pairSmul, pairValue_windowQuot hx, pairValue_windowQuot hz,
      gradientCell22,
      show (fun n ↦ (polarScale : ℤ) * gradientXi j n - stencilSuffix (gradientZeta j) n) =
        fun n ↦ (polarScale : ℤ) * gradientXi j n - 1 * stencilSuffix (gradientZeta j) n from
        funext fun n ↦ by ring, suffixQuotForm_sub]
    ring_nf

/-- For `l < 150`, the packed swirl computation equals the integer cell absolute-value sum over `i
< 1203`, weighted by `i^a`. Entry indices 0 and 1 select `(2,0)` and `(0,2)`; every other
index selects `(1,2)`. -/
theorem swirlColumnSum_eq {l : ℕ} (hl : l < 150) (e a : ℕ) :
    swirlColumnSum (refinedSwirlSuffixColumn l) (gradientOmegaColumn l) e a =
      ∑ i ∈ range 1203, (swirlCellValue e l i).natAbs * i ^ a := by
  unfold swirlColumnSum
  apply natSum_windows_eq
  intro c hc k hk hi
  set i := 64 * c + k
  have hx : ∀ d ≤ 6,
      pairValue (windowRead 168 (columnWindow 168 (refinedSwirlSuffixColumn l) c) k d) =
        gradientChi l (i + d - 3) := fun d hd ↦ by
    rw [pairValue_windowRead_columnWindow (by omega),
      signedSlot_refinedSwirlSuffixColumn' hl (by omega), gradientChi]
  have hy : ∀ d ≤ 6, pairValue (windowRead 168 (columnWindow 168 (gradientOmegaColumn l) c) k d) =
      gradientOmega l (i + d - 3) := fun d hd ↦ by
    rw [pairValue_windowRead_columnWindow (by omega), signedSlot_gradientOmegaColumn hl (by omega)]
  simp only [Nat.mul_eq, Nat.add_eq]
  rw [Nat.pow_eq]
  congr 1
  unfold swirlCellAbs swirlCellValue
  simp only [cond_beq_eq, pairAbs_eq_natAbs]
  split_ifs
  · rw [pairValue_windowDiff hx, gradientCell20]
  · rw [pairValue_windowQuot hx, gradientCell02]
  · rw [pairValue_windowQuot hy, gradientCell12]

end NavierStokes.SpectralProfile
