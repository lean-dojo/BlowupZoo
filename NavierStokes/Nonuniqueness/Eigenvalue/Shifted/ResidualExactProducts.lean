/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactProducts
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualNodeTheta

/-!
# The exact residual rows of the kernel of a family are the analytic residual rows less the table

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualExactProducts`: the padded field row `p` of the
field `a` holds the analytic series `fieldSeriesRow R a β p` (`resXEx_eq`), the products of the
velocity residual are the convolutions of the field rows with the widened profile series
(`prodRow_eq_conv`), and the exact residual row of the kernel is, at every `q`, the slot
`2q + kParity k` of the velocity residual row of the field `𝒟.fieldN a` less the subtracted table
(`resEx_eq_exactResRow`). The compact convolutions and the profile combinations are those of the
route.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open PDE.Analysis Finset FiniteRank NavierStokes.SpectralProfile ResidualRows

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-! ### Parities of the field series -/

/-- The row of the component `k` of the table has the parity of its angular rows. -/
theorem hasLaurentParity_pRowBase (a : ℕ) (k : Fin 3) (β : ℝ) :
    HasLaurentParity (if (k : ℕ) = 2 then 0 else 1) (pRowBase ℛ a k β) := by
  fin_cases k
  · exact HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_pressureLaurent l) _
  · exact HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _
  · exact HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlLaurent l) _

/-- The analytic field series have the parity `fieldSeriesPar p`. -/
theorem hasLaurentParity_fieldSeriesRow (a : ℕ) (β : ℝ) {p : ℕ} (hp : p < 16) :
    HasLaurentParity (fieldSeriesPar p) (fieldSeriesRow ℛ a β p) := by
  have h0 := hasLaurentParity_pRowBase ℛ a 0 β
  have h1 := hasLaurentParity_pRowBase ℛ a 1 β
  have h2 := hasLaurentParity_pRowBase ℛ a 2 β
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, ↓reduceIte] at h0 h1 h2
  interval_cases p
  · exact hasLaurentParity_sub_of (fieldF_zero_shape (𝒟.fieldN a) β).2 h0
  · exact fieldU_zero_par (𝒟.fieldN a) β
  · exact fieldW_zero_par (𝒟.fieldN a) β
  · exact hasLaurentParity_sub_of (fieldF_one_shape (𝒟.fieldN a) β).2 h1
  · exact fieldU_one_par (𝒟.fieldN a) β
  · exact fieldW_one_par (𝒟.fieldN a) β
  · exact fieldDθ_zero_par (𝒟.fieldN a) β
  · exact fieldDθ_one_par (𝒟.fieldN a) β
  · exact hasLaurentParity_sub_of
      (HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlLaurent l) _) h2
  · exact (HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlLapLaurent l) _).smul _
  · exact fieldU_two_par (𝒟.fieldN a) β
  · exact fieldW_two_par (𝒟.fieldN a) β
  · exact fieldDθ_two_par (𝒟.fieldN a) β
  · exact fieldQ_par (𝒟.fieldN a) β
  · exact (reducedRow0_shape (𝒟.fieldN a) β).2
  · exact (reducedRow1_shape (𝒟.fieldN a) β).2

/-! ### The exact rows of the products -/

/-- The table `P` of the field `a` at `β` on the residual window `601`. -/
def tableRow (a : ℕ) (k : Fin 3) (β : ℝ) : ℕ → ℝ := widenRow 150 150 (pRowBase ℛ a k β)

/-- **The exact residual row** `ER a k β` of the component `k` of the field `a` at `β`: the
velocity residual row at the profile `refinedCandidate` less the subtracted table. -/
def exactResRow (a : ℕ) (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  fun i ↦ resRow (𝒟.fieldN a) refinedCandidate k β i - tableRow ℛ a k β i

/-- The exact padded field rows `X` of the products of the component `k` (the kernel rows
`xpVal` are within their errors of `2^56` times them). -/
def resXEx (a : ℕ) (β : ℝ) (k p i : ℕ) : ℝ :=
  xpEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) p (Nat.beq k 2) i

/-- The exact field series `F` (the kernel series are within their errors of `2^100` times
them). -/
def resFEx (a : ℕ) (β : ℝ) (p i : ℕ) : ℝ :=
  seriesEx (fun v l ↦ resStage ℛ a v l β) (fun n ↦ resNodeConst n β) p i

/-- The exact padded field rows in compact slots. -/
theorem resXEx_eq (a : ℕ) (β : ℝ) (k : ℕ) {p : ℕ} (hp : p < 16) {i : ℕ} (hi : i < 301) :
    resXEx ℛ a β k p i = if 1 ≤ 2 * i + xOff k p ∧ 2 * i + xOff k p ≤ 601 then
      fieldSeriesRow ℛ a β p (2 * i + xOff k p - 1) else 0 := by
  unfold resXEx xpEx
  rcases fLen_fieldSeriesPar p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : xOff k p = 1 := by unfold xOff; rw [ite_eq_left h1]
    rw [hx, ite_eq_left h1, ite_eq_left (by omega), seriesEx_eq_fieldSeriesRow ℛ a β i hp, h2,
      show 2 * i + 1 - 1 = 2 * i + 0 by omega]
  · rw [ite_eq_right (by omega)]
    cases hk : Nat.beq k 2
    · have hx : xOff k p = 0 := by unfold xOff; rw [ite_eq_right (by omega), hk]; rfl
      rw [hx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : i = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega)]
      · rw [ite_eq_right h0, ite_eq_left (by omega), seriesEx_eq_fieldSeriesRow ℛ a β _ hp, h2,
          show 2 * (i - 1) + 1 = 2 * i + 0 - 1 by omega]
    · have hx : xOff k p = 2 := by unfold xOff; rw [ite_eq_right (by omega), hk]; rfl
      rw [hx]
      simp only [↓reduceIte]
      by_cases h0 : i < 300
      · rw [ite_eq_left h0, ite_eq_left (by omega), seriesEx_eq_fieldSeriesRow ℛ a β _ hp, h2,
          show 2 * i + 1 = 2 * i + 2 - 1 by omega]
      · rw [ite_eq_right h0, ite_eq_right (by omega)]

/-- **A product of the kernel** in exact rows: the convolution of the padded field row `p` and
the combination `g` is the Laurent product of the analytic rows at the residual slot
`2q + kParity k`. -/
theorem rconv_resXEx_resGEx (a : ℕ) (β : ℝ) (k : ℕ) {p g : ℕ} (hp : p < 16) (hg : g < 14)
    (hpar : kParity k + 1 = xOff k p + comboPar g) (q : ℕ) :
    rconv 301 302 (resXEx ℛ a β k p) (resGEx β g) q =
      laurentConv 300 301 (fieldSeriesRow ℛ a β p) (comboRowEx β g) (2 * q + kParity k) :=
  rconv_eq_laurentConv (hasLaurentParity_fieldSeriesRow ℛ a β hp) (xOff_le k p) (comboPar_lt g)
    (xOff_par k p) (by omega) (fun _ hi ↦ resXEx_eq ℛ a β k hp hi) (fun j _ ↦ resGEx_eq β hg j)

/-- **A field-only part of the kernel** in exact rows: the widened analytic field series at the
residual slot `2q + kParity k`. -/
theorem onlyAt_resFEx (a : ℕ) (β : ℝ) {k p : ℕ} (hp : p < 16)
    (hoff : kParity k + 2 * onlyOff k = 301 + fieldSeriesPar p) (q : ℕ) :
    onlyAt (resFEx ℛ a β) k q p = widenRow 150 150 (fieldSeriesRow ℛ a β p) (2 * q + kParity k) :=
        by
  unfold onlyAt resFEx widenRow laurentShift
  have hk : kParity k < 2 := by unfold kParity; split_ifs <;> omega
  rcases fLen_fieldSeriesPar p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    by_cases h : onlyOff k ≤ q ∧ q - onlyOff k < 301
    · rw [ite_eq_left h, ite_eq_left (by omega), seriesEx_eq_fieldSeriesRow ℛ a β _ hp, h2,
        show 2 * (q - onlyOff k) + 0 = 2 * q + kParity k - (2 * 150 + 1) by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [h1]
    by_cases h : onlyOff k ≤ q ∧ q - onlyOff k < 300
    · rw [ite_eq_left h, ite_eq_left (by omega), seriesEx_eq_fieldSeriesRow ℛ a β _ hp, h2,
        show 2 * (q - onlyOff k) + 1 = 2 * q + kParity k - (2 * 150 + 1) by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ### The analytic residual rows as the products of the kernel -/

/-- The radial residual row less the subtracted table as the products and the field-only part of the
kernel. -/
theorem exactResRow_zero_eq (a : ℕ) (β : ℝ) (n : ℕ) :
    exactResRow ℛ a 0 β n = widenRow 150 150 (fieldSeriesRow ℛ a β 0) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 2) (comboRowEx β 0) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 6) (comboRowEx β 1) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 4) (comboRowEx β 2) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 10) (comboRowEx β 3) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 1) (comboRowEx β 4) n := by
  simp only
      [exactResRow, Determinant.resRow, residualRow0, tableRow, fieldSeriesRow, comboRowEx_zero,
    comboRowEx_one, comboRowEx_two, comboRowEx_three, comboRowEx_four, profSeriesRow,
    prodRow_eq_conv, widenRow_sub, laurentShift_add, laurentShift_smul, laurentConv_add_right,
    laurentConv_smul_right, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Nat.reduceMul, Nat.reduceAdd, TableFamily.fieldN_scale]
  ring

/-- The polar residual row less the subtracted table as the products and the field-only part of the
kernel. -/
theorem exactResRow_one_eq (a : ℕ) (β : ℝ) (n : ℕ) :
    exactResRow ℛ a 1 β n = widenRow 150 150 (fieldSeriesRow ℛ a β 3) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 5) (comboRowEx β 0) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 7) (comboRowEx β 5) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 1) (comboRowEx β 6) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 4) (comboRowEx β 7) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 13) (comboRowEx β 8) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 10) (comboRowEx β 9) n := by
  simp only
      [exactResRow, Determinant.resRow, residualRow1, tableRow, fieldSeriesRow, comboRowEx_zero,
    comboRowEx_five, comboRowEx_six, comboRowEx_seven, comboRowEx_eight, comboRowEx_nine,
    profSeriesRow, prodRow_eq_conv, prodCosRow, profCos, profCosQ, widenRow_sub,
    laurentShift_add, laurentShift_smul, laurentConv_add_right, laurentConv_smul_right,
    laurentConv_smul_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Nat.reduceMul, Nat.reduceAdd, TableFamily.fieldN_scale]
  ring

/-- The azimuthal residual row less the subtracted table as the products and the field-only parts of
the kernel. -/
theorem exactResRow_two_eq (a : ℕ) (β : ℝ) (n : ℕ) :
    exactResRow ℛ a 2 β n = widenRow 150 150 (fieldSeriesRow ℛ a β 8) n +
      widenRow 150 150 (fieldSeriesRow ℛ a β 9) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 11) (comboRowEx β 0) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 12) (comboRowEx β 5) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 1) (comboRowEx β 10) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 4) (comboRowEx β 11) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 10) (comboRowEx β 12) n +
      laurentConv 300 301 (fieldSeriesRow ℛ a β 13) (comboRowEx β 13) n := by
  simp only
      [exactResRow, Determinant.resRow, residualRow2, fieldF_two_eq_add, tableRow, fieldSeriesRow,
    comboRowEx_zero, comboRowEx_five, comboRowEx_ten, comboRowEx_eleven, comboRowEx_twelve,
    comboRowEx_thirteen, profSeriesRow, prodRow_eq_conv, prodCosRow, profCos, profCosQ,
    widenRow_sub, widenRow_add, laurentShift_add, laurentShift_smul, laurentConv_add_right,
    laurentConv_smul_right, laurentConv_smul_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Nat.reduceMul, Nat.reduceAdd, TableFamily.fieldN_scale]
  ring

section Exact

variable (a : ℕ) (β : ℝ) (q : ℕ)

/-- The exact radial residual row of the kernel is the radial residual row less the table at the
even slots. -/
theorem resEx_exact_zero :
    resEx (resXEx ℛ a β 0) (resGEx β) (resFEx ℛ a β) 0 q = exactResRow ℛ a 0 β (2 * q) := by
  -- The program is expanded for arbitrary tables first: expanded in place, the kernel compares the
  -- list sums of the certified products with their terms, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have hk : ∀ (X G F : ℕ → ℕ → ℝ), resEx X G F 0 q =
      rconv 301 302 (X 2) (G 0) q + rconv 301 302 (X 6) (G 1) q + rconv 301 302 (X 4) (G 2) q +
        rconv 301 302 (X 10) (G 3) q + rconv 301 302 (X 1) (G 4) q + onlyAt F 0 q 0 := by
    intro X G F
    simp only [resEx, show prodTerms 0 = [(2, 0), (6, 1), (4, 2), (10, 3), (1, 4)] from rfl,
      show onlyTerms 0 = [0] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring
  rw [hk]
  rw [rconv_resXEx_resGEx ℛ a β 0 (p := 2) (g := 0) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 0 (p := 6) (g := 1) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 0 (p := 4) (g := 2) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 0 (p := 10) (g := 3) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 0 (p := 1) (g := 4) (by norm_num) (by norm_num) (by decide),
    onlyAt_resFEx ℛ a β (k := 0) (p := 0) (by norm_num) (by decide), exactResRow_zero_eq,
    show kParity 0 = 0 from rfl, add_zero]
  ring

/-- The exact polar residual row of the kernel is the polar residual row less the table at the even
slots. -/
theorem resEx_exact_one :
    resEx (resXEx ℛ a β 1) (resGEx β) (resFEx ℛ a β) 1 q = exactResRow ℛ a 1 β (2 * q) := by
  -- The program is expanded for arbitrary tables first: expanded in place, the kernel compares the
  -- list sums of the certified products with their terms, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have hk : ∀ (X G F : ℕ → ℕ → ℝ), resEx X G F 1 q =
      rconv 301 302 (X 5) (G 0) q + rconv 301 302 (X 7) (G 5) q + rconv 301 302 (X 1) (G 6) q +
        rconv 301 302 (X 4) (G 7) q + rconv 301 302 (X 13) (G 8) q +
        rconv 301 302 (X 10) (G 9) q + onlyAt F 1 q 3 := by
    intro X G F
    simp only [resEx,
      show prodTerms 1 = [(5, 0), (7, 5), (1, 6), (4, 7), (13, 8), (10, 9)] from rfl,
      show onlyTerms 1 = [3] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring
  rw [hk]
  rw [rconv_resXEx_resGEx ℛ a β 1 (p := 5) (g := 0) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 1 (p := 7) (g := 5) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 1 (p := 1) (g := 6) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 1 (p := 4) (g := 7) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 1 (p := 13) (g := 8) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 1 (p := 10) (g := 9) (by norm_num) (by norm_num) (by decide),
    onlyAt_resFEx ℛ a β (k := 1) (p := 3) (by norm_num) (by decide), exactResRow_one_eq,
    show kParity 1 = 0 from rfl, add_zero]
  ring

/-- The exact azimuthal residual row of the kernel is the azimuthal residual row less the table at
the odd slots. -/
theorem resEx_exact_two :
    resEx (resXEx ℛ a β 2) (resGEx β) (resFEx ℛ a β) 2 q = exactResRow ℛ a 2 β (2 * q + 1) := by
  -- The program is expanded for arbitrary tables first: expanded in place, the kernel compares the
  -- list sums of the certified products with their terms, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have hk : ∀ (X G F : ℕ → ℕ → ℝ), resEx X G F 2 q =
      rconv 301 302 (X 11) (G 0) q + rconv 301 302 (X 12) (G 5) q +
        rconv 301 302 (X 1) (G 10) q + rconv 301 302 (X 4) (G 11) q +
        rconv 301 302 (X 10) (G 12) q + rconv 301 302 (X 13) (G 13) q +
        (onlyAt F 2 q 8 + onlyAt F 2 q 9) := by
    intro X G F
    simp only [resEx,
      show prodTerms 2 = [(11, 0), (12, 5), (1, 10), (4, 11), (10, 12), (13, 13)] from rfl,
      show onlyTerms 2 = [8, 9] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring
  rw [hk]
  rw [rconv_resXEx_resGEx ℛ a β 2 (p := 11) (g := 0) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 2 (p := 12) (g := 5) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 2 (p := 1) (g := 10) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 2 (p := 4) (g := 11) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 2 (p := 10) (g := 12) (by norm_num) (by norm_num) (by decide),
    rconv_resXEx_resGEx ℛ a β 2 (p := 13) (g := 13) (by norm_num) (by norm_num) (by decide),
    onlyAt_resFEx ℛ a β (k := 2) (p := 8) (by norm_num) (by decide),
    onlyAt_resFEx ℛ a β (k := 2) (p := 9) (by norm_num) (by decide), exactResRow_two_eq,
    show kParity 2 = 1 from rfl]
  ring

/-- **The exact program of the residual kernel is the analytic residual row less the subtracted
table.** For the field `a` at `β`, the exact residual row `resEx X G F k q` of the kernel, with the
exact padded field rows `X = resXEx a β k`, the exact combinations `G = resGEx β` and the exact
field series `F = resFEx a β`, is the Laurent slot `2q + kParity k` of the velocity residual row of
`𝒟.fieldN a` at `refinedCandidate` less the subtracted table, at every `q`. -/
theorem resEx_eq_exactResRow (k : Fin 3) :
    resEx (resXEx ℛ a β k) (resGEx β) (resFEx ℛ a β) k q = exactResRow ℛ a k β
        (2 * q + kParity k) := by
  fin_cases k
  · exact resEx_exact_zero ℛ a β q
  · exact resEx_exact_one ℛ a β q
  · exact resEx_exact_two ℛ a β q

end Exact

end NavierStokes.Nonuniqueness.Shifted
