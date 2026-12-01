/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.ExactSeries
public import NavierStokes.Nonuniqueness.EvenResidual.NodeRowErrors
public import NavierStokes.Nonuniqueness.EvenResidual.Shapes
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactProducts

/-!
# The exact even residual rows of the kernel are the analytic residual rows less the table

The even kernel forms the residual row of the component `k` from the products of its padded field
rows with the profile combinations of the odd program and from the field-only series in their
place (`evResEx`). In compact slots a product is the Laurent product of the rows it represents:
the padded field row `p` holds the analytic series `evSeriesRow a β p` at the Laurent slots
`2i + evXOff k p - 1` (`evResXEx_eq`), and the combinations are those of the odd program
(`resGEx_eq`); the field-only series land at the slot `2q + evKParity k` of the widened row
(`evOnlyAt_evResFEx`). The velocity rows `evResidualRow0`, `evResidualRow1`, `evResidualRow2` less
the negated intermediate table are these products and field-only parts (`evExactRow_zero_eq` and
its companions), so the exact even residual row of the kernel is, at every `q`, the slot
`2q + evKParity k` of the velocity row less the table (`evResEx_eq_evExactRow`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis Finset NavierStokes.Nonuniqueness.Determinant NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms onlyTerms gLen)

/-- The rows of the table subtracted from the field `a`: the negated intermediate table. -/
def evPRows (a : ℕ) : Fin 3 → ℝ → ℕ → ℝ := fun k β ↦ tabRow (interCoeffsN a) k β

/-- **The exact even residual row** of the component `k` of the field `a` at `β`: the velocity
row of the paper field at the frozen candidate less the table, on the window `601`. -/
def evExactRow (a : ℕ) (k : Fin 3) (β : ℝ) : ℕ → ℝ :=
  evVelRow (paperEvenFieldN a) refinedCandidate (evPRows a) k β

/-- The exact padded field rows of the products of the component `k`. -/
def evResXEx (a : ℕ) (β : ℝ) (k p i : ℕ) : ℝ := evXpEx (evHs a β) (evκs β) p (!Nat.beq k 2) i

/-- The exact field series. -/
def evResFEx (a : ℕ) (β : ℝ) (p i : ℕ) : ℝ := evSeriesEx (evHs a β) (evκs β) p i

/-- The Laurent offset of the padded field row `p` in the products of the component `k`. -/
def evXOff (k p : ℕ) : ℕ := if evFLen p = 301 then 1 else if Nat.beq k 2 then 0 else 2

/-- Every field series has either 301 compact slots of even Laurent parity or 300 slots of odd
parity; the latter are exactly series 8 through 12. -/
theorem evFLen_evSeriesPar (p : ℕ) :
    (evFLen p = 301 ∧ evSeriesPar p = 0) ∨ (evFLen p = 300 ∧ evSeriesPar p = 1) := by
  unfold evFLen evSeriesPar
  by_cases h : 8 ≤ p ∧ p ≤ 12
  · right
    have : (Nat.ble 8 p && Nat.ble p 12) = true := by simp [Nat.ble_eq, h.1, h.2]
    rw [this, ite_eq_left h]
    exact ⟨rfl, rfl⟩
  · left
    have : (Nat.ble 8 p && Nat.ble p 12) = false := by
      rw [Bool.eq_false_iff]
      intro e
      simp only [Bool.and_eq_true, Nat.ble_eq] at e
      exact h e
    rw [this, ite_eq_right h]
    exact ⟨rfl, rfl⟩

/-- Padding a compact field row for multiplication shifts its Laurent origin by at most two slots.
-/
theorem evXOff_le (k p : ℕ) : evXOff k p ≤ 2 := by
  unfold evXOff; split_ifs <;> omega

/-- The product-padding offset has the parity needed to recover the field series after subtracting
the single-slot product shift. -/
theorem evXOff_par (k p : ℕ) : (evXOff k p + 1) % 2 = evSeriesPar p := by
  unfold evXOff
  rcases evFLen_evSeriesPar p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, h2]
  · rw [ite_eq_right (by omega), h2]
    split_ifs <;> rfl

private theorem tabRow_par (a : ℕ) (k : Fin 3) (β : ℝ) :
    HasLaurentParity (tabParity k) (tabRow (interCoeffsN a) k β) := by
  fin_cases k
  · exact FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_cosLaurent_of (by simp [tabParity]) _) _
  · exact FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_sinLaurent_of (by simp [tabParity]) _) _
  · exact FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_sinLaurent_of (by simp [tabParity]; omega) _) _

/-- The analytic even field series have the parity `evSeriesPar p`. -/
theorem hasLaurentParity_evSeriesRow (a : ℕ) (β : ℝ) {p : ℕ} (hp : p < 16) :
    HasLaurentParity (evSeriesPar p) (evSeriesRow a β p) := by
  have h0 := tabRow_par a 0 β
  have h1 := tabRow_par a 1 β
  have h2 := tabRow_par a 2 β
  simp only [tabParity, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte] at h0 h1 h2
  set B := paperEvenFieldN a
  interval_cases p
  · exact hasLaurentParity_sub_of (evFieldF_zero_shape B β).2 h0
  · exact evFieldU_zero_par B β
  · exact evFieldW_zero_par B β
  · exact hasLaurentParity_sub_of (evFieldF_one_shape B β).2 h1
  · exact evFieldU_one_par B β
  · exact evFieldW_one_par B β
  · exact evFieldDθ_zero_par B β
  · exact evFieldDθ_one_par B β
  · exact hasLaurentParity_sub_of
      (FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _)
      h2
  · exact (FiniteRank.HasLaurentParity.rowCombination
      (fun l ↦ hasLaurentParity_evenSwirlLapLaurent l) _).smul _
  · exact evFieldU_two_par B β
  · exact evFieldW_two_par B β
  · exact evFieldDθ_two_par B β
  · exact evFieldQ_par B β
  · exact (evPressRow0_shape B β).2
  · exact (evPressRow1_shape B β).2

section Exact

variable {a : ℕ} (ha : a < 19) (β : ℝ)
include ha

/-- The exact padded field rows in compact slots. -/
theorem evResXEx_eq (k : ℕ) {p : ℕ} (hp : p < 16) {i : ℕ} (hi : i < 301) :
    evResXEx a β k p i = if 1 ≤ 2 * i + evXOff k p ∧ 2 * i + evXOff k p ≤ 601 then
      evSeriesRow a β p (2 * i + evXOff k p - 1) else 0 := by
  unfold evResXEx evXpEx
  rcases evFLen_evSeriesPar p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : evXOff k p = 1 := by unfold evXOff; rw [ite_eq_left h1]
    rw [hx, ite_eq_left h1, ite_eq_left (by omega), evSeriesEx_eq_evSeriesRow ha β i hp, h2,
      show 2 * i + 1 - 1 = 2 * i + 0 by omega]
  · rw [ite_eq_right (by omega)]
    cases hk : Nat.beq k 2
    · have hx : evXOff k p = 2 := by unfold evXOff; rw [ite_eq_right (by omega), hk]; rfl
      rw [hx]
      simp only [Bool.not_false, ↓reduceIte]
      by_cases h0 : i < 300
      · rw [ite_eq_left h0, ite_eq_left (by omega), evSeriesEx_eq_evSeriesRow ha β _ hp, h2,
          show 2 * i + 1 = 2 * i + 2 - 1 by omega]
      · rw [ite_eq_right h0, ite_eq_right (by omega)]
    · have hx : evXOff k p = 0 := by unfold evXOff; rw [ite_eq_right (by omega), hk]; rfl
      rw [hx]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : i = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega)]
      · rw [ite_eq_right h0, ite_eq_left (by omega), evSeriesEx_eq_evSeriesRow ha β _ hp, h2,
          show 2 * (i - 1) + 1 = 2 * i + 0 - 1 by omega]

/-- **A product of the even kernel** in exact rows. -/
theorem rconv_evResXEx_resGEx (k : ℕ) {p g : ℕ} (hp : p < 16) (hg : g < 14)
    (hpar : evKParity k + 1 = evXOff k p + comboPar g) (q : ℕ) :
    rconv 301 302 (evResXEx a β k p) (resGEx β g) q =
      laurentConv 300 301 (evSeriesRow a β p) (comboRowEx β g) (2 * q + evKParity k) :=
  rconv_eq_laurentConv (hasLaurentParity_evSeriesRow a β hp) (evXOff_le k p) (comboPar_lt g)
    (evXOff_par k p) (by omega) (fun _ hi ↦ evResXEx_eq ha β k hp hi) (fun j _ ↦ resGEx_eq β hg j)

/-- **A field-only part of the even kernel** in exact rows. -/
theorem evOnlyAt_evResFEx {k p : ℕ} (hp : p < 16)
    (hoff : evKParity k + 2 * evOnlyOff k = 301 + evSeriesPar p) (q : ℕ) :
    evOnlyAt (evResFEx a β) k q p = widenRow 150 150 (evSeriesRow a β p) (2 * q + evKParity k) := by
  unfold evOnlyAt evResFEx widenRow laurentShift
  have hk : evKParity k < 2 := by unfold evKParity; split_ifs <;> omega
  rcases evFLen_evSeriesPar p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    by_cases h : evOnlyOff k ≤ q ∧ q - evOnlyOff k < 301
    · rw [ite_eq_left h, ite_eq_left (by omega), evSeriesEx_eq_evSeriesRow ha β _ hp, h2,
        show 2 * (q - evOnlyOff k) + 0 = 2 * q + evKParity k - (2 * 150 + 1) by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [h1]
    by_cases h : evOnlyOff k ≤ q ∧ q - evOnlyOff k < 300
    · rw [ite_eq_left h, ite_eq_left (by omega), evSeriesEx_eq_evSeriesRow ha β _ hp, h2,
        show 2 * (q - evOnlyOff k) + 1 = 2 * q + evKParity k - (2 * 150 + 1) by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

omit ha in
/-- The radial row less the table as the products and the field-only part of the kernel. -/
theorem evExactRow_zero_eq (n : ℕ) :
    evExactRow a 0 β n = widenRow 150 150 (evSeriesRow a β 0) n +
      laurentConv 300 301 (evSeriesRow a β 2) (comboRowEx β 0) n +
      laurentConv 300 301 (evSeriesRow a β 6) (comboRowEx β 1) n +
      laurentConv 300 301 (evSeriesRow a β 4) (comboRowEx β 2) n +
      laurentConv 300 301 (evSeriesRow a β 10) (comboRowEx β 3) n +
      laurentConv 300 301 (evSeriesRow a β 1) (comboRowEx β 4) n := by
  simp only [evExactRow, evVelRow, evLaurentRow, evResidualRow0, evPRows, evSeriesRow,
    comboRowEx_zero, comboRowEx_one, comboRowEx_two, comboRowEx_three, comboRowEx_four,
    profSeriesRow, prodRow_eq_conv, widenRow_sub, laurentShift_add, laurentShift_smul,
    laurentConv_add_right, laurentConv_smul_right, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Nat.reduceMul, Nat.reduceAdd, paperEvenFieldN_scale]
  ring

omit ha in
/-- The polar row less the table as the products and the field-only part of the kernel. -/
theorem evExactRow_one_eq (n : ℕ) :
    evExactRow a 1 β n = widenRow 150 150 (evSeriesRow a β 3) n +
      laurentConv 300 301 (evSeriesRow a β 5) (comboRowEx β 0) n +
      laurentConv 300 301 (evSeriesRow a β 7) (comboRowEx β 5) n +
      laurentConv 300 301 (evSeriesRow a β 1) (comboRowEx β 6) n +
      laurentConv 300 301 (evSeriesRow a β 4) (comboRowEx β 7) n +
      laurentConv 300 301 (evSeriesRow a β 13) (comboRowEx β 8) n +
      laurentConv 300 301 (evSeriesRow a β 10) (comboRowEx β 9) n := by
  simp only [evExactRow, evVelRow, evLaurentRow, evResidualRow1, evPRows, evSeriesRow,
    comboRowEx_zero, comboRowEx_five, comboRowEx_six, comboRowEx_seven, comboRowEx_eight,
    comboRowEx_nine, profSeriesRow, prodRow_eq_conv, prodCosRow, profCos, profCosQ,
    widenRow_sub, laurentShift_add, laurentShift_smul, laurentConv_add_right,
    laurentConv_smul_right, laurentConv_smul_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Nat.reduceMul, Nat.reduceAdd, paperEvenFieldN_scale]
  ring

omit ha in
/-- The azimuthal row less the table as the products and the field-only parts of the kernel. -/
theorem evExactRow_two_eq (n : ℕ) :
    evExactRow a 2 β n = widenRow 150 150 (evSeriesRow a β 8) n +
      widenRow 150 150 (evSeriesRow a β 9) n +
      laurentConv 300 301 (evSeriesRow a β 11) (comboRowEx β 0) n +
      laurentConv 300 301 (evSeriesRow a β 12) (comboRowEx β 5) n +
      laurentConv 300 301 (evSeriesRow a β 1) (comboRowEx β 10) n +
      laurentConv 300 301 (evSeriesRow a β 4) (comboRowEx β 11) n +
      laurentConv 300 301 (evSeriesRow a β 10) (comboRowEx β 12) n +
      laurentConv 300 301 (evSeriesRow a β 13) (comboRowEx β 13) n := by
  simp only [evExactRow, evVelRow, evLaurentRow, evResidualRow2, evFieldF_two_eq_add, evPRows,
    evSeriesRow, comboRowEx_zero, comboRowEx_five, comboRowEx_ten, comboRowEx_eleven,
    comboRowEx_twelve, comboRowEx_thirteen, profSeriesRow, prodRow_eq_conv, prodCosRow, profCos,
    profCosQ, widenRow_sub, widenRow_add, laurentShift_add, laurentShift_smul,
    laurentConv_add_right, laurentConv_smul_right, laurentConv_smul_left, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.reduceMul, Nat.reduceAdd, paperEvenFieldN_scale]
  ring

variable (q : ℕ)

/-- For a stored even field `a < 19`, the exact radial kernel program recovers the radial analytic
residual minus its table at Laurent slot `2*q+1`, combining five convolution terms and one
field-only row. -/
theorem evResEx_exact_zero :
    evResEx (evResXEx a β 0) (resGEx β) (evResFEx a β) 0 q = evExactRow a 0 β (2 * q + 1) := by
  -- The program is expanded for arbitrary tables first: expanded in place, the kernel compares the
  -- list sums of the certified products with their terms, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have hk : ∀ (X G F : ℕ → ℕ → ℝ), evResEx X G F 0 q =
      rconv 301 302 (X 2) (G 0) q + rconv 301 302 (X 6) (G 1) q + rconv 301 302 (X 4) (G 2) q +
        rconv 301 302 (X 10) (G 3) q + rconv 301 302 (X 1) (G 4) q + evOnlyAt F 0 q 0 := by
    intro X G F
    simp only [evResEx, show prodTerms 0 = [(2, 0), (6, 1), (4, 2), (10, 3), (1, 4)] from rfl,
      show onlyTerms 0 = [0] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring
  rw [hk]
  rw [rconv_evResXEx_resGEx ha β 0 (p := 2) (g := 0) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 0 (p := 6) (g := 1) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 0 (p := 4) (g := 2) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 0 (p := 10) (g := 3) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 0 (p := 1) (g := 4) (by norm_num) (by norm_num) (by decide),
    evOnlyAt_evResFEx ha β (k := 0) (p := 0) (by norm_num) (by decide), evExactRow_zero_eq,
    show evKParity 0 = 1 from rfl]
  ring

/-- For `a < 19`, the exact polar kernel program recovers the polar analytic residual minus its
table at slot `2*q+1`, combining its six products and field-only row. -/
theorem evResEx_exact_one :
    evResEx (evResXEx a β 1) (resGEx β) (evResFEx a β) 1 q = evExactRow a 1 β (2 * q + 1) := by
  -- The program is expanded for arbitrary tables first: expanded in place, the kernel compares the
  -- list sums of the certified products with their terms, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have hk : ∀ (X G F : ℕ → ℕ → ℝ), evResEx X G F 1 q =
      rconv 301 302 (X 5) (G 0) q + rconv 301 302 (X 7) (G 5) q + rconv 301 302 (X 1) (G 6) q +
        rconv 301 302 (X 4) (G 7) q + rconv 301 302 (X 13) (G 8) q +
        rconv 301 302 (X 10) (G 9) q + evOnlyAt F 1 q 3 := by
    intro X G F
    simp only [evResEx,
      show prodTerms 1 = [(5, 0), (7, 5), (1, 6), (4, 7), (13, 8), (10, 9)] from rfl,
      show onlyTerms 1 = [3] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring
  rw [hk]
  rw [rconv_evResXEx_resGEx ha β 1 (p := 5) (g := 0) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 1 (p := 7) (g := 5) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 1 (p := 1) (g := 6) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 1 (p := 4) (g := 7) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 1 (p := 13) (g := 8) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 1 (p := 10) (g := 9) (by norm_num) (by norm_num) (by decide),
    evOnlyAt_evResFEx ha β (k := 1) (p := 3) (by norm_num) (by decide), evExactRow_one_eq,
    show evKParity 1 = 1 from rfl]
  ring

/-- For `a < 19`, the exact swirl kernel program recovers the swirl analytic residual minus its
table at slot `2*q`, with separate ordinary and angular-Laplacian field-only rows. -/
theorem evResEx_exact_two :
    evResEx (evResXEx a β 2) (resGEx β) (evResFEx a β) 2 q = evExactRow a 2 β (2 * q) := by
  -- The program is expanded for arbitrary tables first: expanded in place, the kernel compares the
  -- list sums of the certified products with their terms, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have hk : ∀ (X G F : ℕ → ℕ → ℝ), evResEx X G F 2 q =
      rconv 301 302 (X 11) (G 0) q + rconv 301 302 (X 12) (G 5) q +
        rconv 301 302 (X 1) (G 10) q + rconv 301 302 (X 4) (G 11) q +
        rconv 301 302 (X 10) (G 12) q + rconv 301 302 (X 13) (G 13) q +
        (evOnlyAt F 2 q 8 + evOnlyAt F 2 q 9) := by
    intro X G F
    simp only [evResEx,
      show prodTerms 2 = [(11, 0), (12, 5), (1, 10), (4, 11), (10, 12), (13, 13)] from rfl,
      show onlyTerms 2 = [8, 9] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring
  rw [hk]
  rw [rconv_evResXEx_resGEx ha β 2 (p := 11) (g := 0) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 2 (p := 12) (g := 5) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 2 (p := 1) (g := 10) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 2 (p := 4) (g := 11) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 2 (p := 10) (g := 12) (by norm_num) (by norm_num) (by decide),
    rconv_evResXEx_resGEx ha β 2 (p := 13) (g := 13) (by norm_num) (by norm_num) (by decide),
    evOnlyAt_evResFEx ha β (k := 2) (p := 8) (by norm_num) (by decide),
    evOnlyAt_evResFEx ha β (k := 2) (p := 9) (by norm_num) (by decide), evExactRow_two_eq,
    show evKParity 2 = 0 from rfl, add_zero]
  ring

/-- **The exact program of the even kernel is the analytic residual row less the table.** -/
theorem evResEx_eq_evExactRow (k : Fin 3) :
    evResEx (evResXEx a β k) (resGEx β) (evResFEx a β) k q =
      evExactRow a k β (2 * q + evKParity k) := by
  fin_cases k
  · exact evResEx_exact_zero ha β q
  · exact evResEx_exact_one ha β q
  · exact evResEx_exact_two ha β q

end Exact

end NavierStokes.Nonuniqueness.EvenResidual
