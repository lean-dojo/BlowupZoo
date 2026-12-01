/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualProfileSeriesBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowsSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeDecode

/-!
# The roundings of the series against exact values

The products of the residual rows read the field series and the profile series through further
roundings. Against real values `E` at a coefficient, and in `ℓ¹` against the exact series when the
series are within `seriesErr`, `profSeriesErr` of `2^100` times them:

* the rounded field rows `xVal` (rounded from `2^100` by `2^44`, scale `2^56`) and their padded
  form `xpVal` (`abs_xVal_sub_le_abs`, **`sum_abs_xVal_sub_le`**, **`sum_abs_xpVal_sub_le`**);
* the field-only values, the signed slots of the spread series as `onlyFOf_spec` reads them, at
  `2^100` (`fieldSAt_facts`, with `abs_fieldSeries_sub_le`);
* the profile combinations `comboVal` (rounded by `2^45`, scale `2^55`) against
  `comboEx = ∑ c · (shifted profSeriesEx)` with the coefficients of `comboTerms`
  (`abs_comboVal_sub_le_abs`, **`sum_abs_comboVal_sub_le`**);
* the reduced pressure rows `yVal` (series `14`, `15` rounded by `2^52`, scale `2^48`)
  (`abs_yVal_sub_le_abs`, **`sum_abs_yVal_sub_le`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows

/-- A number within `D` of `2^k M` rounds by `2^k` to within `1/2 + D / 2^k` of `M`. -/
theorem abs_roundShift_sub_of_le {k : ℕ} (hk : 1 ≤ k) {X : ℤ} {M D : ℝ}
    (h : |(X : ℝ) - 2 ^ k * M| ≤ D) : |(roundShift k X : ℝ) - M| ≤ 1 / 2 + D / 2 ^ k := by
  have h1 := abs_roundShift_sub_le k hk X
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have e : (X : ℝ) / 2 ^ k - M = ((X : ℝ) - 2 ^ k * M) / 2 ^ k := by field_simp
  have h3 : |(X : ℝ) / 2 ^ k - M| ≤ D / 2 ^ k := by
    rw [e, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right h hpos.le
  calc |(roundShift k X : ℝ) - M|
      ≤ |(roundShift k X : ℝ) - X / 2 ^ k| + |(X : ℝ) / 2 ^ k - M| := abs_sub_le _ _ _
    _ ≤ 1 / 2 + D / 2 ^ k := add_le_add h1 h3

/-! ### The field series in the product layout -/

section Field

variable {st : ℕ → ℕ} {a j p : ℕ}

/-- A field series with its specification fits `fLen p + 1` words of the kernel. -/
theorem fieldSeriesOf_lt_fLen (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) :
    residualKernel.fieldSeriesOf st a j p < 2 ^ (residualKernel.W * (fLen p + 1)) := by
  have := residualKernel.fieldSeriesOf_lt residualKernel_paramSpec hS
  rwa [seriesFam_famLen j hp] at this

/-- The slots of the spread field series are its signed slots plus the bias. -/
theorem slot_fieldSAt (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) {l : ℕ}
    (hl : l < fLen p + 1) :
    (slot residualRows.Wp l (residualRows.fieldSAt st a j p) : ℤ) =
      signedSlot 160 l (residualKernel.fieldSeriesOf st a j p) + slotBias residualRows.K.W := by
  rw [fieldSAt_eq residualRows st a j hp]
  change (slot residualRows.Wp l (residualRows.spreadS (residualKernel.fieldSeriesOf st a j p)) :
    ℤ) = _
  rw [slot_spreadS residualRows residualRows_rParamSpec (by have := fLen_cases p; omega)
    (fieldSeriesOf_lt_fLen hS hp) hl]
  unfold signedSlot
  change (slot 160 l (residualKernel.fieldSeriesOf st a j p) : ℤ) =
    (slot 160 l (residualKernel.fieldSeriesOf st a j p) : ℤ) - slotBias 160 + slotBias 160
  ring

/-- The spread field series fits `fLen p + 1` words of the program. -/
theorem fieldSAt_lt (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) :
    residualRows.fieldSAt st a j p < 2 ^ (residualRows.Wp * (fLen p + 1)) := by
  rw [fieldSAt_eq residualRows st a j hp]
  exact spreadS_lt residualRows residualRows_rParamSpec (by have := fLen_cases p; omega)
    (fieldSeriesOf_lt_fLen hS hp)

/-- **The field-only values.** The spread field series has the slots `Fv i + slotBias W` with
`Fv i` slot `i + 1` of the series (scale `2^100`, `abs_fieldSeries_sub_le`): the hypotheses
`hf` of `resRowOf_spec`. -/
theorem fieldSAt_facts (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) :
    residualRows.fieldSAt st a j p < 2 ^ (residualRows.Wp * (fLen p + 1)) ∧
      ∀ i < fLen p, (slot residualRows.Wp (i + 1) (residualRows.fieldSAt st a j p) : ℤ) =
        signedSlot 160 (i + 1) (residualKernel.fieldSeriesOf st a j p) +
          slotBias residualRows.K.W :=
  ⟨fieldSAt_lt hS hp, fun _ hi ↦ slot_fieldSAt hS hp (by omega)⟩

/-- The series guard of `fieldGuards`. -/
theorem seriesGuard_of_fieldGuards {pst : ℕ → ℕ} (hg : residualRows.fieldGuards st pst a j = true)
    (hp : p < 16) :
    signedGuardCheck 160 (seriesBits p) (fLen p + 1) (residualKernel.fieldSeriesOf st a j p) =
      true := by
  unfold ResidualRows.fieldGuards at hg
  rw [Bool.and_eq_true] at hg
  exact List.all_eq_true.mp hg.1 p (List.mem_range.mpr hp)

/-- Under the series guard the signed slots of a field series are at most `2^110`. -/
theorem abs_signedSlot_fieldSeries_le
    (hg : signedGuardCheck 160 (seriesBits p) (fLen p + 1)
      (residualKernel.fieldSeriesOf st a j p) = true) {l : ℕ} (hl : l < fLen p + 1) :
    |signedSlot 160 l (residualKernel.fieldSeriesOf st a j p)| ≤ 2 ^ 110 := by
  have hb : seriesBits p < 160 := by unfold seriesBits; cases Nat.ble 14 p <;> decide
  have h := natAbs_signedSlot_le_of_signedGuardCheck hb hg hl
  have hs : slotBias (seriesBits p) ≤ 2 ^ 110 := by
    unfold seriesBits
    cases Nat.ble 14 p
    · exact (show slotBias 111 = 2 ^ 110 from slotBias_succ 110).le
    · change slotBias 107 ≤ 2 ^ 110
      rw [show slotBias 107 = 2 ^ 106 from slotBias_succ 106]; norm_num
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h.trans hs

/-- The rounded field row is the signed slot rounded by `2^44`. -/
theorem xVal_eq (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) {l : ℕ}
    (hl : l < fLen p + 1) :
    residualRows.xVal (residualRows.fieldSAt st a j p) l =
      roundShift 44 (signedSlot 160 l (residualKernel.fieldSeriesOf st a j p)) := by
  unfold ResidualRows.xVal roundShift
  rw [slot_fieldSAt hS hp hl]
  norm_num

variable {H δ : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- The rounded field row is within `1/2 + |s - 2^100 E| / 2^44` of `2^56 E` for every
real `E`, with `s` the signed slot of the series. -/
theorem abs_xVal_sub_le_abs (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16) {u : ℕ}
    (hu : u < fLen p) (E : ℝ) :
    |(residualRows.xVal (residualRows.fieldSAt st a j p) (u + 1) : ℝ) - 2 ^ 56 * E| ≤
      1 / 2 + |(signedSlot 160 (u + 1) (residualKernel.fieldSeriesOf st a j p) : ℝ) -
        2 ^ 100 * E| / 2 ^ 44 := by
  rw [xVal_eq hS hp (by omega)]
  refine abs_roundShift_sub_of_le (by norm_num) (le_of_eq ?_)
  ring_nf

/-- **The rounded field rows in `ℓ¹`.** -/
theorem sum_abs_xVal_sub_le (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16)
    (hH : ∀ v < 15, ∀ l < 150,
      |(residualKernel.stageVal st a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ u ∈ range (fLen p),
        |(residualRows.xVal (residualRows.fieldSAt st a j p) (u + 1) : ℝ) -
          2 ^ 56 * seriesEx H κ p u| ≤ fLen p / 2 + seriesErrL1 H δ κ ε p / 2 ^ 44 := by
  calc _ ≤ ∑ u ∈ range (fLen p), (1 / 2 +
        |(signedSlot 160 (u + 1) (residualKernel.fieldSeriesOf st a j p) : ℝ) -
          2 ^ 100 * seriesEx H κ p u| / 2 ^ 44) :=
        sum_le_sum fun u hu ↦ abs_xVal_sub_le_abs hS hp (mem_range.mp hu) _
    _ = fLen p / 2 + (∑ u ∈ range (fLen p),
        |(signedSlot 160 (u + 1) (residualKernel.fieldSeriesOf st a j p) : ℝ) -
          2 ^ 100 * seriesEx H κ p u|) / 2 ^ 44 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_div]; ring
    _ ≤ fLen p / 2 + seriesErrL1 H δ κ ε p / 2 ^ 44 := by
        gcongr
        exact sum_abs_fieldSeries_sub_le hS hp hH hκ

/-- The rounded field series `p` is `fieldXOf` of the spread series. -/
theorem fieldXAt_eq (st : ℕ → ℕ) (a j : ℕ) (hp : p < 16) :
    residualRows.fieldXAt st a j p = residualRows.fieldXOf (residualRows.fieldSAt st a j p) p := by
  interval_cases p <;>
    simp only [ResidualRows.fieldXAt, ResidualRows.fieldX, Nat.beq_refl, cond_eq_ite, Nat.beq_eq,
      ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      one_ne_zero, zero_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, Nat.succ_ne_self]

/-- The slots of the rounded field series: `xVal + cf`, under the series guard. -/
theorem slot_fieldXAt (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16)
    (hg : signedGuardCheck 160 (seriesBits p) (fLen p + 1)
      (residualKernel.fieldSeriesOf st a j p) = true) :
    residualRows.fieldXAt st a j p < 2 ^ (residualRows.Wp * (fLen p + 1)) ∧
      ∀ l < fLen p + 1, (slot residualRows.Wp l (residualRows.fieldXAt st a j p) : ℤ) =
        residualRows.xVal (residualRows.fieldSAt st a j p) l + residualRows.cf := by
  rw [fieldXAt_eq st a j hp]
  refine slot_fieldXOf residualRows residualRows_rParamSpec residualRows_fParamSpec
      (fieldSAt_lt hS hp) fun l hl ↦ ?_
  rw [slot_fieldSAt hS hp hl, add_sub_cancel_right]
  exact abs_signedSlot_fieldSeries_le hg hl

/-- The padded rounded field row from the rounded field row. -/
theorem xpVal_eq (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16)
    (hg : signedGuardCheck 160 (seriesBits p) (fLen p + 1)
      (residualKernel.fieldSeriesOf st a j p) = true) (top : Bool) {t : ℕ} (ht : t < 301) :
    residualRows.xpVal (residualRows.fieldXAt st a j p) p top t =
      if fLen p = 301 then residualRows.xVal (residualRows.fieldSAt st a j p) (t + 1)
      else if top then
        (if t < 300 then residualRows.xVal (residualRows.fieldSAt st a j p) (t + 1) else 0)
      else if t = 0 then 0 else residualRows.xVal (residualRows.fieldSAt st a j p) t := by
  have hs := (slot_fieldXAt hS hp hg).2
  have hc := fLen_cases p
  unfold ResidualRows.xpVal
  split_ifs <;>
    first | rfl | (rw [hs _ (by omega)]; ring)

/-- The exact padded field row: `seriesEx` in the places of `xpVal`, zero in the padding. -/
def xpEx (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p : ℕ) (top : Bool) (t : ℕ) : ℝ :=
  if fLen p = 301 then seriesEx H κ p t
  else if top then (if t < 300 then seriesEx H κ p t else 0)
  else if t = 0 then 0 else seriesEx H κ p (t - 1)

/-- **The padded rounded field rows in `ℓ¹`.** -/
theorem sum_abs_xpVal_sub_le (hS : residualKernel.SeriesSpec st a j p) (hp : p < 16)
    (hg : signedGuardCheck 160 (seriesBits p) (fLen p + 1)
      (residualKernel.fieldSeriesOf st a j p) = true)
    (hH : ∀ v < 15, ∀ l < 150,
      |(residualKernel.stageVal st a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) (top : Bool) :
    ∑ t ∈ range 301, |(residualRows.xpVal (residualRows.fieldXAt st a j p) p top t : ℝ) -
        2 ^ 56 * xpEx H κ p top t| ≤ fLen p / 2 + seriesErrL1 H δ κ ε p / 2 ^ 44 := by
  refine le_trans (le_of_eq ?_) (sum_abs_xVal_sub_le hS hp hH hκ)
  have hx : ∀ t < 301, residualRows.xpVal (residualRows.fieldXAt st a j p) p top t = _ :=
    fun t ht ↦ xpVal_eq hS hp hg top ht
  rcases fLen_cases p with h | h
  · cases top
    · rw [sum_range_succ', h]
      simp only [hx _ (by omega : 0 < 301), h, xpEx]
      norm_num
      refine sum_congr rfl fun t ht ↦ ?_
      rw [hx _ (by have := mem_range.mp ht; omega)]
      simp [h]
    · rw [sum_range_succ, h]
      simp only [hx _ (by omega : 300 < 301), h, xpEx]
      norm_num
      refine sum_congr rfl fun t ht ↦ ?_
      have ht' := mem_range.mp ht
      rw [hx _ (by omega)]
      simp [h, ht']
  · rw [h]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [hx _ (mem_range.mp ht)]
    simp [xpEx, h]

/-- The reduced pressure row is the signed slot of the series rounded by `2^52`. -/
theorem yVal_eq {k : ℕ} (hS : residualKernel.SeriesSpec st a j (14 + k)) (hk : k < 2) {t : ℕ}
    (ht : t < 300) :
    residualRows.yVal (residualRows.fieldSAt st a j (14 + k)) t =
      roundShift 52 (signedSlot 160 (t + 1) (residualKernel.fieldSeriesOf st a j (14 + k))) := by
  have hl : fLen (14 + k) = 300 := by interval_cases k <;> rfl
  unfold ResidualRows.yVal roundShift
  rw [slot_fieldSAt hS (by omega) (by omega)]
  norm_num

/-- The reduced pressure row is within `1/2 + |s - 2^100 E| / 2^52` of `2^48 E` for every
real `E`, with `s` the signed slot of the series `14 + k`. -/
theorem abs_yVal_sub_le_abs {k : ℕ} (hS : residualKernel.SeriesSpec st a j (14 + k)) (hk : k < 2)
    {t : ℕ} (ht : t < 300) (E : ℝ) :
    |(residualRows.yVal (residualRows.fieldSAt st a j (14 + k)) t : ℝ) - 2 ^ 48 * E| ≤
      1 / 2 + |(signedSlot 160 (t + 1) (residualKernel.fieldSeriesOf st a j (14 + k)) : ℝ) -
        2 ^ 100 * E| / 2 ^ 52 := by
  rw [yVal_eq hS hk ht]
  refine abs_roundShift_sub_of_le (by norm_num) (le_of_eq ?_)
  ring_nf

/-- **The reduced pressure rows in `ℓ¹`.** -/
theorem sum_abs_yVal_sub_le {k : ℕ} (hS : residualKernel.SeriesSpec st a j (14 + k)) (hk : k < 2)
    (hH : ∀ v < 15, ∀ l < 150,
      |(residualKernel.stageVal st a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ t ∈ range 300, |(residualRows.yVal (residualRows.fieldSAt st a j (14 + k)) t : ℝ) -
        2 ^ 48 * seriesEx H κ (14 + k) t| ≤ 150 + seriesErrL1 H δ κ ε (14 + k) / 2 ^ 52 := by
  have hl : fLen (14 + k) = 300 := by interval_cases k <;> rfl
  calc _ ≤ ∑ t ∈ range 300, (1 / 2 +
        |(signedSlot 160 (t + 1) (residualKernel.fieldSeriesOf st a j (14 + k)) : ℝ) -
          2 ^ 100 * seriesEx H κ (14 + k) t| / 2 ^ 52) :=
        sum_le_sum fun t ht ↦ abs_yVal_sub_le_abs hS hk (mem_range.mp ht) _
    _ = 150 + (∑ t ∈ range 300,
        |(signedSlot 160 (t + 1) (residualKernel.fieldSeriesOf st a j (14 + k)) : ℝ) -
          2 ^ 100 * seriesEx H κ (14 + k) t|) / 2 ^ 52 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_div]; norm_num
    _ ≤ 150 + seriesErrL1 H δ κ ε (14 + k) / 2 ^ 52 := by
        gcongr
        have := sum_abs_fieldSeries_sub_le hS (by omega) hH hκ
        rwa [hl] at this

end Field

/-! ### The profile combinations -/

section Combo

variable {pst : ℕ → ℕ} {j B : ℕ}

/-- The profile series read through `profSAt`: `pv` is its signed slot `t + 1`. -/
theorem pv_profSAt {p : ℕ} (hG : residualKernel.PPassSpec pst (residualKernel.profProgram j p) B)
    (hp : p < 11) {t : ℕ} (ht : t < pLen p) :
    residualRows.pv (residualRows.profSAt pst j) p t =
      signedSlot 160 (t + 1) (residualKernel.profSeriesOf pst j p) := by
  obtain ⟨hf7, -⟩ := profProgram_shape j hp
  have hlen : residualKernel.pfamLen (residualKernel.profProgram j p).2 = pLen p := by
    interval_cases p <;> rfl
  have hx := residualKernel.profSeriesOf_lt residualKernel_pparamSpec
    (residualKernel_pfamSpec hf7) hG
  rw [hlen] at hx
  unfold ResidualRows.pv
  have hpl : pLen p = 300 ∨ pLen p = 301 := by
    unfold pLen; cases (Nat.beq p 3 || Nat.beq p 9 || Nat.beq p 10) <;> simp
  rw [slot_profSAt residualRows residualRows_rParamSpec pst j hp (by omega) hx ht]
  rfl

/-- The exact profile series `p` shifted by `s` coefficients, at the coefficient `t`. -/
def pShiftEx (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p s t : ℕ) : ℝ :=
  if s ≤ t ∧ t < s + pLen p then profSeriesEx HA κ p (t - s) else 0

/-- The exact profile combination `g` at the coefficient `t`: the terms `(c, p, s)` of
`comboTerms g` on the exact profile series. -/
def comboEx (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (g t : ℕ) : ℝ :=
  ((comboTerms g).map fun x ↦ (x.1 : ℝ) * pShiftEx HA κ x.2.1 x.2.2 t).sum

/-- The `ℓ¹` error bound of the profile combination `g` (scale `2^55`). -/
def comboErrL1 (HA δA : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (g : ℕ) : ℝ :=
  gLen g / 2 + ((comboTerms g).map fun x ↦ |(x.1 : ℝ)| * profSeriesErrL1 HA δA κ ε x.2.1).sum /
    2 ^ 45

/-- Termwise bounds `|u x - K v x| ≤ e x` give `|∑ c u - K ∑ c v| ≤ ∑ |c| e` over a
list. -/
theorem abs_list_sum_mul_sub_le {α : Type*} (xs : List α) (c u v e : α → ℝ) (K : ℝ)
    (h : ∀ x ∈ xs, |u x - K * v x| ≤ e x) :
    |(xs.map fun x ↦ c x * u x).sum - K * (xs.map fun x ↦ c x * v x).sum| ≤
      (xs.map fun x ↦ |c x| * e x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have e1 : c x * u x + (xs.map fun x ↦ c x * u x).sum -
        K * (c x * v x + (xs.map fun x ↦ c x * v x).sum) =
        c x * (u x - K * v x) + ((xs.map fun x ↦ c x * u x).sum -
          K * (xs.map fun x ↦ c x * v x).sum) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- The shifted actual profile series against the shifted exact one. -/
theorem abs_pvShift_sub {p : ℕ}
    (hG : residualKernel.PPassSpec pst (residualKernel.profProgram j p) B)
    (hp : p < 11) (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (s t : ℕ) :
    |(residualRows.pvShift (residualRows.profSAt pst j) p s t : ℝ) -
        2 ^ 100 * pShiftEx HA κ p s t| =
      if s ≤ t ∧ t < s + pLen p then
        |(signedSlot 160 (t - s + 1) (residualKernel.profSeriesOf pst j p) : ℝ) -
          2 ^ 100 * profSeriesEx HA κ p (t - s)| else 0 := by
  unfold ResidualRows.pvShift pShiftEx
  split_ifs with h
  · rw [pv_profSAt hG hp (by omega)]
  · simp

/-- The rounded profile combination is the combination of the shifted profile series
rounded by `2^45`. -/
theorem comboVal_eq (ps : ℕ → ℕ) (g t : ℕ) :
    residualRows.comboVal ps g t =
      roundShift 45
        (((comboTerms g).map fun x ↦ x.1 * residualRows.pvShift ps x.2.1 x.2.2 t).sum) :=
  rfl

/-- The combination against the exact one with the actual errors of the shifted series. -/
theorem abs_comboVal_sub_le_abs (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (g t : ℕ) :
    |(residualRows.comboVal (residualRows.profSAt pst j) g t : ℝ) - 2 ^ 55 * comboEx HA κ g t| ≤
      1 / 2 + ((comboTerms g).map fun x ↦ |(x.1 : ℝ)| *
        |(residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t : ℝ) -
          2 ^ 100 * pShiftEx HA κ x.2.1 x.2.2 t|).sum / 2 ^ 45 := by
  rw [comboVal_eq]
  refine abs_roundShift_sub_of_le (by norm_num) ?_
  have h := abs_list_sum_mul_sub_le (comboTerms g) (fun x ↦ (x.1 : ℝ))
    (fun x ↦ (residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t : ℝ))
    (fun x ↦ pShiftEx HA κ x.2.1 x.2.2 t)
    (fun x ↦ |(residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t : ℝ) -
      2 ^ 100 * pShiftEx HA κ x.2.1 x.2.2 t|) (2 ^ 100) (fun x _ ↦ le_rfl)
  have e1 : ((((comboTerms g).map fun x ↦
      x.1 * residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t).sum : ℤ) : ℝ) =
      ((comboTerms g).map fun x ↦ (x.1 : ℝ) *
        (residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t : ℝ)).sum := by
    rw [Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
    simp
  rw [e1, show (2 : ℝ) ^ 45 * (2 ^ 55 * comboEx HA κ g t) = 2 ^ 100 * comboEx HA κ g t by
    rw [← mul_assoc]; norm_num]
  exact h

variable {HA δA : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- For nonnegative `f`, the sum over `t < n` of `f` shifted by `s` and cut to `L`
coefficients is at most `∑_{u < L} f u`. -/
theorem sum_range_shift_le (n s L : ℕ) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ t ∈ range n, (if s ≤ t ∧ t < s + L then f (t - s) else 0) ≤ ∑ u ∈ range L, f u := by
  rw [← sum_filter]
  calc ∑ t ∈ (range n).filter (fun t ↦ s ≤ t ∧ t < s + L), f (t - s)
      ≤ ∑ t ∈ Ico s (s + L), f (t - s) := by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun u _ _ ↦ hf _)
        have := (mem_filter.mp ht).2
        exact mem_Ico.mpr this
    _ = ∑ u ∈ range L, f u := by
        rw [sum_Ico_eq_sum_range]
        simp

/-- **The profile combinations in `ℓ¹`.** -/
theorem sum_abs_comboVal_sub_le (hG : ∀ p < 11,
      residualKernel.PPassSpec pst (residualKernel.profProgram j p) B)
    (hHA : ∀ v < 6, ∀ l < 150, |(residualKernel.pstageVal pst v l : ℝ) - 2 ^ 194 * HA v l| ≤ δA v l)
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {g : ℕ} (hg : g < 14) :
    ∑ t ∈ range (gLen g), |(residualRows.comboVal (residualRows.profSAt pst j) g t : ℝ) -
        2 ^ 55 * comboEx HA κ g t| ≤ comboErrL1 HA δA κ ε g := by
  calc _ ≤ ∑ t ∈ range (gLen g), (1 / 2 + ((comboTerms g).map fun x ↦ |(x.1 : ℝ)| *
        |(residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t : ℝ) -
          2 ^ 100 * pShiftEx HA κ x.2.1 x.2.2 t|).sum / 2 ^ 45) :=
        sum_le_sum fun t _ ↦ abs_comboVal_sub_le_abs HA κ g t
    _ = gLen g / 2 + (∑ t ∈ range (gLen g), ((comboTerms g).map fun x ↦ |(x.1 : ℝ)| *
        |(residualRows.pvShift (residualRows.profSAt pst j) x.2.1 x.2.2 t : ℝ) -
          2 ^ 100 * pShiftEx HA κ x.2.1 x.2.2 t|).sum) / 2 ^ 45 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_div]; ring
    _ ≤ comboErrL1 HA δA κ ε g := by
        unfold comboErrL1
        gcongr
        rw [sum_list_map_comm]
        refine List.sum_le_sum fun x hx ↦ ?_
        have hp := (comboTerms_shape g hg x hx).1
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simp only [abs_pvShift_sub (hG _ hp) hp]
        refine (sum_range_shift_le (gLen g) x.2.2 (pLen x.2.1)
          (fun u ↦ |(signedSlot 160 (u + 1) (residualKernel.profSeriesOf pst j x.2.1) : ℝ) -
            2 ^ 100 * profSeriesEx HA κ x.2.1 u|) fun _ ↦ abs_nonneg _).trans ?_
        exact sum_abs_profSeries_sub_le (hG _ hp) hp hHA hκ

end Combo

end NavierStokes.Nonuniqueness.Determinant
