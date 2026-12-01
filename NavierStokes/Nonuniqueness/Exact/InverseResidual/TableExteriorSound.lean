/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableExteriorPrograms

/-!
# The exterior program of a stored table is the rounded quadratic form, for every layout

## Motivation

The exterior program `tableExtValue` returns one integer for a field and a frame component of a
stored table (arXiv:2509.25116v3, p. 43: the part of (4.77) of Hou, Wang and Yang outside the
ball). Which sum of products of the stored coefficients and the rounded moments is this integer?

## The idea

The program works on rows packed into long integers, and each step is exact as long as every
entry fits its slot. A row of coefficients of `w` bits is widened to slots of `W ≥ w` bits by
SymLean's `spread` and a constant row, and the signed slots do not change. The rows of `C M̂`
and `Ĵ C` are packed combinations of rows; an entry is a sum of `150` or `301` products of a
coefficient below `2 ^ (w - 1)` and a moment below `2 ^ 57`, and the two widths of the layout
were chosen so that it fits, for every `w ≥ 1`. The dot product of two rows is computed with
natural sums and the biases are removed at the end. So the value is
`∑_m ∑_{l'} (C M̂)_{m l'} (Ĵ C)_{m l'}`. This is level 8's argument with the widths as variables.

## Main results

* `spread_add_constSlots_slots`, `spread_add_constSlots_lt`, `signedSlot_spread_add_constSlots`
  (all widths `0 < w ≤ W`, all rows of `150` slots): widening a packed row keeps its signed
  slots.
* `tableRowDot_eq` (all widths `wa, wb ≥ 1`): the dot product of the signed slots.
* `TableLayout.le_extLeftWidth`, `TableLayout.extLeft_fit`, `TableLayout.extRight_fit` (all
  layouts with `0 < coefWidth`): the widths of the layout hold the entries.
* `tableExtThetaRow_spec`, `signedSlot_tableExtLeftRow`, `signedSlot_tableExtRightRow` (all
  layouts with `0 < coefWidth`, all rows, checked literals): the rows of the program.
* `tableExtValue_eq` (all layouts with `0 < coefWidth`, all rows, all fields and components,
  checked literals): the value of the program is the rounded quadratic form of the signed slots.

## Relations

The programs are those of `TableExteriorPrograms.lean`. SymLean's `spread_packSlots`,
`packSlots_of_zero`, `constSlots_eq`, `slot_packed_eq`, `fitsSlot_sum_mul`,
`signedSlot_packedRowCombination_slots`; level 8's `FiniteRank.slotWindow_lt`,
`FiniteRank.slot_slotWindow`, `ExteriorLiterals.thetaRow_lt`, `signedSlot_thetaRow`,
`natAbs_thetaMatrix_le`, `signedSlot_betaRow`, `natAbs_betaMatrix_le`
(`Profile/FiniteRank/ExteriorProgram.lean`). Level 8's `rowDot_eq`,
`ExteriorLiterals.signedSlot_coeffRow` and `extValue_eq` are the cases of its layout; the three
`example`s at the end derive them from the general statements. `TableExteriorBound.lean` uses
`tableExtValue_eq`.

## What stays open

Nothing here. The three widening lemmas are about SymLean's packed rows only and are candidates
for SymLean (`CAS/Numerics/PackedSpreadSteps.lean`).
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank (thetaMatrix betaMatrix)

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### Widening a packed row of signed slots -/

/-- **The slots of a widened row.** For widths `0 < w ≤ W` and a row `x` of `150` slots of
width `w`, the row `spread w W 8 x` plus the constant row `2 ^ (W - 1) - 2 ^ (w - 1)` is the
packing, in slots of width `W`, of the slots of `x` shifted by this constant, and every shifted
slot is below `2 ^ W`. -/
theorem spread_add_constSlots_slots {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) {x : ℕ}
    (hx : x < 2 ^ (w * 150)) :
    spread w W 8 x + constSlots W 150 (2 ^ (W - 1) - 2 ^ (w - 1)) =
        packSlots W 150 (fun i ↦ slot w i x + (2 ^ (W - 1) - 2 ^ (w - 1))) ∧
      ∀ i < 150, slot w i x + (2 ^ (W - 1) - 2 ^ (w - 1)) < 2 ^ W := by
  have hW0 : 0 < W := hw.trans_le hW
  have hx' : x < 2 ^ (w * 2 ^ 8) :=
    hx.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left w (by norm_num)))
  have hz : ∀ i, 150 ≤ i → i < 2 ^ 8 → slot w i x = 0 := fun i hi _ ↦ slot_eq_zero_of_lt hx hi
  have hsp : spread w W 8 x = packSlots W 150 (fun i ↦ slot w i x) := by
    conv_lhs => rw [← packSlots_slot hx']
    rw [spread_packSlots hW fun i ↦ slot_lt w i x, packSlots_of_zero (by norm_num) hz]
  have h2 := Nat.two_pow_pred_add_two_pow_pred hw
  have h3 := Nat.two_pow_pred_add_two_pow_pred hW0
  have h4 : 2 ^ (w - 1) ≤ 2 ^ (W - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hW 1)
  have hlt : ∀ i < 150, slot w i x + (2 ^ (W - 1) - 2 ^ (w - 1)) < 2 ^ W := fun i _ ↦ by
    have h1 := slot_lt w i x
    omega
  refine ⟨?_, hlt⟩
  rw [hsp, constSlots_eq hW0, packSlots_add]

/-- A widened row of `150` slots of width `W` is below `2 ^ (W * 150)`. -/
theorem spread_add_constSlots_lt {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) {x : ℕ}
    (hx : x < 2 ^ (w * 150)) :
    spread w W 8 x + constSlots W 150 (2 ^ (W - 1) - 2 ^ (w - 1)) < 2 ^ (W * 150) := by
  obtain ⟨he, hlt⟩ := spread_add_constSlots_slots hw hW hx
  rw [he]
  exact packSlots_lt hlt

/-- **Widening keeps the signed slots.** For widths `0 < w ≤ W` and a row `x` of `150` slots of
width `w`, the signed slot `l < 150` of width `W` of the widened row is the signed slot `l` of
width `w` of `x`: the constant row turns the bias `2 ^ (w - 1)` into the bias `2 ^ (W - 1)`. -/
theorem signedSlot_spread_add_constSlots {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) {x : ℕ}
    (hx : x < 2 ^ (w * 150)) {l : ℕ} (hl : l < 150) :
    signedSlot W l (spread w W 8 x + constSlots W 150 (2 ^ (W - 1) - 2 ^ (w - 1))) =
      signedSlot w l x := by
  obtain ⟨he, hlt⟩ := spread_add_constSlots_slots hw hW hx
  have h2 := Nat.two_pow_pred_add_two_pow_pred hw
  have h3 := Nat.two_pow_pred_add_two_pow_pred (hw.trans_le hW)
  have h4 : 2 ^ (w - 1) ≤ 2 ^ (W - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hW 1)
  rw [signedSlot, signedSlot, he, slot_packed_eq hlt, ite_eq_left hl, slotBias_eq, slotBias_eq]
  omega

/-! ### The dot product of two rows -/

/-- **The dot product program**: for widths `wa, wb ≥ 1`, `tableRowDot wa wb a b` is the sum
over the `150` slots of the products of the signed slots of `a` (width `wa`) and `b` (width
`wb`). -/
theorem tableRowDot_eq {wa wb : ℕ} (ha : 0 < wa) (hb : 0 < wb) (a b : ℕ) :
    tableRowDot wa wb a b = ∑ l ∈ range 150, signedSlot wa l a * signedSlot wb l b := by
  obtain ⟨u, rfl⟩ : ∃ u, wa = u + 1 := ⟨wa - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, wb = v + 1 := ⟨wb - 1, by omega⟩
  have hexp : u + 1 + (v + 1) - 2 = u + v := by omega
  unfold tableRowDot
  rw [hexp, Nat.add_sub_cancel, Nat.add_sub_cancel, natSum_eq_sum, natSum_eq_sum,
    natSum_eq_sum]
  change (((∑ l ∈ range 150, slot (u + 1) l a * slot (v + 1) l b) + 150 * 2 ^ (u + v) : ℕ) : ℤ) -
      ((2 ^ v * (∑ l ∈ range 150, slot (u + 1) l a) +
        2 ^ u * (∑ l ∈ range 150, slot (v + 1) l b) : ℕ) : ℤ) = _
  simp only [signedSlot, slotBias_succ]
  push_cast
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-! ### The widths of a layout -/

/-- For coefficients of at most `25` bits the left width is `92`. -/
theorem TableLayout.extLeftWidth_of_le {T : TableLayout} (h : T.coefWidth ≤ 25) :
    T.extLeftWidth = 92 :=
  congrArg (fun b ↦ cond b 92 (Nat.add T.coefWidth 67)) (Nat.ble_eq_true_of_le h)

/-- For coefficients of more than `25` bits the left width is `coefWidth + 67`. -/
theorem TableLayout.extLeftWidth_of_lt {T : TableLayout} (h : 25 < T.coefWidth) :
    T.extLeftWidth = T.coefWidth + 67 := by
  have hb : Nat.ble T.coefWidth 25 = false := by
    cases hb : Nat.ble T.coefWidth 25 with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
  exact congrArg (fun b ↦ cond b 92 (Nat.add T.coefWidth 67)) hb

/-- The left width is at least `92`, the width of level 8's rows of `M̂`. -/
theorem TableLayout.le_extLeftWidth (T : TableLayout) : 92 ≤ T.extLeftWidth := by
  rcases Nat.lt_or_ge 25 T.coefWidth with h | h
  · rw [TableLayout.extLeftWidth_of_lt h]
    omega
  · exact (TableLayout.extLeftWidth_of_le h).ge

/-- The left width is positive. -/
theorem TableLayout.extLeftWidth_pos (T : TableLayout) : 0 < T.extLeftWidth :=
  Nat.lt_of_lt_of_le (by norm_num : 0 < 92) T.le_extLeftWidth

/-- The right width is positive. -/
theorem TableLayout.extRightWidth_pos (T : TableLayout) : 0 < T.extRightWidth :=
  Nat.lt_of_lt_of_le (by norm_num : 0 < 70) (Nat.le_add_left 70 T.coefWidth)

/-- **The entries of `C M̂` fit the left width**: `150` products of a coefficient of at most
`slotBias coefWidth` and a moment of at most `2 ^ 57`, twice, are below `2 ^ extLeftWidth`, for
every layout with `0 < coefWidth`. -/
theorem TableLayout.extLeft_fit (T : TableLayout) :
    2 * 150 * slotBias T.coefWidth * 2 ^ 57 < 2 ^ T.extLeftWidth := by
  rcases Nat.lt_or_ge 25 T.coefWidth with h | h
  · obtain ⟨u, hu⟩ : ∃ u, T.coefWidth = u + 1 := ⟨T.coefWidth - 1, by omega⟩
    rw [TableLayout.extLeftWidth_of_lt h, hu, slotBias_succ,
      show u + 1 + 67 = u + 68 by omega, pow_add]
    have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
    omega
  · rw [TableLayout.extLeftWidth_of_le h, slotBias_eq]
    have hp : 2 ^ T.coefWidth ≤ 2 ^ 25 := Nat.pow_le_pow_right Nat.zero_lt_two h
    omega

/-- **The entries of `Ĵ C` fit the right width**: `301` products of a moment of at most
`2 ^ 57` and a coefficient of at most `slotBias coefWidth`, twice, are below
`2 ^ extRightWidth`, for every layout with `0 < coefWidth`. -/
theorem TableLayout.extRight_fit (T : TableLayout) (hw : 0 < T.coefWidth) :
    2 * 301 * 2 ^ 57 * slotBias T.coefWidth < 2 ^ T.extRightWidth := by
  obtain ⟨u, hu⟩ : ∃ u, T.coefWidth = u + 1 := ⟨T.coefWidth - 1, by omega⟩
  have he : T.extRightWidth = u + 71 := by
    change T.coefWidth + 70 = u + 71
    omega
  rw [he, hu, slotBias_succ, pow_add]
  have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
  omega

/-! ### The rows of the program -/

/-- The signed slot `l < 150` of the window of the field `c` in the row `rows m` is the signed
slot `150 c + l` of the row. -/
theorem signedSlot_tableCoefWindow (T : TableLayout) (rows : ℕ → ℕ) (c m : ℕ) {l : ℕ}
    (hl : l < 150) :
    signedSlot T.coefWidth l (tableCoefWindow T rows c m) =
      signedSlot T.coefWidth (150 * c + l) (rows m) := by
  rw [signedSlot, signedSlot, tableCoefWindow, FiniteRank.slot_slotWindow hl, Nat.add_comm]

/-- The widened row of the coefficients is below `2 ^ (extRightWidth * 150)`. -/
theorem tableExtCoefRow_lt (T : TableLayout) (hw : 0 < T.coefWidth) (rows : ℕ → ℕ)
    (c m : ℕ) : tableExtCoefRow T rows c m < 2 ^ (T.extRightWidth * 150) := by
  have hW : T.coefWidth ≤ T.extRightWidth := Nat.le_add_right T.coefWidth 70
  have hx : tableCoefWindow T rows c m < 2 ^ (T.coefWidth * 150) :=
    FiniteRank.slotWindow_lt T.coefWidth 150 (150 * c) (rows m)
  exact spread_add_constSlots_lt hw hW hx

/-- The signed slots of the widened row of the coefficients are those of the window. -/
theorem signedSlot_tableExtCoefRow (T : TableLayout) (hw : 0 < T.coefWidth) (rows : ℕ → ℕ)
    (c m : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot T.extRightWidth l (tableExtCoefRow T rows c m) =
      signedSlot T.coefWidth l (tableCoefWindow T rows c m) := by
  have hW : T.coefWidth ≤ T.extRightWidth := Nat.le_add_right T.coefWidth 70
  have hx : tableCoefWindow T rows c m < 2 ^ (T.coefWidth * 150) :=
    FiniteRank.slotWindow_lt T.coefWidth 150 (150 * c) (rows m)
  exact signedSlot_spread_add_constSlots hw hW hx hl

/-- The widened row of `M̂` in slots of a width `W ≥ 92`: it is below `2 ^ (W * 150)` and its
signed slots are `M̂(l, ·)`. -/
theorem thetaRow_widen_spec (L : FiniteRank.ExteriorLiterals) (h : L.check = true) (k : Fin 3)
    {l : ℕ} (hl : l < 150) {W : ℕ} (hW : 92 ≤ W) :
    spread 92 W 8 (L.thetaRow k l) + constSlots W 150 (2 ^ (W - 1) - 2 ^ (92 - 1)) <
        2 ^ (W * 150) ∧
      ∀ l' < 150, signedSlot W l' (spread 92 W 8 (L.thetaRow k l) +
        constSlots W 150 (2 ^ (W - 1) - 2 ^ (92 - 1))) = thetaMatrix L k l l' := by
  have hx := L.thetaRow_lt h k hl
  exact ⟨spread_add_constSlots_lt (by norm_num) hW hx, fun l' hl' ↦
    (signedSlot_spread_add_constSlots (by norm_num) hW hx hl').trans
      (L.signedSlot_thetaRow h k hl hl')⟩

/-- **The rows of `M̂` in the left width**, for checked literals and `l < 150`: the row is
below `2 ^ (extLeftWidth * 150)` and its signed slot `l' < 150` is `M̂(l, l')`, whether the row
is level 8's (left width `92`) or its widening. -/
theorem tableExtThetaRow_spec (L : FiniteRank.ExteriorLiterals) (h : L.check = true)
    (T : TableLayout) (k : Fin 3) {l : ℕ} (hl : l < 150) :
    tableExtThetaRow L T k l < 2 ^ (T.extLeftWidth * 150) ∧
      ∀ l' < 150, signedSlot T.extLeftWidth l' (tableExtThetaRow L T k l) =
        thetaMatrix L k l l' := by
  unfold tableExtThetaRow
  cases hb : Nat.beq T.extLeftWidth 92 with
  | true =>
    have he : T.extLeftWidth = 92 := Nat.eq_of_beq_eq_true hb
    have hx := L.thetaRow_lt h k hl
    rw [Bool.cond_true, he]
    exact ⟨hx, fun l' hl' ↦ L.signedSlot_thetaRow h k hl hl'⟩
  | false =>
    rw [Bool.cond_false]
    exact thetaRow_widen_spec L h k hl T.le_extLeftWidth

/-- **The row `m` of `C M̂`**: for checked literals and every layout, the signed
slot `l' < 150` of the left row is `∑_l C_{m l} M̂(l, l')`, with `C_{m l}` the signed slots of
the window. -/
theorem signedSlot_tableExtLeftRow (L : FiniteRank.ExteriorLiterals) (h : L.check = true)
    (T : TableLayout) (rows : ℕ → ℕ) (k : Fin 3) (c m : ℕ) {l' : ℕ}
    (hl' : l' < 150) :
    signedSlot T.extLeftWidth l' (tableExtLeftRow L T rows k c m) =
      ∑ l ∈ range 150, signedSlot T.coefWidth l (tableCoefWindow T rows c m) *
        thetaMatrix L k l l' := by
  have hfit : ∀ i < 150, FitsSlot T.extLeftWidth (∑ l ∈ range 150,
      signedSlot T.coefWidth l (tableCoefWindow T rows c m) *
        signedSlot T.extLeftWidth i (tableExtThetaRow L T k l)) := by
    intro i hi
    refine fitsSlot_sum_mul (a := slotBias T.coefWidth) (b := 2 ^ 57) (fun l _ ↦ ?_)
      (fun l hl ↦ ?_) T.extLeft_fit
    · exact natAbs_signedSlot_le_slotBias T.coefWidth l _
    · rw [(tableExtThetaRow_spec L h T k hl).2 i hi]
      exact L.natAbs_thetaMatrix_le h k hl hi
  rw [tableExtLeftRow, signedSlot_packedRowCombination_slots
    (fun l hl ↦ (tableExtThetaRow_spec L h T k hl).1) hfit hl']
  exact sum_congr rfl fun l hl ↦ by
    rw [(tableExtThetaRow_spec L h T k (mem_range.mp hl)).2 l' hl']

/-- **The row `m ≤ 300` of `Ĵ C`**: for checked literals and a layout with `0 < coefWidth`, the
signed slot `l < 150` of the right row is `∑_{m'} Ĵ(m, m') C_{m' l}`. -/
theorem signedSlot_tableExtRightRow (L : FiniteRank.ExteriorLiterals) (h : L.check = true)
    (T : TableLayout) (hw : 0 < T.coefWidth) (rows : ℕ → ℕ) (c : ℕ) {m : ℕ} (hm : m ≤ 300)
    {l : ℕ} (hl : l < 150) :
    signedSlot T.extRightWidth l (tableExtRightRow L T rows c m) =
      ∑ m' ∈ range 301, betaMatrix L m m' *
        signedSlot T.coefWidth l (tableCoefWindow T rows c m') := by
  have hfit : ∀ i < 150, FitsSlot T.extRightWidth (∑ m' ∈ range 301,
      signedSlot 66 m' (L.betaRow m) *
        signedSlot T.extRightWidth i (tableExtCoefRow T rows c m')) := by
    intro i hi
    refine fitsSlot_sum_mul (a := 2 ^ 57) (b := slotBias T.coefWidth) (fun m' hm' ↦ ?_)
      (fun m' _ ↦ ?_) (T.extRight_fit hw)
    · rw [L.signedSlot_betaRow h hm hm']
      exact L.natAbs_betaMatrix_le h hm hm'
    · rw [signedSlot_tableExtCoefRow T hw rows c m' hi]
      exact natAbs_signedSlot_le_slotBias T.coefWidth i _
  rw [tableExtRightRow, signedSlot_packedRowCombination_slots
    (fun m' _ ↦ tableExtCoefRow_lt T hw rows c m') hfit hl]
  exact sum_congr rfl fun m' hm' ↦ by
    rw [L.signedSlot_betaRow h hm (mem_range.mp hm'),
      signedSlot_tableExtCoefRow T hw rows c m' hl]

/-! ### The value of the program -/

/-- **The value of the exterior program, for every layout.** For checked literals, a layout
with `0 < coefWidth`, any rows, a field `c` and a component `k`: with `C_{m l}` the signed slot
`150 c + l` of the row `m` of the component `k`, the program returns
`∑_{m ≤ 300} ∑_{l' < 150} (C M̂)_{m l'} (Ĵ C)_{m l'}`, the quadratic form of the coefficients
with the rounded moments. Every later bound of the energy outside the ball rests on this
identity: it is what makes the kernel's integer a statement about the stored table. -/
theorem tableExtValue_eq (L : FiniteRank.ExteriorLiterals) (h : L.check = true)
    (T : TableLayout) (hw : 0 < T.coefWidth) (narrow : Fin 3 → ℕ → ℕ) (c : ℕ) (k : Fin 3) :
    tableExtValue L T narrow c k = ∑ m ∈ range 301, ∑ l' ∈ range 150,
      (∑ l ∈ range 150, signedSlot T.coefWidth (150 * c + l) (narrow k m) *
        thetaMatrix L k l l') *
      (∑ m' ∈ range 301, betaMatrix L m m' *
        signedSlot T.coefWidth (150 * c + l') (narrow k m')) := by
  rw [tableExtValue, FiniteRank.intSum_eq]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [tableRowDot_eq T.extLeftWidth_pos T.extRightWidth_pos]
  refine sum_congr rfl fun l' hl' ↦ ?_
  rw [signedSlot_tableExtLeftRow L h T (narrow k) k c m (mem_range.mp hl'),
    signedSlot_tableExtRightRow L h T hw (narrow k) c (by have := mem_range.mp hm; omega)
      (mem_range.mp hl')]
  exact congrArg₂ (· * ·) (sum_congr rfl fun l hl ↦ by
      rw [signedSlot_tableCoefWindow T (narrow k) c m (mem_range.mp hl)])
    (sum_congr rfl fun m' _ ↦ by
      rw [signedSlot_tableCoefWindow T (narrow k) c m' (mem_range.mp hl')])

/-! ### Level 8's statements are the cases of its layout -/

/-- Level 8's `rowDot_eq` is `tableRowDot_eq` at the widths `92` and `95`. -/
example : type_of% @FiniteRank.rowDot_eq := fun a b ↦
  tableRowDot_eq (wa := 92) (wb := 95) (by norm_num) (by norm_num) a b

/-- Level 8's `signedSlot_coeffRow` is `signedSlot_spread_add_constSlots` at the widths `25`
and `95`. -/
example : type_of% @FiniteRank.ExteriorLiterals.signedSlot_coeffRow := by
  intro j k m l hl
  exact signedSlot_spread_add_constSlots (w := 25) (W := 95)
    (x := FiniteRank.coeffWindow j k m) (by norm_num) (by norm_num)
    (FiniteRank.slotWindow_lt 25 150 _ _) hl

/-- Level 8's `extValue_eq` is `tableExtValue_eq` at its layout and its rows. -/
example : type_of% @FiniteRank.extValue_eq := by
  intro L h j k
  exact tableExtValue_eq L h ⟨19, 25, 30⟩ (by decide) FiniteRank.intermediateTableRow j k

end NavierStokes.Nonuniqueness.Exact.InverseResidual
